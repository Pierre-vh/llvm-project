//===- AMDGPUEventTracking.h ------------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
/// \file
/// Minimal API to track in-flight events that increment hardware instruction
/// counters (\ref InstCounterType, e.g. LOAD_CNT, DS_CNT). Intended as a
/// building block for waitcnt insertion: it tracks which events are
/// outstanding and how far back they are, but does not directly compute waits.
///
///   - \ref CounterInfo: constant per-counter description (events, limit).
///   - \ref EventTrackerRecord: a view of an event of a MachineInstr on a
///     counter: its kind (\ref SingleHWEvent), the register units that depend
///     on its completion (e.g. written by a load, read by an export), and a
///     wait value: the largest N such that waiting for the counter to reach N
///     or lower guarantees that the event has completed.
///   - \ref EventTracker: per-MBB state; for each counter, a count and a
///     timeline of records sorted by descending wait value.
///     Driven by the client during an RPO dataflow analysis:
///     \ref EventTracker::enterBlock merges predecessor state,
///     \ref EventTracker::record appends new events (which implicitly ages
///     all pre-existing events), \ref EventTracker::drain removes events
///     that are guaranteed to have completed after a wait, and
///     \ref EventTracker::exitBlock compacts the timeline.
///
/// Wait values are not stored directly. Each counter has a monotonic clock
/// that advances by the increment of each recorded event, and each record
/// stores the clock value at which it was recorded (its stamp). The wait value
/// of a record is `Clock - Stamp`, which makes \ref EventTracker::record O(1).
///
/// This is a low-level API. It can be used directly for trivial waitcnt
/// calculation (e.g. wait on a specific MI), but the typical usage is for
/// clients to build helpers on top of it that combine the timeline with
/// additional information (e.g. alias analysis, subtarget-specific behavior)
/// to compute more precise waits.
///
/// Scope: the tracker only answers questions of the form "what must I wait for
/// on counter T so that register unit R, or event kind K, is safe" (see
/// \ref EventTracker::getWaitValueForYoungest). Anything else (memory
/// dependencies through alias analysis, LDS DMA, flat quirks, in-order VGPR
/// writes, ...) belongs in client helpers built on top of these queries, or
/// that iterate the persistent records (see
/// \ref EventTracker::getPersistentRecords). Keep it that way: new kinds of
/// state should not be added here unless they are needed to answer such
/// questions efficiently.
///
/// Non-persistent records are never visible to clients: they may be shadowed
/// by younger records and removed (see \ref EventTracker::exitBlock), so
/// their identity is meaningless. Only their kind and register units matter,
/// and those are only observable through
/// \ref EventTracker::getWaitValueForYoungest.
/// This is a deliberate choice, not a limitation of the tracker itself.
/// To keep the dataflow lattice reasonably bounded, we cannot track a
/// potentially infinite amount of instructions. Thus, common queries are
/// reduced to a simple map lookup, but we still allow clients to opt into
/// tracking specific instructions as needed.
///
/// TODO For Long Term:
///   - Fix the `Counter` array, it's really not ideal. Find a cleaner way to
///     store the counters, handling holes in the AMDGPUCounterInfo map.
///     Possibilities are:
///       - Avoid holes entirely (not nice)
///       - Always reason with AMDGPUInstCounterInfo& instead of what we have
///         now (part one, part other)
///         Maybe in that case require the tracker to pass a MachineFunctionInfo
///         or some kind of context object to enforce we always pass the right
///         AMDGPUInstCounterInfo ptrs?
///       - Keep vector dense, linear scan to find T
///         - Tricky, handle differences in IC
///       - Use unique_ptr in vector so holes don't matter
///         - Need deep copy op which is ugly.
///
/// Current short term FIXMEs to do:
///   - Improve API a bit:
///     - \ref EventTrackerContext:
///       - Make it hold the InstCounterInfo?
///     - Shift to fully keyed tracker, so that the Kind/RU are just part of a
///       payload of keys on each record. Leans things out a bit I think, but
///       slightly more complex. Check state of code once all previous fixes are
///       done first.
/// Other thoughts
///   - Consider only putting the the (RU, Kind) thing into the cache, and
///     promote the cache to being an actual storage place? That'd simplify some
///     queries I think.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_LIB_TARGET_AMDGPU_AMDGPUEVENTTRACKING_H
#define LLVM_LIB_TARGET_AMDGPU_AMDGPUEVENTTRACKING_H

#include "AMDGPUHWEvents.h"
#include "AMDGPUWaitcntUtils.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/iterator_range.h"
#include "llvm/MC/MCRegister.h"
#include "llvm/Support/Allocator.h"
#include <array>
#include <optional>

namespace llvm {
class raw_ostream;
class MachineBasicBlock;

namespace AMDGPU {

/// Owns the \ref RecordData of every (MachineInstr, InstCounterType) pair seen
/// by the \ref EventTracker "EventTrackers" of a MachineFunction, so that
/// records can be referred to by pointer and compared by identity.
///
/// Clients derive from this class and implement \ref compute. All trackers
/// that exchange state (joins, widening, equivalence) must share the same
/// context. The context must outlive them.
class EventTrackerContext {
public:
  /// Information about the event of a MachineInstr on one counter. Unique per
  /// (MachineInstr, InstCounterType) pair within a context.
  struct RecordData {
    /// Copies \p RUs (sorted and unique) into the allocator of \p Ctx.
    RecordData(EventTrackerContext &Ctx, MachineInstr *MI, SingleHWEvent Kind,
               bool IsPersistent, ArrayRef<MCRegUnit> RUs,
               uint8_t Increment = 1);

    MachineInstr *MI;
    SingleHWEvent Kind;
    /// See \ref EventTracker::exitBlock.
    bool IsPersistent;
    /// How many times the event increments the counter (e.g. an instruction
    /// the hardware issues as several). Never 0. See \ref EventTracker::record.
    uint8_t Increment;
    /// Creation index of this RecordData, unique within its context. Set by
    /// \ref EventTrackerContext::getOrCreate. Used as a deterministic
    /// tie-breaker when ordering records.
    unsigned Ord = 0;
    /// Sorted and unique register units that depend on this record's event.
    /// TODO?: We could use trailing objects for these but it's a bit overkill
    /// maybe?
    ArrayRef<MCRegUnit> RUs;
  };

  EventTrackerContext() = default;
  EventTrackerContext(const EventTrackerContext &) = delete;
  EventTrackerContext &operator=(const EventTrackerContext &) = delete;
  virtual ~EventTrackerContext();

  /// \returns the unique RecordData of \p MI on the counter of \p IC,
  /// computing it with \ref compute on first use.
  const RecordData *getOrCreate(MachineInstr *MI, const AMDGPUInstCounter &IC);

protected:
  /// Compute the \ref RecordData of a MachineInstr \p MI for a given counter
  /// \p IC. Called only on cache misses. Must be constructed with this
  /// context so that its register units are owned by it.
  virtual RecordData compute(MachineInstr *MI, const AMDGPUInstCounter &IC) = 0;

private:
  using KeyT = std::pair<MachineInstr *, InstCounterType>;
  DenseMap<KeyT, const RecordData *> Records;
  BumpPtrAllocator Alloc;
  unsigned NextOrd = 0;
};

namespace et_detail {

/// Storage structure for individual records of events in the EventTracker.
struct TimelineEntry {
  const EventTrackerContext::RecordData *Data = nullptr;

  /// Value of the owning \ref CounterData::Clock when this record was
  /// inserted. Only meaningful relative to that clock: see
  /// \ref CounterData::waitOf.
  uint32_t Stamp = 0;
};

/// Storage structure for all information pertaining to one InstCounterType in
/// EventTracker.
struct CounterData {
  using TimelineTy = SmallVector<TimelineEntry, 8>;
  using RegUnitCacheTy = DenseMap<MCRegUnit, uint32_t>;

  /// Info about the counter. If nullptr, then this CounterData is invalid and
  /// represents a counter not being tracked.
  const AMDGPUInstCounter *IC = nullptr;

  TimelineTy Timeline;

  /// The current value of the counter. This is a max (upper bound) across
  /// all possible execution paths at runtime. It cannot be inferred from the
  /// Timeline alone and is thus a separate tracking domain.
  uint32_t Count = 0;

  /// Monotonic clock, incremented by the increment of each recorded event
  /// (see \ref EventTracker::record).
  /// Unlike \ref Count, it is not clamped by drains or
  /// widened, so the wait values of records can be derived from it.
  uint32_t Clock = 0;

  /// Stamps at or below the watermark belong to events that are known to have
  /// completed: a stamp is live iff `Stamp > Watermark`. Raised by
  /// \ref EventTracker::drain, reset to 0 by joins that rebase the clock.
  /// Invariant: `Watermark <= Clock`, and every record in \ref Timeline is
  /// live.
  uint32_t Watermark = 0;

  /// Cached pending events. Updated when recording new events, recomputed
  /// whenever events are removed.
  HWEvents PendingEventsCache;

  /// Map of register unit -> Stamp of the youngest record that has that
  /// register unit. Only contains register units of records in
  /// \ref Timeline.
  RegUnitCacheTy YoungestByRegUnit;

  bool IsIndeterminate = false;

  bool isTracked() const { return IC != nullptr; }

  /// \returns the wait value of \p R, which must belong to this timeline:
  uint32_t waitOf(const TimelineEntry &R) const { return waitOf(R.Stamp); }

  uint32_t waitOf(uint32_t Stamp) const {
    assert(Stamp <= Clock);
    return Clock - Stamp;
  }

  /// \returns true if events recorded at \p Stamp may still be in flight.
  bool isLive(uint32_t Stamp) const { return Stamp > Watermark; }

  /// \returns the stamp of the youngest record that has any of \p RegUnits,
  /// or std::nullopt if no record has any of them.
  std::optional<uint32_t> getYoungestStamp(ArrayRef<MCRegUnit> RegUnits) const;

  /// \returns the \ref YoungestByRegUnit cache of \p Timeline, which must be
  /// sorted.
  static RegUnitCacheTy computeYoungestByRegUnit(const TimelineTy &Timeline);

  void rebuildYoungestByRegUnit() {
    YoungestByRegUnit = computeYoungestByRegUnit(Timeline);
  }

  /// Removes the oldest \p NumRecords records from the timeline, keeping the
  /// register unit cache and pending events up to date.
  void eraseOldest(unsigned NumRecords);
};
} // namespace et_detail

/// A view into a record within the \ref EventTracker's timeline
/// for one \ref InstCounterType.
class EventTrackerRecord {
public:
  EventTrackerRecord(const et_detail::TimelineEntry &Record,
                     const et_detail::CounterData &CD)
      : Record(&Record), CD(&CD) {}

  /// \returns the MachineInstr of this record. Asserts that the record is
  /// persistent unless \p AllowUnsafe is true.
  ///
  /// A non-persistent record may be shadowed by a younger record with the same
  /// (RU, kind) pairs and removed at a join (see \ref EventTracker::exitBlock),
  /// so its MachineInstr may not be the one a given path left pending.
  /// Checking properties of it is unsafe: the kind and register units are
  /// expected to model all the knowledge needed about a non-persistent record.
  /// \p AllowUnsafe is meant for debugging and identity comparisons.
  MachineInstr *getMI(bool AllowUnsafe = false) const {
    assert((AllowUnsafe || isPersistent()) &&
           "inspecting the MachineInstr of a non-persistent record");
    return Record->Data->MI;
  }
  SingleHWEvent getKind() const { return Record->Data->Kind; }

  /// \returns true if this record is never shadowed by younger records (see
  /// \ref EventTracker::exitBlock).
  bool isPersistent() const { return Record->Data->IsPersistent; }

  /// \returns the sorted and unique RUs that depend on this record's event.
  ArrayRef<MCRegUnit> getRegUnits() const { return Record->Data->RUs; }

  /// \returns the largest wait value N such that waiting for the counter to
  /// reach N or lower guarantees this record's event has completed.
  /// Conservative across merged paths.
  uint32_t getWaitValue() const { return CD->waitOf(*Record); }

  void print(raw_ostream &OS, bool PrintMI = true, unsigned Indent = 0) const;

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
  LLVM_DUMP_METHOD void dump() const;
#endif

  bool operator==(const EventTrackerRecord &Other) const {
    return getMI(/*AllowUnsafe=*/true) == Other.getMI(/*AllowUnsafe=*/true) &&
           getKind() == Other.getKind() &&
           getWaitValue() == Other.getWaitValue();
  }

private:
  const et_detail::TimelineEntry *Record = nullptr;
  /// Owning timeline, needed to derive the wait value.
  const et_detail::CounterData *CD = nullptr;
};

class EventTrackerCheckpoint;
class EventTrackerRebaser;

/// Per-MBB tracking context which tracks the current value (count) of each
/// instruction counter and the timeline of \ref EventTrackerRecord
/// for each instruction counter.
///
/// This class is only responsible for tracking records for every
/// \ref InstCounterType. It does not deal with calculating the waitcnts needed,
/// or doing more advanced reasoning over the timeline for specific queries
/// (e.g. finding an aliasing store). These responsibilities are left to
/// helpers built on top of this class (see the file header).
///
/// It is intended to be used during a reverse postorder dataflow analysis of a
/// function. The expected usage pattern is to call
/// \ref EventTracker::enterBlock, then visit the MBB in instruction order, call
/// \ref EventTracker::record whenever an interesting event occurs, call
/// \ref EventTracker::drain whenever a wait on a counter is performed, and
/// finally call \ref EventTracker::exitBlock.
/// In between those operations, the user of the class can use all other methods
/// to query the current state of a counter, iterate its timeline, etc.
///
/// Records can only be added or removed between \ref EventTracker::enterBlock
/// and \ref EventTracker::exitBlock. Only trackers that are not in a block can
/// be used as predecessors in \ref EventTracker::enterBlock.
///
/// Allocation/storage/mapping of EventTrackers to MBBs is left to the user of
/// the class.
///
/// Whenever the dataflow analysis re-visits a block, the user of the class is
/// expected to re-use the same EventTracker (which is required in case the MBB
/// is its own predecessor) and call \ref EventTracker::enterBlock again, which
/// clears the state and re-imports all incoming state.
///
/// Newly constructed trackers begin as "not in a block".
class EventTracker {
  using TimelineEntry = et_detail::TimelineEntry;
  using CounterData = et_detail::CounterData;

  struct EventTrackerRecordMapper {
    const CounterData *CD = nullptr;
    EventTrackerRecord operator()(const TimelineEntry &RI) const {
      return EventTrackerRecord(RI, *CD);
    }
  };

  struct IsPersistentRecord {
    bool operator()(const EventTrackerRecord &R) const {
      return R.isPersistent();
    }
  };

  using TimelineIt = mapped_iterator<CounterData::TimelineTy::const_iterator,
                                     EventTrackerRecordMapper>;

public:
  using PersistentRecordIt = filter_iterator<TimelineIt, IsPersistentRecord>;

  /// \p Ctx provides the \ref EventTrackerContext::RecordData of the
  /// records. It must outlive the tracker, and be shared by all trackers that
  /// exchange state.
  /// \p MBB is the MachineBasicBlock for this tracker.
  /// \p CounterInfos describes the available \ref InstCounterType. Counters
  /// unavailable on the target can be omitted (the InstCounterType value does
  /// not have to match the index in \p CounterInfos)
  EventTracker(EventTrackerContext &Ctx, const MachineBasicBlock &MBB,
               ArrayRef<AMDGPUInstCounter> CounterInfos);

  /// Prepare this EventTracker for iteration through its basic block.
  ///
  /// Clears the current state and merges the state of the EventTrackers of
  /// predecessor MBBs. Records of the same MachineInstr are merged and only the
  /// lowest wait value is kept. Counts are merged by taking the maximum.
  ///
  /// \param Preds the EventTrackers of the predecessors of the MBB, in any
  /// order. May contain this EventTracker if the MBB is its own predecessor.
  /// None of them may be in a block (asserted).
  /// \returns the rebaser that translates the checkpoints of \p Preds into
  /// this tracker (see \ref EventTrackerRebaser).
  /// \pre This tracker is not in a block (asserted).
  EventTrackerRebaser enterBlock(ArrayRef<const EventTracker *> Preds);

  /// Ends the visit of the block, which may result in compressing the internal
  /// state of the tracker to a more efficient state. Only the most recent
  /// record of each MachineInstr is kept, and only if it is either:
  ///   - The most recent record of a given Kind or (RU, Kind) pair.
  ///   - Persistent
  /// \pre This tracker is in a block (asserted).
  void exitBlock();

  /// \returns true if this tracker is between \ref enterBlock and
  /// \ref exitBlock.
  bool isInBlock() const { return InBlock; }

  /// Appends a record of \p MI on \p T, which starts at a wait value of 0.
  /// The \ref EventTrackerContext is responsible for computing the relevant
  /// facts of \p MI on \p T (via \ref EventTrackerContext::RecordData).
  ///
  /// Every pre-existing record of \p T ages by the
  /// \ref EventTrackerContext::RecordData::Increment of the new record, and
  /// \ref count of \p T grows by it, capped at the limit of \p T.
  ///
  /// \returns the checkpoint of the new event.
  /// \pre This tracker is in a block (asserted).
  EventTrackerCheckpoint record(InstCounterType T, MachineInstr &MI);

  /// \returns the largest wait value N such that waiting for the counter of
  /// \p CP to reach N or lower guarantees that every event recorded at or
  /// before \p CP has completed, or std::nullopt if this is already
  /// guaranteed (\p CP is dead).
  ///
  /// \p CP must be valid for this tracker (see \ref EventTrackerCheckpoint).
  std::optional<unsigned> getWaitValue(EventTrackerCheckpoint CP) const;

  /// Widens this tracker using \p Old, the previous out-state of the same MBB
  /// (asserted). This is used to help reach a fixpoint sooner without
  /// compromising on precision in any noticeable way.
  ///
  /// Currently, only counter values can be widened: records are not touched at
  /// all, so every \ref EventTrackerCheckpoint taken on this tracker remains
  /// valid.
  ///
  /// This is the only mutation allowed outside of a block.
  /// \returns the number of counters widened.
  unsigned tryWidening(const EventTracker &Old);

  /// \returns true if the \ref count of \p T is at its max (the limit of the
  /// counter), and new events do not increment the counter value anymore.
  bool isCapped(InstCounterType T) const { return isCapped(Counters[T]); }

  /// Drains the timeline of \p T such that:
  /// - The \ref count of \p T is no higher than \p N.
  /// - There are no records in the timeline with a wait value >= \p N.
  /// If \p N = 0, then \p T is no longer in the indeterminate state.
  /// \pre This tracker is in a block (asserted).
  void drain(InstCounterType T, unsigned N = 0);

  /// Removes every persistent record of \p T matching \p Pred, wherever it is
  /// in the timeline. \p Pred is only called on persistent records:
  /// non-persistent records are never removed. Wait values of the remaining
  /// records, \ref count and the clock are unchanged.
  ///
  /// This is sound because wait values are derived from the clock (see the
  /// file header): removing a record never changes the wait values of the
  /// others. \ref exitBlock relies on the same property.
  ///
  /// \pre Every removed record has completed on every path where it exists.
  /// The caller is responsible for this: the tracker cannot check it.
  /// \pre This tracker is in a block (asserted).
  void drainIf(InstCounterType T,
               function_ref<bool(const EventTrackerRecord &)> Pred);

  /// Mark \p T as being indeterminate, which means that we only track a subset
  /// of events.
  /// Sets the \ref count of \p T to its limit, only cleared by a \ref drain 0,
  /// and persists across joins.
  /// \pre This tracker is in a block (asserted).
  /// FIXME: I feel like this is a bit of a breach of the separation of
  /// concerns. We don't store OoO bit here but we store indeterminate because
  /// it's arbitrary/easier. Reevaluate that split. Either trim this and
  /// generalize it to just a system of abstract flags, or don't store it here?
  void markIndeterminate(InstCounterType T);

  /// \returns true if the counter \p T is in the indeterminate state.
  bool isIndeterminate(InstCounterType T) const;

  /// \returns a conservative estimate of the current value of the counter \p T
  /// (a maximum value across all possible CFG paths).
  unsigned count(InstCounterType T) const;

  /// \returns the set of pending HWEvents for \p T.
  HWEvents getPendingEvents(InstCounterType T) const;

  /// \returns true if \p T may have events in flight
  bool hasPending(InstCounterType T) const {
    return getPendingEvents(T).any() || isIndeterminate(T);
  }

  /// \returns true if nothing is in flight: every tracked counter has an empty
  /// timeline, a zero count and is not indeterminate.
  bool empty() const;

  /// Drain all records of \p T that have a wait value >= the cap of \p T.
  /// \pre This tracker is in a block (asserted).
  void drainCappedRecords(InstCounterType T);

  /// \returns the persistent records of \p T that are in flight (not
  /// drained), sorted by descending wait value (oldest first).
  /// Non-persistent records are never visible: use
  /// \ref getWaitValueForYoungest to query them.
  /// The returned iterators are invalidated whenever the timeline changes (e.g.
  /// \ref record, \ref drain, \ref enterBlock, \ref exitBlock).
  iterator_range<PersistentRecordIt>
  getPersistentRecords(InstCounterType T) const;

  /// \returns the largest wait value N such that waiting for the counter \p T
  /// to reach N or lower guarantees that the youngest record having any of
  /// \p RegUnits (and of kind \p Kind, if set) has completed (i.e. the minimum
  /// wait value of these records), or std::nullopt if no record matches.
  /// An empty \p RegUnits matches no record.
  /// Conservative across merged paths.
  ///
  /// This considers every record, persistent or not. It is stable under
  /// compaction (see \ref exitBlock): the youngest record of each (RU, kind)
  /// pair is never removed.
  ///
  /// \pre \p RegUnits is sorted.
  std::optional<unsigned> getWaitValueForYoungest(
      InstCounterType T, ArrayRef<MCRegUnit> RegUnits,
      std::optional<SingleHWEvent> Kind = std::nullopt) const;

  /// \returns the largest wait value N such that waiting for the counter \p T
  /// to reach N or lower guarantees that the youngest record of kind \p Kind
  /// has completed, or std::nullopt if no record has that kind.
  /// Conservative across merged paths.
  ///
  /// This considers every record, with or without register units, persistent
  /// or not. It is stable under compaction (see \ref exitBlock): the youngest
  /// record of each kind is never removed.
  std::optional<unsigned> getWaitValueForYoungest(InstCounterType T,
                                                  SingleHWEvent Kind) const;

  /// \returns true if \p Other tracks the same state: for every counter, the
  /// same count and the same timeline (records compared by MI, kind and wait
  /// value).
  /// The tracked MBB and whether the tracker is in a block are not compared.
  bool isEquivalentTo(const EventTracker &Other) const;

  /// Prints a dump of all internal tracking state of this class to the stream
  /// \p OS. If \p IgnoreEmpty is true, do not print counters with a count of 0.
  void print(raw_ostream &OS, bool IgnoreEmpty = false,
             unsigned Indent = 0) const;

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  /// Verifies that the invariants of this class hold.
  void verify() const;
#endif

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
  LLVM_DUMP_METHOD void dump() const;
#endif

private:
  bool isCapped(const CounterData &CD) const;

  /// Sets the \ref count of \p CD to its limit, leaving the timeline untouched.
  /// \returns false if \p CD isn't tracked or has no limit.
  bool widenCount(CounterData &CD);

  /// Removes the records that are not persistent and fully shadowed by
  /// younger records (see \ref exitBlock).
  void compact();

  /// Import all records from the predecessor trackers in \p Preds and
  /// reconcile divergence at joins.
  void recordIncomings(ArrayRef<const EventTracker *> Preds);

  /// Sets \p CD to the merge of the same counter in all of \p Preds: records
  /// of the same MachineInstr are collapsed (see \ref enterBlock). \p CD may
  /// belong to one of \p Preds.
  void mergeIncomings(CounterData &CD, ArrayRef<const EventTracker *> Preds);

  /// Reads the frames of the trackers it translates between.
  friend class EventTrackerRebaser;

  /// Never null. A pointer so that trackers stay copy-assignable.
  EventTrackerContext *Ctx;

  const MachineBasicBlock *MBB;

  /// FIXME?: We can have CounterDatas in there with a nullptr IC, which means
  /// the counter is untracked. This wastes a bit of space but the added
  /// complexity of worrying about that space isn't worth it.
  SmallVector<CounterData, 0> Counters;

  /// True between \ref enterBlock and \ref exitBlock.
  bool InBlock = false;
};

/// TODO: Document the concept of "frames" more clearly:
///   - Checkpoints are relative to a frame
///   - A frame is a specific MBB at a given point in time. re-entering the MBB
///   is a new frame, a different MBB is another frame, etc.
///   - Tracker is responsible for providing means to transport such checkpoints
///   to a new frame.

/// An opaque point on the timeline of one counter: the instant at which an
/// event was recorded (see \ref EventTracker::record). It dies once a
/// \ref EventTracker::drain guarantees that every event recorded at or before
/// it has completed.
///
/// A checkpoint may only be used with the tracker that created it, until that
/// tracker's next \ref EventTracker::enterBlock. Across a join, it must be
/// translated with \ref EventTrackerRebaser::translate. Any other use is
/// undefined behavior.
class EventTrackerCheckpoint {
public:
  InstCounterType getCounter() const { return T; }

  /// \pre \p Other is of the same counter (asserted) and the same tracker.
  bool operator==(const EventTrackerCheckpoint &Other) const {
    assert(T == Other.T && "comparing checkpoints of different counters");
    return Stamp == Other.Stamp;
  }
  bool operator!=(const EventTrackerCheckpoint &Other) const {
    return !(*this == Other);
  }

  /// \returns true if this checkpoint is older than \p Other.
  /// \pre \p Other is of the same counter (asserted) and the same tracker.
  bool operator<(const EventTrackerCheckpoint &Other) const {
    assert(T == Other.T && "comparing checkpoints of different counters");
    return Stamp < Other.Stamp;
  }

private:
  friend class EventTracker;
  friend class EventTrackerRebaser;
  EventTrackerCheckpoint(InstCounterType T, uint32_t Stamp)
      : T(T), Stamp(Stamp) {}

  // NOTE: A frame id, stored here and in the tracker and renewed on each
  // enterBlock, would catch a checkpoint used with the wrong tracker.
  InstCounterType T;
  /// Value of the counter's clock at the checkpoint.
  uint32_t Stamp;
};

/// Translates \ref EventTrackerCheckpoint "checkpoints" of predecessor trackers
/// into checkpoints of the tracker that entered the block. Returned by
/// \ref EventTracker::enterBlock. Owns its data, so it stays valid after the
/// predecessors change (including when the block is its own predecessor).
class EventTrackerRebaser {
public:
  /// \returns the checkpoint of the entered block's tracker that matches
  /// \p PredPoint, a checkpoint of the tracker of \p Pred, or std::nullopt
  /// if \p PredPoint was dead in \p Pred (all its events had completed).
  ///
  /// \p PredPoint must be valid for \p Pred's tracker at the time of the
  /// \ref EventTracker::enterBlock call that filled this rebaser (see
  /// \ref EventTrackerCheckpoint).
  std::optional<EventTrackerCheckpoint>
  translate(const MachineBasicBlock &Pred,
            EventTrackerCheckpoint PredPoint) const;

private:
  friend class EventTracker;

  /// Captures the frames of \p Preds. Must be called before the join
  /// overwrites them.
  explicit EventTrackerRebaser(ArrayRef<const EventTracker *> Preds);

  /// Captures the clocks of \p ET, the tracker that entered the block, after
  /// the join. Stamps keep their wait value across the join, whether a counter
  /// was copied (same clock) or merged (rebased on a new clock).
  void setNewClocks(const EventTracker &ET);

  /// The frame of one counter of one predecessor, before the join.
  struct CounterEntry {
    uint32_t PredClock = 0;
    uint32_t PredWatermark = 0;
  };

  /// The frame of every counter of one predecessor.
  struct PredFrame {
    int MBBNumber = -1;
    std::array<CounterEntry, NUM_INST_CNTS> Counters;
  };

  /// Sorted by \ref PredFrame::MBBNumber, one per predecessor.
  SmallVector<PredFrame, 2> PredFrames;

  /// Clock of each counter of the entered block's tracker, after the join.
  std::array<uint32_t, NUM_INST_CNTS> NewClocks = {};
};

} // namespace AMDGPU

} // namespace llvm

#endif
