//===- AMDGPUEventTracking.h ------------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
/// \file
/// Tracks the pending events of hardware instruction counters
/// (\ref InstCounterType) during a dataflow analysis, as a building block for
/// waitcnt insertion. It knows which events are pending and their wait value,
/// but does not compute waits. The wait value of an event is the largest N such
/// that waiting for its counter to reach N or lower guarantees that the event
/// has completed.
///
/// Entry points:
///   - \ref EventTrackerContext: interns the
///     \ref EventTrackerContext::EventInfo of each (MachineInstr, counter).
///   - \ref EventTracker: per-MBB state, see its comment for the protocol.
///   - \ref EventTrackerCheckpoint / \ref EventTrackerRebaser: refer to a
///     point in a timeline, across joins.
/// Per-counter internals are in \ref et_detail, see
/// \ref et_detail::InstCounterTracker.
///
/// Scope: the tracker only answers "what must I wait for on counter T so that
/// register unit R, or event kind K, is safe" (see
/// \ref EventTracker::getWaitValueForYoungest). Anything else (alias analysis,
/// LDS DMA, flat quirks, ...) belongs in client helpers built on these queries
/// or on the persistent records (see \ref EventTracker::findPersistentRecord).
/// Do not add state here unless it is needed to answer such queries
/// efficiently.
///
/// Only persistent records have an identity visible to clients. Non-persistent
/// records may be compacted away (see \ref EventTracker::exitBlock) and are
/// only observable through \ref EventTracker::getWaitValueForYoungest. This
/// keeps the dataflow lattice bounded, while clients can still opt into
/// tracking specific instructions.
///
/// Current short term FIXMEs to do:
///   - Improve API a bit:
///     - \ref EventTrackerContext:
///       - Make it hold the InstCounterInfo?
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
#include "llvm/MC/MCRegister.h"
#include "llvm/Support/Allocator.h"
#include <array>
#include <limits>
#include <optional>

namespace llvm {
class raw_ostream;
class MachineBasicBlock;

namespace AMDGPU {

/// Owns the \ref EventInfo of every (MachineInstr, InstCounterType) pair seen
/// by the \ref EventTracker "EventTrackers" of a MachineFunction, so that
/// events can be referred to by pointer and compared by identity.
///
/// Clients derive from this class and implement \ref compute. All trackers
/// that exchange state (joins, widening, equivalence) must share the same
/// context. The context must outlive them.
class EventTrackerContext {
public:
  /// Information about the event of a MachineInstr on one counter. Unique per
  /// (MachineInstr, InstCounterType) pair within a context.
  struct EventInfo {
    /// Copies \p RUs (sorted and unique) into the allocator of \p Ctx.
    EventInfo(EventTrackerContext &Ctx, MachineInstr *MI, SingleHWEvent Kind,
              bool IsPersistent, ArrayRef<MCRegUnit> RUs,
              uint8_t Increment = 1);

    MachineInstr *MI;
    SingleHWEvent Kind;
    /// See \ref EventTracker::exitBlock.
    bool IsPersistent;
    /// How many times the event increments the counter (e.g. an instruction
    /// the hardware issues as several). Never 0. See \ref EventTracker::record.
    uint8_t Increment;
    /// Creation index of this EventInfo, unique within its context. Set by
    /// \ref EventTrackerContext::getOrCreate. Used as a deterministic
    /// tie-breaker when ordering records.
    unsigned Ord = 0;
    /// Sorted and unique register units that depend on this event.
    /// TODO?: We could use trailing objects for these but it's a bit overkill
    /// maybe?
    ArrayRef<MCRegUnit> RUs;
  };

  EventTrackerContext() = default;
  EventTrackerContext(const EventTrackerContext &) = delete;
  EventTrackerContext &operator=(const EventTrackerContext &) = delete;
  virtual ~EventTrackerContext();

  /// \returns the unique EventInfo of \p MI on the counter of \p IC,
  /// computing it with \ref compute on first use.
  const EventInfo *getOrCreate(MachineInstr *MI, const AMDGPUInstCounter &IC);

  /// Pre-sizes the context for \p NumEvents events, to avoid growing it
  /// one event at a time.
  void reserve(unsigned NumEvents) { Events.reserve(NumEvents); }

protected:
  /// Compute the \ref EventInfo of a MachineInstr \p MI for a given counter
  /// \p IC. Called only on cache misses. Must be constructed with this
  /// context so that its register units are owned by it.
  virtual EventInfo compute(MachineInstr *MI, const AMDGPUInstCounter &IC) = 0;

private:
  using KeyT = std::pair<MachineInstr *, InstCounterType>;
  DenseMap<KeyT, const EventInfo *> Events;
  BumpPtrAllocator Alloc;
  unsigned NextOrd = 0;
};

namespace et_detail {

using EventInfo = EventTrackerContext::EventInfo;

/// Value of the clock of a \ref TimelineFrame at some instant.
using StampT = uint32_t;

/// The reference frame of the stamps of one \ref InstCounterTimeline: a
/// monotonic clock and a watermark. A stamp S is live iff S > Watermark, and
/// its wait value is Clock - S. Stamps are only meaningful within their frame;
/// use \ref rebase to move them into another one (e.g. across a join).
class TimelineFrame {
public:
  TimelineFrame() = default;

  /// \returns a frame without dead stamps, in which live stamps can have any
  /// wait value below \p Span.
  static TimelineFrame forSpan(uint32_t Span) {
    return TimelineFrame(/*Clock=*/Span, /*Watermark=*/0);
  }

  StampT getClock() const { return Clock; }
  StampT getWatermark() const { return Watermark; }

  /// \returns the wait value of \p S, which must belong to this frame.
  uint32_t getWaitValue(StampT S) const {
    assert(S <= Clock && "stamp is ahead of the clock");
    return Clock - S;
  }

  /// \returns true if events recorded at \p S may still be pending.
  bool isLive(StampT S) const { return S > Watermark; }

  /// \returns the largest wait value a live stamp can have, plus one.
  uint32_t getSpan() const {
    assert(Watermark <= Clock);
    return Clock - Watermark;
  }

  /// Advances the clock by \p Increment, which ages every stamp by as much.
  void tick(unsigned Increment) {
    assert(Clock <= std::numeric_limits<StampT>::max() - Increment &&
           "Clock overflow");
    Clock += Increment;
  }

  /// Marks every stamp with a wait value >= \p N as dead. The clock keeps
  /// running so stamps taken before the drain stay comparable to later ones.
  void drain(unsigned N);

  /// \returns the stamp with the same wait value as \p S in a frame of clock
  /// \p NewClock, or std::nullopt if \p S is dead in this frame.
  /// \pre \p NewClock is at least the span of this frame (asserted).
  std::optional<StampT> rebase(StampT S, StampT NewClock) const;

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  void verify(function_ref<void()> OnError) const;
#endif

private:
  TimelineFrame(StampT Clock, StampT Watermark)
      : Clock(Clock), Watermark(Watermark) {}

  /// Incremented by the increment of each recorded event. Unlike the count of
  /// the counter, it is not clamped by drains or widened, so wait values can
  /// be derived from it.
  StampT Clock = 0;

  /// Raised by \ref drain. Invariant: `Watermark <= Clock`.
  StampT Watermark = 0;
};

/// One occurrence of an event on an \ref InstCounterTimeline.
struct TimelineRecord {
  const EventInfo *Info = nullptr;

  /// Clock of the owning timeline's \ref TimelineFrame when this record was
  /// appended.
  StampT Stamp = 0;

  /// Orders records of the same timeline oldest first (ascending stamp, i.e.
  /// descending wait value). Ties are broken by \ref EventInfo::Ord.
  static bool compare(const TimelineRecord &A, const TimelineRecord &B);
};

/// The pending \ref TimelineRecord "records" of one counter, sorted oldest
/// first, with the \ref TimelineFrame their stamps belong to. Every record is
/// live in that frame. It does not interpret records: callers decide what to
/// erase.
class InstCounterTimeline {
public:
  const TimelineFrame &getFrame() const { return Frame; }
  ArrayRef<TimelineRecord> getRecords() const { return Records; }
  bool empty() const { return Records.empty(); }
  unsigned size() const { return Records.size(); }

  /// \returns the wait value of \p R, which must belong to this timeline.
  uint32_t getWaitValue(const TimelineRecord &R) const {
    return Frame.getWaitValue(R.Stamp);
  }

  /// Appends a record of \p Info, which starts at a wait value of 0. Every
  /// pre-existing record ages by the increment of \p Info.
  /// \returns the stamp of the new record.
  StampT append(const EventInfo &Info);

  /// \returns the number of records with a wait value >= \p N. They are the
  /// oldest ones, see \ref eraseOldest.
  unsigned countWaitValuesAtLeast(unsigned N) const;

  /// Marks every stamp with a wait value >= \p N as dead (see
  /// \ref TimelineFrame::drain) and erases the records that are no longer
  /// live. If there are any, \p BeforeErase receives them (oldest first)
  /// while they are still in the timeline.
  void drain(unsigned N,
             function_ref<void(ArrayRef<TimelineRecord> Dead)> BeforeErase);

  /// Erases the oldest \p N records. Their stamps stay live.
  void eraseOldest(unsigned N);

  /// Erases the records matching \p Pred, which visits them youngest first.
  /// The remaining records stay sorted.
  /// \returns the number of records erased.
  template <typename PredT> unsigned eraseIf(PredT Pred) {
    auto It = remove_if(reverse(Records), Pred);
    const unsigned NumErased = std::distance(Records.begin(), It.base());
    Records.erase(Records.begin(), It.base());
    return NumErased;
  }

  /// \returns the join of \p Preds: records of the same EventInfo are
  /// collapsed into one with the lowest wait value across \p Preds (the most
  /// conservative one), on a fresh frame into which every live stamp of
  /// \p Preds can be rebased (see \ref TimelineFrame::rebase).
  static InstCounterTimeline join(ArrayRef<const InstCounterTimeline *> Preds);

  /// \returns true if \p Other has the same records (EventInfo and wait
  /// value) in the same order. The frames may differ.
  bool isEquivalentTo(const InstCounterTimeline &Other) const;

  /// Prints \p R, which must belong to this timeline.
  void printRecord(raw_ostream &OS, const TimelineRecord &R) const;

  /// Prints every record, one per line.
  void print(raw_ostream &OS, unsigned Indent = 0) const;

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  void verify(function_ref<void()> OnError) const;
#endif

private:
  TimelineFrame Frame;

  /// Sorted by \ref TimelineRecord::compare.
  SmallVector<TimelineRecord, 8> Records;
};

/// Lookup tables derived from an \ref InstCounterTimeline, which turn
/// "youngest matching record" queries into map lookups.
/// This is passive: it does not observe the timeline. Whoever mutates the
/// timeline is responsible for updating the cache.
class InstCounterQueryCache {
public:
  /// A register unit, of a given kind or of any kind.
  using RegUnitEventKey = uint32_t;

  /// \returns the key of the records that have the register unit \p RU, and
  /// are of kind \p K if set (else of any kind).
  static RegUnitEventKey makeKey(MCRegUnit RU,
                                 std::optional<SingleHWEvent> K = std::nullopt);

  /// Creates the cache of an empty timeline.
  InstCounterQueryCache() = default;

  /// Creates the cache of \p Records, which must be sorted.
  explicit InstCounterQueryCache(ArrayRef<TimelineRecord> Records);

  /// Updates the cache for \p R, the new youngest record.
  void append(const TimelineRecord &R);

  /// Updates the cache for the removal of the \p N oldest of \p Records, the
  /// records the cache was built from. Must be called before they are erased.
  void eraseOldest(ArrayRef<TimelineRecord> Records, unsigned N);

  /// \returns the stamp of the youngest record that matches, or std::nullopt
  /// if no record matches. See \ref EventTracker::getWaitValueForYoungest for
  /// the meaning of \p RUs and \p Kind.
  std::optional<StampT> findYoungest(ArrayRef<MCRegUnit> RUs,
                                     std::optional<SingleHWEvent> Kind) const;

  /// \returns the kinds of the records.
  HWEvents getPendingEvents() const { return PendingEvents; }

  bool operator==(const InstCounterQueryCache &Other) const;

private:
  /// Stamp of the youngest record of each key (see \ref makeKey).
  DenseMap<RegUnitEventKey, StampT> YoungestByRegUnit;

  /// Stamp of the youngest record of each kind.
  SmallDenseMap<SingleHWEvent, StampT, 4> YoungestByKind;

  /// Kinds of the records: the keys of \ref YoungestByKind.
  HWEvents PendingEvents;
};

/// All tracked state of one counter:
///   - Its overall state: a conservative count, and whether it is
///     indeterminate.
///   - Its \ref InstCounterTimeline and the \ref InstCounterQueryCache of that
///     timeline.
/// The only place where the timeline is mutated, so it is the one that keeps
/// the cache in sync. It also owns the record policies that need event
/// semantics: compaction and persistent-only removal.
///
/// The methods implement those of \ref EventTracker with the same names, on
/// one counter.
class InstCounterTracker {
public:
  /// Info about the counter. Never null once owned by an \ref EventTracker.
  const AMDGPUInstCounter *IC = nullptr;

  unsigned getCount() const { return Count; }
  bool isIndeterminate() const { return IsIndeterminate; }
  bool isCapped() const;

  /// \returns true if the counter is idle and has no pending record.
  bool empty() const {
    return Timeline.empty() && Count == 0 && !IsIndeterminate;
  }

  const InstCounterTimeline &getTimeline() const { return Timeline; }
  const InstCounterQueryCache &getCache() const { return Cache; }

  /// \returns the stamp of the new record.
  StampT record(const EventInfo &Info);
  void drain(unsigned N);
  void drainIf(function_ref<bool(const EventInfo &)> Pred);
  void drainCappedRecords();
  void markIndeterminate();

  /// Sets the count to the limit of the counter, leaving the timeline
  /// untouched. \returns false if the counter has no limit.
  bool widen();

  /// Removes the records that are not persistent and fully shadowed by
  /// younger records (see \ref EventTracker::exitBlock).
  void compact();

  /// \returns the join of \p Preds, which are trackers of the counter \p IC
  /// (see \ref EventTracker::enterBlock).
  static InstCounterTracker join(const AMDGPUInstCounter &IC,
                                 ArrayRef<const InstCounterTracker *> Preds);

  std::optional<unsigned>
  getWaitValueForYoungest(ArrayRef<MCRegUnit> RUs,
                          std::optional<SingleHWEvent> Kind) const;
  bool findPersistentRecord(
      function_ref<bool(const EventInfo &, uint32_t WaitValue)> Fn) const;

  bool isEquivalentTo(const InstCounterTracker &Other) const;
  void print(raw_ostream &OS, unsigned Indent = 0) const;

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  /// Verifies that the invariants of this class hold. If \p IsCompacted, also
  /// verifies that the timeline is compacted.
  void verify(bool IsCompacted) const;
#endif

private:
  /// Erases the oldest \p N records, keeping \ref Cache up to date.
  void eraseOldest(unsigned N);

  /// Upper bound of the value of the counter across all execution paths. It
  /// cannot be inferred from the timeline: it is a separate tracking domain.
  uint32_t Count = 0;

  /// The counter may hold events that are not tracked.
  bool IsIndeterminate = false;

  InstCounterTimeline Timeline;

  /// Always equal to `InstCounterQueryCache(Timeline.getRecords())`, but kept
  /// up to date incrementally where possible.
  InstCounterQueryCache Cache;
};
} // namespace et_detail

class EventTrackerCheckpoint;
class EventTrackerRebaser;

/// Pending events of every counter at one point of one MBB, for a reverse
/// postorder dataflow analysis. Per-counter state lives in
/// \ref et_detail::InstCounterTracker; this class adds the per-block protocol:
///   1. \ref enterBlock joins the out-states of the predecessors.
///   2. While visiting the MBB in order, \ref record each event and
///      \ref drain each wait. Queries can be made at any point.
///   3. \ref exitBlock compacts the state, which becomes the out-state.
///
/// Records can only be added or removed between \ref enterBlock and
/// \ref exitBlock, and only trackers outside of a block (as are new ones) can
/// be predecessors. When a block is revisited, reuse its tracker (it may be
/// its own predecessor). Mapping trackers to MBBs is left to the client.
class EventTracker {
  using InstCounterTracker = et_detail::InstCounterTracker;

public:
  using EventInfo = EventTrackerContext::EventInfo;

  /// \p Ctx provides the \ref EventTrackerContext::EventInfo of the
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
  /// Clears the current state and joins the state of the EventTrackers of
  /// predecessor MBBs. Records of the same MachineInstr are collapsed and only
  /// the lowest wait value is kept. Counts are joined by taking the maximum.
  ///
  /// \param Preds the EventTrackers of the predecessors of the MBB, in any
  /// order. May contain this EventTracker if the MBB is its own predecessor.
  /// None of them may be in a block (asserted).
  /// \returns the rebaser that translates the checkpoints of \p Preds into
  /// this tracker (see \ref EventTrackerRebaser).
  /// \pre This tracker is not in a block (asserted).
  EventTrackerRebaser enterBlock(ArrayRef<const EventTracker *> Preds);

  /// Ends the visit of the block, which may result in compacting the internal
  /// state of the tracker to a more efficient state. Only the youngest
  /// record of each MachineInstr is kept, and only if it is either:
  ///   - Persistent.
  ///   - The youngest non-persistent record of a given Kind or (RU, Kind)
  ///     pair.
  /// Only non-persistent records shadow each other: a persistent record never
  /// causes another record to be removed, so removing it later (see
  /// \ref drainIf) never exposes a missing record.
  /// \pre This tracker is in a block (asserted).
  void exitBlock();

  /// \returns true if this tracker is between \ref enterBlock and
  /// \ref exitBlock.
  bool isInBlock() const { return InBlock; }

  /// \returns the MachineBasicBlock of this tracker.
  const MachineBasicBlock &getMBB() const { return *MBB; }

  /// Appends a record of \p MI on \p T, which starts at a wait value of 0.
  /// The \ref EventTrackerContext is responsible for computing the relevant
  /// facts of \p MI on \p T (via \ref EventTrackerContext::EventInfo).
  ///
  /// Every pre-existing record of \p T ages by the
  /// \ref EventTrackerContext::EventInfo::Increment of the new record, and
  /// \ref count of \p T grows by it, capped at the limit of \p T.
  ///
  /// \returns the checkpoint of the new event.
  /// \pre This tracker is in a block (asserted).
  EventTrackerCheckpoint record(InstCounterType T, MachineInstr &MI);

  /// \returns the wait value that guarantees that every event recorded at or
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
  bool isCapped(InstCounterType T) const { return Counters[T].isCapped(); }

  /// Drains the timeline of \p T such that:
  /// - The \ref count of \p T is no higher than \p N.
  /// - There are no records in the timeline with a wait value >= \p N.
  /// If \p N = 0, then \p T is no longer in the indeterminate state.
  /// \pre This tracker is in a block (asserted).
  void drain(InstCounterType T, unsigned N = 0);

  /// Removes every persistent record of \p T matching \p Pred, wherever it is
  /// in the timeline. \p Pred is only called on persistent records, youngest
  /// first: non-persistent records are never removed. Wait values of the
  /// remaining records and \ref count are unchanged.
  ///
  /// \pre Every removed record has completed on every path where it exists.
  /// The caller is responsible for this: the tracker cannot check it.
  /// \pre This tracker is in a block (asserted).
  void drainIf(InstCounterType T, function_ref<bool(const EventInfo &)> Pred);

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

  /// \returns true if \p T may have pending events.
  bool hasPending(InstCounterType T) const {
    return getPendingEvents(T).any() || isIndeterminate(T);
  }

  /// \returns true if nothing is pending: every tracked counter has an empty
  /// timeline, a zero count and is not indeterminate.
  bool empty() const;

  /// Drain all records of \p T that have a wait value >= the limit of \p T.
  /// \pre This tracker is in a block (asserted).
  void drainCappedRecords(InstCounterType T);

  /// Visits the persistent records of \p T that are pending (not drained),
  /// youngest first (ascending wait value), until \p Fn returns true. \p Fn
  /// receives the event and its wait value, and must not modify the tracker.
  /// Non-persistent records are never visited: use
  /// \ref getWaitValueForYoungest to query them.
  /// \returns true if \p Fn returned true.
  ///
  /// TODO: This walks the whole timeline and skips the non-persistent
  /// records, so it is O(timeline) even when few records are persistent. If
  /// that filtering ever shows up in profiles, keep a count of persistent
  /// records per counter (early exit when 0), or a side index of the stamps
  /// of persistent records.
  bool findPersistentRecord(
      InstCounterType T,
      function_ref<bool(const EventInfo &, uint32_t WaitValue)> Fn) const;

  /// \returns the wait value of the youngest matching record of \p T (i.e.
  /// the lowest wait value of the matching records), or std::nullopt if no
  /// record matches. A record matches if:
  ///   - \p RegUnits is not empty: it has any of \p RegUnits, and is of kind
  ///     \p Kind if set.
  ///   - \p RegUnits is empty: it is of kind \p Kind, with or without register
  ///     units. If \p Kind is not set, no record matches.
  /// Conservative across joined paths. Considers every record, persistent or
  /// not.
  std::optional<unsigned> getWaitValueForYoungest(
      InstCounterType T, ArrayRef<MCRegUnit> RegUnits,
      std::optional<SingleHWEvent> Kind = std::nullopt) const;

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
  /// Reads the frames of the trackers it translates between.
  friend class EventTrackerRebaser;

  /// \returns the frame of the timeline of \p T, or an empty frame if \p T is
  /// not tracked.
  et_detail::TimelineFrame getFrame(InstCounterType T) const;

  /// Sets every counter to the join of the same counter in all of \p Preds.
  void joinPredecessors(ArrayRef<const EventTracker *> Preds);

  /// Never null. A pointer so that trackers stay copy-assignable.
  EventTrackerContext *Ctx;

  const MachineBasicBlock *MBB;

  /// One entry per counter of the target: counters missing on the target are
  /// untracked. Queries on them see an idle counter, mutations are not allowed.
  InstCounterMap<InstCounterTracker> Counters;

  /// True between \ref enterBlock and \ref exitBlock.
  bool InBlock = false;
};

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
  EventTrackerCheckpoint(InstCounterType T, et_detail::StampT Stamp)
      : T(T), Stamp(Stamp) {}

  // NOTE: A frame id, stored here and in the tracker and renewed on each
  // enterBlock, would catch a checkpoint used with the wrong tracker.
  InstCounterType T;
  /// Value of the counter's clock at the checkpoint.
  et_detail::StampT Stamp;
};

/// Translates \ref EventTrackerCheckpoint "checkpoints" of predecessor
/// \ref EventTracker "trackers" into checkpoints of the tracker that entered
/// the block, using the predecessors' frames (see
/// \ref et_detail::TimelineFrame) captured before the join. Returned by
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
  /// was copied (same clock) or joined (rebased on a new clock).
  void setNewClocks(const EventTracker &ET);

  /// The frame of every counter of one predecessor, before the join.
  struct PredFrame {
    int MBBNumber = -1;
    std::array<et_detail::TimelineFrame, NUM_INST_CNTS> Counters;
  };

  /// Sorted by \ref PredFrame::MBBNumber, one per predecessor.
  SmallVector<PredFrame, 2> PredFrames;

  /// Clock of each counter of the entered block's tracker, after the join.
  std::array<et_detail::StampT, NUM_INST_CNTS> NewClocks = {};
};

} // namespace AMDGPU

} // namespace llvm

#endif
