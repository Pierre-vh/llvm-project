//===- AMDGPUEventTracking.cpp ----------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "AMDGPUEventTracking.h"
#include "AMDGPUHWEvents.h"
#include "AMDGPUWaitcntUtils.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/CodeGen/MachineBasicBlock.h"
#include "llvm/CodeGen/MachineFunction.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Debug.h"
#include "llvm/Support/ErrorHandling.h"
#include <algorithm>
#include <limits>
#include <type_traits>

#define DEBUG_TYPE "amdgpu-event-tracking"

using namespace llvm::AMDGPU::et_detail;

namespace llvm {

#ifndef NDEBUG
static cl::opt<bool> EventTrackerPrintAll(
    "amdgpu-event-tracker-print-all", cl::init(false),
    cl::desc("When using -debug, print the updated timeline every time a "
             "record is added or removed"));
#endif

namespace AMDGPU {

namespace {
/// Orders records of the same timeline by descending wait value (i.e.
/// ascending stamp). Ties are broken by \ref EventTrackerContext::RecordData
/// creation order, so that the order is deterministic.
///
/// This is a strict total order on the records of a timeline: records with the
/// same stamp can only come from a join, which keeps a single record per
/// RecordData.
static bool compareRecords(const TimelineEntry &A, const TimelineEntry &B) {
  if (A.Stamp != B.Stamp)
    return A.Stamp < B.Stamp;
  return A.Data->Ord < B.Data->Ord;
}

/// \returns true if \p A and \p B have the same records (MI, kind and wait
/// value) in the same order. The clocks of the two timelines may differ and
/// that is fine as the clock is just an implementation detail. Records are
/// compared by RecordData, which is unique per (MI, counter).
static bool timelinesEqual(const CounterData &A, const CounterData &B) {
  return equal(A.Timeline, B.Timeline,
               [&](const TimelineEntry &RA, const TimelineEntry &RB) {
                 return RA.Data == RB.Data && A.waitOf(RA) == B.waitOf(RB);
               });
}

static void printEntry(raw_ostream &OS, const TimelineEntry &R,
                       const CounterData &CD) {
  const EventTrackerContext::RecordData &RD = *R.Data;
  OS << "Record Kind=" << RD.Kind << " WaitValue=" << CD.waitOf(R)
     << " RegUnits=[";
  interleaveComma(map_range(RD.RUs, [](MCRegUnit RU) { return unsigned(RU); }),
                  OS);
  OS << "]: ";
  if (RD.MI)
    OS << *RD.MI;
  else
    OS << "MI@null\n";
}

static void printCounterData(raw_ostream &OS, const CounterData &CD,
                             unsigned Indent = 0) {
  assert(CD.isTracked());
  OS.indent(Indent) << CD.IC->getName() << " (Count=" << CD.Count
                    << ", Timeline=" << CD.Timeline.size()
                    << ", Indeterminate=" << CD.IsIndeterminate << ")\n";
  for (const TimelineEntry &CR : CD.Timeline) {
    OS.indent(Indent + 2);
    printEntry(OS, CR, CD);
  }
}
} // namespace

/// Encoding: the register unit is in the low 16 bits, and the kind above it
/// (raw value + 1, or 0 for any kind).
///
/// The register unit must stay in the low bits: the default hash of integers
/// (`Val * 37`) only spreads low bits, so with this layout the keys of a
/// register unit share a bucket chain, but different register units do not.
CounterData::RegUnitEventKey
et_detail::CounterData::getRegUnitEventKey(MCRegUnit RU,
                                           std::optional<SingleHWEvent> K) {
  const unsigned RUValue = static_cast<unsigned>(RU);
  assert(RUValue <= 0xFFFF && "register unit does not fit in the key");
  const uint32_t KindValue = K ? uint32_t(K->rawValue()) + 1 : 0;
  return RUValue | (KindValue << 16);
}

std::optional<uint32_t> et_detail::CounterData::getYoungestStamp(
    ArrayRef<MCRegUnit> RegUnits, std::optional<SingleHWEvent> Kind) const {
  // The youngest record has the highest stamp.
  std::optional<uint32_t> Res;
  for (MCRegUnit RU : RegUnits) {
    auto It = Cache.YoungestByRegUnit.find(getRegUnitEventKey(RU, Kind));
    if (It != Cache.YoungestByRegUnit.end())
      Res = std::max(Res.value_or(0), It->second);
  }
  return Res;
}

CounterData::TimelineCache
et_detail::CounterData::computeCache(ArrayRef<TimelineEntry> Timeline) {
  TimelineCache Res;
  // The timeline is sorted by ascending stamp: walk it from the youngest
  // record so the first stamp seen for a key is its youngest.
  for (const TimelineEntry &R : reverse(Timeline)) {
    const EventTrackerContext::RecordData &D = *R.Data;
    for (MCRegUnit RU : D.RUs) {
      Res.YoungestByRegUnit.try_emplace(getRegUnitEventKey(RU, D.Kind),
                                        R.Stamp);
      Res.YoungestByRegUnit.try_emplace(getRegUnitEventKey(RU), R.Stamp);
    }
    Res.YoungestByKind.try_emplace(D.Kind, R.Stamp);
    Res.PendingEvents |= D.Kind;
  }
  return Res;
}

void et_detail::CounterData::eraseOldest(unsigned NumRecords) {
  assert(NumRecords <= Timeline.size());
  if (NumRecords == 0)
    return;

  if (NumRecords == Timeline.size()) {
    Timeline.clear();
    Cache.YoungestByRegUnit.clear();
    Cache.YoungestByKind.clear();
    Cache.PendingEvents = HWEvents();
    return;
  }

  // The caches hold the stamp of the youngest record of each key. Records are
  // removed oldest first, and the removed records are strictly older than the
  // kept ones, so an entry is stale iff its record is removed, i.e. iff its
  // stamp is below the first kept stamp. Only the keys of removed records can
  // have such an entry.
  const uint32_t FirstKeptStamp = Timeline[NumRecords].Stamp;
  assert(Timeline[NumRecords - 1].Stamp < FirstKeptStamp &&
         "removed and kept records must have distinct stamps");
  const auto EraseIfStale = [&](RegUnitEventKey Key) {
    auto It = Cache.YoungestByRegUnit.find(Key);
    if (It != Cache.YoungestByRegUnit.end() && It->second < FirstKeptStamp)
      Cache.YoungestByRegUnit.erase(It);
  };
  for (const TimelineEntry &R :
       make_range(Timeline.begin(), Timeline.begin() + NumRecords)) {
    for (MCRegUnit RU : R.Data->RUs) {
      EraseIfStale(getRegUnitEventKey(RU, R.Data->Kind));
      EraseIfStale(getRegUnitEventKey(RU));
    }
  }

  const HWEvents Pending = Cache.PendingEvents;
  for (HWEvents K : Pending) {
    auto It = Cache.YoungestByKind.find(SingleHWEvent::encode(K));
    assert(It != Cache.YoungestByKind.end() && "kind cache out of sync");
    if (It->second < FirstKeptStamp) {
      Cache.YoungestByKind.erase(It);
      Cache.PendingEvents -= K;
    }
  }

  Timeline.erase(Timeline.begin(), Timeline.begin() + NumRecords);
}

EventTrackerContext::RecordData::RecordData(
    EventTrackerContext &Ctx, MachineInstr *MI, SingleHWEvent Kind,
    bool IsPersistent, ArrayRef<MCRegUnit> InRUs, uint8_t Increment)
    : MI(MI), Kind(Kind), IsPersistent(IsPersistent), Increment(Increment) {
  assert(Increment > 0 && "an event must increment the counter");

  // Copy InRUs into the allocator.
  if (InRUs.empty())
    return;

  assert(adjacent_find(InRUs, std::greater_equal<MCRegUnit>()) == InRUs.end() &&
         "register units are not sorted and unique");

  MCRegUnit *Storage = Ctx.Alloc.Allocate<MCRegUnit>(InRUs.size());
  copy(InRUs, Storage);
  RUs = ArrayRef(Storage, InRUs.size());
}

EventTrackerContext::~EventTrackerContext() = default;

const EventTrackerContext::RecordData *
EventTrackerContext::getOrCreate(MachineInstr *MI,
                                 const AMDGPUInstCounter &IC) {
  const KeyT Key = {MI, IC.getType()};
  if (const RecordData *RD = Records.lookup(Key))
    return RD;

  static_assert(std::is_trivially_destructible_v<RecordData>,
                "RecordData is not trivially destructible and thus not safe to "
                "allocate in the arena!");
  // compute() may use the map (e.g. through a nested getOrCreate), so do not
  // hold a reference into it across the call.
  RecordData *RD =
      new (Alloc.Allocate<RecordData>()) RecordData(compute(MI, IC));
  assert(RD->MI == MI && "computed the RecordData of another MachineInstr");
  assert(IC.getEvents().contains(RD->Kind) && "event is not on this counter");
  RD->Ord = NextOrd++;
  [[maybe_unused]] bool Inserted = Records.try_emplace(Key, RD).second;
  assert(Inserted && "RecordData computed twice");
  return RD;
}

EventTracker::EventTracker(EventTrackerContext &Ctx,
                           const MachineBasicBlock &MBB,
                           ArrayRef<AMDGPUInstCounter> CounterInfos)
    : Ctx(&Ctx), MBB(&MBB) {
  /// TODO: Should be more compact; use the size of CounterInfos instead.
  /// All addressing of the Counters array needs to change.
  Counters.resize(NUM_INST_CNTS);
  for (const AMDGPUInstCounter &IC : CounterInfos)
    Counters[IC.getType()].IC = &IC;
}

EventTrackerRebaser
EventTracker::enterBlock(ArrayRef<const EventTracker *> Preds) {
  LLVM_DEBUG(dbgs() << "\n[EventTracker] Entering ";
             MBB->printAsOperand(dbgs()); dbgs() << '\n');
  assert(Preds.size() == MBB->pred_size() &&
         "Expected one tracker per predecessor");
  assert(!InBlock && "entering a block twice without exiting it");
  // Predecessors must have exited their block, so their timelines are
  // compacted. This is only to keep joins cheap: correctness and termination
  // don't depend on it.
  assert(none_of(Preds, [](const EventTracker *P) { return P->InBlock; }) &&
         "joining from a tracker that is still in its block");
  assert(all_of(Preds, [&](const EventTracker *P) { return P->Ctx == Ctx; }) &&
         "joining from a tracker with another context");
  // Capture the frames of the predecessors before the merge overwrites them:
  // this tracker may be one of them.
  EventTrackerRebaser RB(Preds);
  recordIncomings(Preds);
  RB.setNewClocks(*this);
  InBlock = true;
  return RB;
}

void EventTracker::exitBlock() {
  assert(InBlock && "exiting a block that was not entered");
  LLVM_DEBUG(dbgs() << "[EventTracker] Exiting "; MBB->printAsOperand(dbgs());
             dbgs() << '\n');
  // Not in the block anymore before compacting, so that the verifier checks
  // the invariants of compacted timelines.
  InBlock = false;
  compact();
}

EventTrackerCheckpoint EventTracker::record(InstCounterType T,
                                            MachineInstr &MI) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked() && "recording on an untracked counter");
  const EventTrackerContext::RecordData *Data = Ctx->getOrCreate(&MI, *CD.IC);
  const unsigned Increment = Data->Increment;
  LLVM_DEBUG(dbgs() << "[EventTracker] Recording " << Data->Kind << " on "
                    << CD.IC->getName();
             if (Increment != 1) dbgs() << " (x" << Increment << ')';
             dbgs() << ": " << MI);

  if (!isCapped(CD)) {
    CD.Count += Increment;
    if (CD.IC->getLimit())
      CD.Count = std::min(CD.Count, CD.IC->getLimit());
  }

  // Ticking the clock ages every pre-existing record by Increment.
  assert(CD.Clock <= std::numeric_limits<uint32_t>::max() - Increment &&
         "Clock overflow");
  CD.Clock += Increment;

  // NOTE: Unlike recordIncomings, we do not merge with a previous record of
  // the same MachineInstr. Having two such records is fine: one is carried
  // over from a backedge and the other is from a more recent iteration.
  // compact() removes the older one.
  CD.Timeline.push_back({Data, CD.Clock});

  CD.Cache.PendingEvents |= Data->Kind;
  CD.Cache.YoungestByKind[Data->Kind] = CD.Clock;
  for (MCRegUnit RU : Data->RUs) {
    CD.Cache
        .YoungestByRegUnit[CounterData::getRegUnitEventKey(RU, Data->Kind)] =
        CD.Clock;
    CD.Cache.YoungestByRegUnit[CounterData::getRegUnitEventKey(RU)] = CD.Clock;
  }

  LLVM_DEBUG(if (EventTrackerPrintAll) {
    dbgs().indent(2) << "Updated Timeline:\n";
    printCounterData(dbgs(), CD, /*Indent=*/4);
  });

#ifdef EXPENSIVE_CHECKS
  verify();
#endif

  return EventTrackerCheckpoint(T, CD.Clock);
}

std::optional<unsigned>
EventTracker::getWaitValue(EventTrackerCheckpoint CP) const {
  const CounterData &CD = Counters[CP.T];
  assert(CD.isTracked());
  if (!CD.isLive(CP.Stamp))
    return std::nullopt;
  return CD.waitOf(CP.Stamp);
}

bool EventTracker::widenCount(CounterData &CD) {
  if (!CD.isTracked() || !CD.IC->getLimit())
    return false;
  LLVM_DEBUG(dbgs() << "[EventTracker] Widening " << CD.IC->getName() << "\n");
  CD.Count = CD.IC->getLimit();
  assert(isCapped(CD));
  return true;
}

unsigned EventTracker::tryWidening(const EventTracker &Old) {
  assert(MBB == Old.MBB && "widening against the state of another MBB");
  assert(Ctx == Old.Ctx && "widening against a tracker with another context");
  assert(Counters.size() == Old.Counters.size());

  // NOTE: Only counts are widened. We COULD also widen the records (e.g. age
  // records whose wait values keep growing across visits straight to the cap,
  // detect patterns that repeat every iteration, etc.), but that's hard to do
  // efficiently, and stamps would then shift and every outstanding
  // EventTrackerCheckpoint taken on this tracker would silently become stale.
  // Doing so requires a mechanism to rebase all checkpoints, and likely a frame
  // ID stored in each checkpoint so that misuse of a stale one can be detected
  // (asserted) instead of producing subtly wrong wait values. It's a bigger
  // piece of work that can be done, but needs justification.
  unsigned NumWidened = 0;
  for (const auto &[CD, OldCD] : zip_equal(Counters, Old.Counters)) {
    assert(CD.IC == OldCD.IC && "widening trackers with different counters");
    if (!CD.isTracked())
      continue;
    // Only the count grew: widen it to the cap.
    if (OldCD.Count < CD.Count && timelinesEqual(CD, OldCD)) {
      if (widenCount(CD))
        ++NumWidened;
    }
  }

#ifdef EXPENSIVE_CHECKS
  verify();
#endif

  return NumWidened;
}

void EventTracker::drain(InstCounterType T, unsigned N) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked());
  LLVM_DEBUG(dbgs() << "[EventTracker] Drain " << getInstCounterName(T)
                    << " at " << N << '\n');

  // Fast path for clearing the counter.
  if (N == 0) {
    CD.eraseOldest(CD.Timeline.size());
    CD.Count = 0;
    // Keep the clock running so stamps taken before the drain stay comparable
    // to later ones. All of them are now dead.
    CD.Watermark = CD.Clock;

    CD.IsIndeterminate = false;
  } else {
    CD.Count = std::min(CD.Count, N);

    // Events with a wait value >= N have completed: their stamps are
    // <= Clock - N. N > Clock is routine (e.g. a wait on a counter that saw
    // few events), hence the saturation.
    if (CD.Clock > N)
      CD.Watermark = std::max(CD.Watermark, CD.Clock - N);

    // The timeline is sorted by descending wait value, so the records to
    // remove form a prefix.
    // NOTE: we could eventually do a "lazy deletion" and remove later, because
    // we can mark
    //       records as dead just by increasing the watermark. It makes things a
    //       bit more complicated (have to handle potentially dead records) but
    //       may be worth considering later.
    auto *RmEnd = find_if(
        CD.Timeline, [&](const TimelineEntry &R) { return CD.waitOf(R) < N; });
    LLVM_DEBUG(
        for (const TimelineEntry &R : make_range(CD.Timeline.begin(), RmEnd)) {
          dbgs() << "  | Removing ";
          printEntry(dbgs(), R, CD);
        });
    CD.eraseOldest(RmEnd - CD.Timeline.begin());

    LLVM_DEBUG(dbgs() << "  | => Updated Count:" << CD.Count << '\n');

    LLVM_DEBUG(if (EventTrackerPrintAll) {
      dbgs().indent(2) << "Updated Timeline:\n";
      printCounterData(dbgs(), CD, /*Indent=*/4);
    });
  }

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
}

void EventTracker::drainIf(InstCounterType T,
                           function_ref<bool(const RecordData &)> Pred) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked());

  auto *RmBegin = remove_if(CD.Timeline, [&](const TimelineEntry &R) {
    // Non-persistent records are not visible to clients.
    if (!R.Data->IsPersistent || !Pred(*R.Data))
      return false;
    LLVM_DEBUG({
      dbgs() << "[EventTracker] DrainIf " << getInstCounterName(T)
             << ": removing ";
      printEntry(dbgs(), R, CD);
    });
    return true;
  });
  if (RmBegin == CD.Timeline.end())
    return;

  // remove_if is stable, so the timeline stays sorted. Compaction never
  // removes a record because of a persistent one, so the older records that
  // the removed ones shadowed are still in the timeline: rebuilding the caches
  // from it is exact.
  CD.Timeline.erase(RmBegin, CD.Timeline.end());
  CD.Cache = CounterData::computeCache(CD.Timeline);

  LLVM_DEBUG(if (EventTrackerPrintAll) {
    dbgs().indent(2) << "Updated Timeline:\n";
    printCounterData(dbgs(), CD, /*Indent=*/4);
  });

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
}

void EventTracker::compact() {
  for (CounterData &CD : Counters) {
    if (!CD.isTracked())
      continue;

    // After compaction, we only want to keep the youngest record of each
    // RecordData (older ones would be collapsed by any join anyway), if it is:
    //  - Persistent.
    //  - The youngest non-persistent record of its Kind, or of at least one of
    //    its (RU, Kind) pairs.
    //
    // Only non-persistent records shadow others: a persistent record may be
    // removed out of order later (see drainIf), which must not expose a hole
    // where the records it shadowed used to be.
    //
    // A removed record is never the youngest record of any of its keys, so the
    // caches are left untouched.
    //
    // The reason the stamp is also taken into account is simple: We want to
    // preserve divergent entries. We can have 2 entries at the same stamp, and
    // we must keep both, not just the first one seen during iteration. This
    // also makes the result independent of the order of records with the same
    // stamp.
    SmallPtrSet<const EventTrackerContext::RecordData *, 16> SeenData;
    // Stamp of the youngest non-persistent record of each kind and of each
    // (RU, Kind) pair seen so far.
    SmallDenseMap<SingleHWEvent::value_type, uint32_t, 8> YoungestOfKind;
    DenseMap<CounterData::RegUnitEventKey, uint32_t> YoungestOfKey;
    auto RemovePred = [&](const TimelineEntry &R) {
      if (!SeenData.insert(R.Data).second)
        return true;

      const EventTrackerContext::RecordData &D = *R.Data;
      if (D.IsPersistent)
        return false;

      bool Shadowed = true;
      const auto Visit = [&](auto &Map, auto Key) {
        auto [It, Inserted] = Map.try_emplace(Key, R.Stamp);
        if (Inserted || It->second == R.Stamp)
          Shadowed = false;
      };
      Visit(YoungestOfKind, D.Kind.rawValue());
      for (MCRegUnit RU : D.RUs)
        Visit(YoungestOfKey, CounterData::getRegUnitEventKey(RU, D.Kind));
      return Shadowed;
    };
    auto It = remove_if(reverse(CD.Timeline), RemovePred);
    LLVM_DEBUG({
      auto NumDeleted = std::distance(CD.Timeline.begin(), It.base());
      if (NumDeleted)
        dbgs() << "[EventTracker] Compaction deleted " << NumDeleted
               << " entries of " << CD.IC->getName() << '\n';
    });
    CD.Timeline.erase(CD.Timeline.begin(), It.base());
  }

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
}

void EventTracker::markIndeterminate(InstCounterType T) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked());

  LLVM_DEBUG(dbgs() << "[EventTracker] Marking as indeterminate: "
                    << CD.IC->getName() << "\n");
  CD.IsIndeterminate = true;
  widenCount(CD);
}

bool EventTracker::isIndeterminate(InstCounterType T) const {
  return Counters[T].IsIndeterminate;
}

bool EventTracker::isEquivalentTo(const EventTracker &Other) const {
  assert(Counters.size() == Other.Counters.size());
  assert(Ctx == Other.Ctx && "comparing trackers with different contexts");
  // Timelines are kept sorted by compareRecords, which is a strict total order
  // on the records of a timeline (records with the same MachineInstr are merged
  // at joins, and two records of a MachineInstr recorded in a block have
  // different wait values), so an element-wise compare is exact.
  for (const auto &[A, B] : zip_equal(Counters, Other.Counters)) {
    assert(A.IC == B.IC && "comparing trackers with different counters");
    if (A.Count != B.Count || !timelinesEqual(A, B) ||
        A.IsIndeterminate != B.IsIndeterminate)
      return false;
  }
  return true;
}

unsigned EventTracker::count(InstCounterType T) const {
  return Counters[T].Count;
}

HWEvents EventTracker::getPendingEvents(InstCounterType T) const {
  return Counters[T].Cache.PendingEvents;
}

bool EventTracker::empty() const {
  return all_of(Counters, [](const CounterData &CD) {
    return !CD.isTracked() ||
           (CD.Timeline.empty() && CD.Count == 0 && !CD.IsIndeterminate);
  });
}

void EventTracker::drainCappedRecords(InstCounterType T) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked());

  if (!isCapped(CD))
    return;

  // TL is sorted, so iterate from the start to see oldest records, then bail
  // early.
  unsigned NumAboveCap = 0;
  unsigned Cap = CD.IC->getLimit();
  for (const TimelineEntry &R : CD.Timeline) {
    if (CD.waitOf(R) >= Cap)
      ++NumAboveCap;
    else
      break;
  }

  CD.eraseOldest(NumAboveCap);
}

bool EventTracker::findPersistentRecord(
    InstCounterType T,
    function_ref<bool(const RecordData &, uint32_t WaitValue)> Fn) const {
  const CounterData &CD = Counters[T];
  // The timeline is sorted by descending wait value: walk it in reverse to
  // visit the youngest records first.
  for (const TimelineEntry &R : reverse(CD.Timeline)) {
    if (R.Data->IsPersistent && Fn(*R.Data, CD.waitOf(R)))
      return true;
  }
  return false;
}

std::optional<unsigned>
EventTracker::getWaitValueForYoungest(InstCounterType T,
                                      ArrayRef<MCRegUnit> RegUnits,
                                      std::optional<SingleHWEvent> Kind) const {
  const CounterData &CD = Counters[T];
  if (!CD.isTracked())
    return std::nullopt;
  // Fast path, also guarantees that Kind is an event of the counter.
  if (Kind && !CD.Cache.PendingEvents.contains(*Kind))
    return std::nullopt;

  if (RegUnits.empty()) {
    if (!Kind)
      return std::nullopt;
    auto It = CD.Cache.YoungestByKind.find(*Kind);
    assert(It != CD.Cache.YoungestByKind.end() &&
           "pending events cache is out of sync with the kind cache");
    return CD.waitOf(It->second);
  }

  std::optional<uint32_t> Stamp = CD.getYoungestStamp(RegUnits, Kind);
  if (!Stamp)
    return std::nullopt;
  return CD.waitOf(*Stamp);
}

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
void EventTracker::verify() const {
  if (!MBB)
    llvm_unreachable("EventTracker has no MBB!");

  for (const CounterData &C : Counters) {
    if (!C.isTracked())
      continue;

    const auto OnError = [&]() {
      dbgs() << "EventTracker verification error\n";
      printCounterData(dbgs(), C);
    };

    // Check some basic invariants:
    //  - The stamp of a record cannot exceed the clock.
    //  - The wait value of a record cannot exceed the value of the counter.
    if (C.Watermark > C.Clock) {
      OnError();
      dbgs() << "Watermark=" << C.Watermark << " Clock=" << C.Clock << '\n';
      llvm_unreachable("watermark is ahead of the clock");
    }

    for (const TimelineEntry &CR : C.Timeline) {
      if (CR.Stamp > C.Clock) {
        OnError();
        dbgs() << "Concerning Record: Stamp=" << CR.Stamp
               << " Clock=" << C.Clock << '\n';
        llvm_unreachable("record stamp is ahead of the clock");
      }

      if (!C.isLive(CR.Stamp)) {
        OnError();
        dbgs() << "Concerning Record: Stamp=" << CR.Stamp
               << " Watermark=" << C.Watermark << '\n';
        llvm_unreachable("record stamp is at or below the watermark");
      }

      if (C.waitOf(CR) > C.Count && !isCapped(C)) {
        OnError();
        dbgs() << "Concerning Record:";
        printEntry(dbgs(), CR, C);
        llvm_unreachable("record wait value is out of range");
      }
    }

    // Outside of a block, the timeline is compacted: at most one record per
    // RecordData.
    if (!InBlock) {
      SmallPtrSet<const EventTrackerContext::RecordData *, 16> Seen;
      for (const TimelineEntry &CR : C.Timeline) {
        if (!Seen.insert(CR.Data).second) {
          OnError();
          dbgs() << "Concerning Record:";
          printEntry(dbgs(), CR, C);
          llvm_unreachable("compacted timeline has duplicate records");
        }
      }
    }

    // A pending record implies a non-zero count.
    if (!C.Timeline.empty() && C.Count == 0) {
      OnError();
      llvm_unreachable("records are pending but the count is zero");
    }

    // Check that the timeline is sorted.
    if (!is_sorted(C.Timeline, compareRecords)) {
      OnError();
      llvm_unreachable("live records are not sorted!");
    }

    const CounterData::TimelineCache Expected =
        CounterData::computeCache(C.Timeline);
    if (!(Expected == C.Cache)) {
      OnError();
      dbgs() << "Expected Pending Events: " << Expected.PendingEvents << "\n";
      dbgs() << "Cached Pending Events: " << C.Cache.PendingEvents << "\n";
      dbgs() << "Expected/Cached (RU, Kind) entries: "
             << Expected.YoungestByRegUnit.size() << '/'
             << C.Cache.YoungestByRegUnit.size() << '\n';
      llvm_unreachable("cache is out of sync with the timeline!");
    }
  }
}
#endif

void EventTracker::print(raw_ostream &OS, bool IgnoreEmpty,
                         unsigned Indent) const {
  OS.indent(Indent) << "EventTracker for ";
  MBB->printAsOperand(OS);
  OS << ':';
  if (IgnoreEmpty) {
    if (all_of(Counters, [](const CounterData &CD) { return CD.Count == 0; })) {
      OS << " (empty)\n";
      return;
    }
  }

  OS << '\n';
  for (const CounterData &C : Counters) {
    if (!C.isTracked() || (IgnoreEmpty && C.Count == 0))
      continue;
    printCounterData(OS, C, Indent + 2);
  }
}

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
LLVM_DUMP_METHOD void EventTracker::dump() const {
  dbgs() << '\n';
  print(dbgs());
  dbgs() << '\n';
}
#endif

bool EventTracker::isCapped(const CounterData &CD) const {
  assert(CD.isTracked());
  // A limit of 0 happens with an unknown CPU, handle that gracefully.
  if (!CD.IC->getLimit())
    return false;
  assert(CD.Count <= CD.IC->getLimit() && "Counter already overflowed!");
  return CD.Count >= CD.IC->getLimit();
}

void EventTracker::mergeIncomings(CounterData &OldCData,
                                  ArrayRef<const EventTracker *> Preds) {
  // Build the merged state separately, as `this` may be one of the Preds.
  CounterData CData;
  CData.IC = OldCData.IC;
  // Map of RecordData -> merged wait value. RecordDatas are unique per
  // (MachineInstr, counter), so this merges the records of each MachineInstr.
  DenseMap<const EventTrackerContext::RecordData *, uint32_t> Acc;
  // Largest live span (Clock - Watermark) across predecessors. It bounds every
  // merged wait value, and the merged clock is set to it below so that every
  // stamp live in a predecessor can be rebased without underflow.
  uint32_t LargestSpan = 0;

  for (const EventTracker *Pred : Preds) {
    const CounterData &PredCData = Pred->Counters[CData.IC->getType()];
    assert(PredCData.IC == OldCData.IC);

    // The merged count is the max across predecessors.
    CData.Count = std::max(CData.Count, PredCData.Count);

    CData.IsIndeterminate |= PredCData.IsIndeterminate;

    assert(PredCData.Watermark <= PredCData.Clock);
    LargestSpan = std::max(LargestSpan, PredCData.Clock - PredCData.Watermark);

    for (const TimelineEntry &PredEntry : PredCData.Timeline) {
      // At a join, collapse records from all predecessors with the same
      // MachineInstr into a single record whose wait value is the minimum
      // across predecessors (i.e. the most conservative one).
      uint32_t Wait = PredCData.waitOf(PredEntry);
      auto [It, Inserted] = Acc.try_emplace(PredEntry.Data, Wait);
      if (!Inserted)
        It->second = std::min(It->second, Wait);
    }
  }

  // Rebase all records on a fresh clock. A live record's wait value is below
  // its predecessor's span, so LargestSpan is > every merged wait value and no
  // stamp underflows or lands on the watermark. Stamps are only meaningful
  // relative to the clock.
  CData.Clock = LargestSpan;
  CData.Watermark = 0;
  for (auto [Data, Wait] : Acc)
    CData.Timeline.push_back({Data, CData.Clock - Wait});

  // Sort records by descending wait value for consistent iteration. The order
  // is total, so the iteration order of Acc does not matter.
  sort(CData.Timeline, compareRecords);

  CData.Cache = CounterData::computeCache(CData.Timeline);

  OldCData = std::move(CData);
}

void EventTracker::recordIncomings(ArrayRef<const EventTracker *> Preds) {
  LLVM_DEBUG(if (!Preds.empty()) {
    dbgs() << "[EventTracker] Recording incoming events (merge) from "
              "predecessors:\n";
    for (const EventTracker *Pred : Preds) {
      Pred->print(dbgs(), /*IgnoreEmpty=*/true, /*Indent=*/2);
    }
  });

  // Iterate over all counters that are available to us.
  for (CounterData &OldCData : Counters) {
    if (!OldCData.isTracked()) {
      // FIXME: We should assert that the Preds also don't track this counter.
      continue;
    }

    const InstCounterType T = OldCData.IC->getType();

    // Fast path: with a single predecessor, the merged state is the state of
    // the predecessor. Its timeline is compacted, so it has at most one record
    // per MachineInstr and there is nothing to collapse.
    if (Preds.size() == 1) {
      const CounterData &SinglePred = Preds.front()->Counters[T];
      assert(SinglePred.IC == OldCData.IC);
      // Only false if this tracker is its own predecessor (allowed by
      // enterBlock).
      if (&SinglePred != &OldCData)
        OldCData = SinglePred;
    } else {
      mergeIncomings(OldCData, Preds);
    }
  }

#ifdef EXPENSIVE_CHECKS
  verify();
#endif

  LLVM_DEBUG(if (!Preds.empty()) {
    dbgs() << "[EventTracker] Timeline after recording incomings:\n";
    print(dbgs(), /*IgnoreEmpty=*/true, /*Indent=*/2);
  });
}

EventTrackerRebaser::EventTrackerRebaser(ArrayRef<const EventTracker *> Preds) {
  const auto ByNumber = [](const EventTracker *A, const EventTracker *B) {
    return A->MBB->getNumber() < B->MBB->getNumber();
  };
  const auto SameMBB = [](const EventTracker *A, const EventTracker *B) {
    return A->MBB == B->MBB;
  };

  // Sort by block number for translate. A predecessor may be listed twice.
  SmallVector<const EventTracker *, 4> Sorted(Preds);
  sort(Sorted, ByNumber);
  Sorted.erase(unique(Sorted, SameMBB), Sorted.end());

  for (const EventTracker *Pred : Sorted) {
    PredFrame &Frame = PredFrames.emplace_back();
    Frame.MBBNumber = Pred->MBB->getNumber();
    for (auto [Entry, CD] : zip_equal(Frame.Counters, Pred->Counters))
      Entry = {CD.Clock, CD.Watermark};
  }
}

void EventTrackerRebaser::setNewClocks(const EventTracker &ET) {
  for (auto [NewClock, CD] : zip_equal(NewClocks, ET.Counters))
    NewClock = CD.Clock;
}

std::optional<EventTrackerCheckpoint>
EventTrackerRebaser::translate(const MachineBasicBlock &Pred,
                               EventTrackerCheckpoint PredPoint) const {
  const int Number = Pred.getNumber();
  const auto *It =
      lower_bound(PredFrames, Number,
                  [](const PredFrame &F, int N) { return F.MBBNumber < N; });
  assert(It != PredFrames.end() && It->MBBNumber == Number &&
         "not a predecessor of the entered block");
  const CounterEntry &E = It->Counters[PredPoint.T];

  // Liveness is checked in the predecessor's frame.
  if (PredPoint.Stamp <= E.PredWatermark)
    return std::nullopt;

  // Rebase on the new clock, preserving the wait value. The wait value of a
  // live stamp is below the predecessor's span (Clock - Watermark), which is
  // at most the new clock (see mergeIncomings).
  assert(PredPoint.Stamp <= E.PredClock && "checkpoint is ahead of the clock");
  uint32_t Wait = E.PredClock - PredPoint.Stamp;
  const uint32_t NewClock = NewClocks[PredPoint.T];
  assert(Wait < NewClock && "checkpoint does not fit in the new frame");
  return EventTrackerCheckpoint(PredPoint.T, NewClock - Wait);
}

} // namespace AMDGPU

} // namespace llvm
