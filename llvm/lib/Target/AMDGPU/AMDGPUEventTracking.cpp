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
/// ascending stamp). Ties are broken by kind, then by parent MBB number, so
/// that the order is deterministic.
static bool compareRecords(const RecordImpl &A, const RecordImpl &B) {
  if (A.Stamp != B.Stamp)
    return A.Stamp < B.Stamp;

  // Same wait value but different kind.
  unsigned AKindV = A.Kind.rawValue();
  unsigned BKindV = B.Kind.rawValue();
  if (AKindV != BKindV)
    return AKindV > BKindV;

  const MachineInstr *AMI = A.MI;
  const MachineInstr *BMI = B.MI;
  if (AMI == BMI)
    return false;

  // Same wait value/kind but MIs are in different MBBs: the one in the MBB with
  // the lower number comes first.
  const MachineBasicBlock *Bbb = BMI->getParent();
  const MachineBasicBlock *Abb = AMI->getParent();
  if (Abb != Bbb)
    return Abb->getNumber() < Bbb->getNumber();

  llvm_unreachable("We cannot have two distinct instructions from the same "
                   "MBB, with the same wait value and the same event kind!");
}

static HWEvents calcPendingEvents(const CounterData &CD) {
  HWEvents Res;
  for (const RecordImpl &R : CD.Timeline)
    Res |= R.Kind;
  return Res;
}

/// \returns true if \p CD has several records of the same MachineInstr.
static bool hasDuplicateMIs(const CounterData &CD) {
  SmallPtrSet<const MachineInstr *, 16> Seen;
  return any_of(CD.Timeline,
                [&](const RecordImpl &R) { return !Seen.insert(R.MI).second; });
}

/// \returns true if \p A and \p B have the same records (MI, kind and wait
/// value) in the same order. The clocks of the two timelines may differ and
/// that is fine as the clock is just an implementation detail. Register units
/// are not compared: all records of a MachineInstr in a counter have the same
/// register units.
static bool timelinesEqual(const CounterData &A, const CounterData &B) {
  return equal(A.Timeline, B.Timeline,
               [&](const RecordImpl &RA, const RecordImpl &RB) {
                 return RA.MI == RB.MI && RA.Kind == RB.Kind &&
                        A.waitOf(RA) == B.waitOf(RB);
               });
}

static void printCounterData(raw_ostream &OS, const CounterData &CD,
                             unsigned Indent = 0) {
  assert(CD.isTracked());
  OS.indent(Indent) << CD.IC->getName() << " (Count=" << CD.Count
                    << ", Timeline=" << CD.Timeline.size()
                    << ", Indeterminate=" << CD.IsIndeterminate << ")\n";
  for (const RecordImpl &CR : CD.Timeline) {
    OS.indent(Indent + 2);
    EventTrackerRecord(CR, CD).print(OS);
  }
}
} // namespace

std::optional<uint32_t>
et_detail::CounterData::getYoungestStamp(ArrayRef<MCRegUnit> RegUnits) const {
  // The youngest record has the highest stamp.
  std::optional<uint32_t> Res;
  for (MCRegUnit RU : RegUnits) {
    auto It = YoungestByRegUnit.find(RU);
    if (It != YoungestByRegUnit.end())
      Res = std::max(Res.value_or(0), It->second);
  }
  return Res;
}

CounterData::RegUnitCacheTy
et_detail::CounterData::computeYoungestByRegUnit(const TimelineTy &Timeline) {
  // The timeline is sorted by ascending stamp: walk it from the youngest
  // record so the first stamp seen for a register unit is its youngest.
  RegUnitCacheTy Res;
  for (const RecordImpl &R : reverse(Timeline)) {
    for (MCRegUnit RU : R.RegUnits)
      Res.try_emplace(RU, R.Stamp);
  }
  return Res;
}

void et_detail::CounterData::eraseOldest(unsigned NumRecords) {
  assert(NumRecords <= Timeline.size());
  if (NumRecords == 0)
    return;

  if (NumRecords == Timeline.size()) {
    Timeline.clear();
    YoungestByRegUnit.clear();
    PendingEventsCache = HWEvents();
    return;
  }

  // The cache holds the stamp of the youngest record of each register unit.
  // Records are removed oldest first, and the removed records are strictly
  // older than the kept ones, so an entry is stale iff its record is removed.
  // Only the register units of removed records can have such an entry.
  const uint32_t FirstKeptStamp = Timeline[NumRecords].Stamp;
  assert(Timeline[NumRecords - 1].Stamp < FirstKeptStamp &&
         "removed and kept records must have distinct stamps");
  for (const RecordImpl &R :
       make_range(Timeline.begin(), Timeline.begin() + NumRecords)) {
    for (MCRegUnit RU : R.RegUnits) {
      auto It = YoungestByRegUnit.find(RU);
      if (It != YoungestByRegUnit.end() && It->second < FirstKeptStamp)
        YoungestByRegUnit.erase(It);
    }
  }

  Timeline.erase(Timeline.begin(), Timeline.begin() + NumRecords);
  PendingEventsCache = calcPendingEvents(*this);
}

void EventTrackerRecord::print(raw_ostream &OS, bool PrintMI,
                               unsigned Indent) const {
  OS.indent(Indent) << "Record Kind=" << getKind()
                    << " WaitValue=" << getWaitValue() << " RegUnits=[";
  interleaveComma(
      map_range(getRegUnits(), [](MCRegUnit RU) { return unsigned(RU); }), OS);
  OS << "]: ";
  if (PrintMI && getMI())
    OS << *getMI();
  else
    OS << "MI@" << (void *)getMI() << '\n';
}

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
LLVM_DUMP_METHOD void EventTrackerRecord::dump() const {
  dbgs() << '\n';
  print(dbgs(), /*PrintMI=*/true);
  dbgs() << '\n';
}
#endif

EventTracker::EventTracker(const MachineBasicBlock &MBB,
                           ArrayRef<AMDGPUInstCounter> CounterInfos)
    : MBB(&MBB) {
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
  compact();
  InBlock = false;
}

EventTrackerCheckpoint EventTracker::record(InstCounterType T, MachineInstr &MI,
                                            bool IsPersistent,
                                            SingleHWEvent Kind,
                                            ArrayRef<MCRegUnit> RegUnits,
                                            unsigned Increment) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked() && "recording on an untracked counter");
  assert(CD.IC->getEvents().contains(Kind) && "event is not on this counter");
  assert(Increment > 0 && "an event must increment the counter");
  LLVM_DEBUG(dbgs() << "[EventTracker] Recording " << Kind << " on "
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
  CD.Timeline.emplace_back(MI, IsPersistent, Kind, CD.Clock, RegUnits);

  CD.PendingEventsCache |= Kind;
  for (MCRegUnit RU : RegUnits)
    CD.YoungestByRegUnit[RU] = CD.Clock;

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
        CD.Timeline, [&](const RecordImpl &R) { return CD.waitOf(R) < N; });
    LLVM_DEBUG(
        for (const RecordImpl &R : make_range(CD.Timeline.begin(), RmEnd)) {
          dbgs() << "  | Removing ";
          EventTrackerRecord(R, CD).print(dbgs());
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

void EventTracker::drainIf(
    InstCounterType T, function_ref<bool(const EventTrackerRecord &)> Pred) {
  assert(InBlock && "mutating a tracker outside of a block");
  CounterData &CD = Counters[T];
  assert(CD.isTracked());

  auto *RmBegin = remove_if(CD.Timeline, [&](const RecordImpl &R) {
    if (!Pred(EventTrackerRecord(R, CD)))
      return false;
    LLVM_DEBUG({
      dbgs() << "[EventTracker] DrainIf " << getInstCounterName(T)
             << ": removing ";
      EventTrackerRecord(R, CD).print(dbgs());
    });
    return true;
  });
  if (RmBegin == CD.Timeline.end())
    return;

  // remove_if is stable, so the timeline stays sorted.
  CD.Timeline.erase(RmBegin, CD.Timeline.end());
  CD.rebuildYoungestByRegUnit();
  CD.PendingEventsCache = calcPendingEvents(CD);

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

    // After compaction, we only want to keep:
    //  - Records that have at least one unique (RU, Kind) pair for the whole
    //   timeline. Records with no RUs are checked separately, we also keep
    //   the most recent one of each HWEvent.
    //  - Persistent records
    //
    // The reason the stamp is also taken into account is simple: We want to
    // preserve divergent entries. We can have 2 entries at the same stamp, and
    // we must keep both, not just the first one seen during iteration.
    HWEvents ExistingWithoutRUs;
    DenseMap<std::pair<MCRegUnit, SingleHWEvent>, uint32_t> Existing;
    auto RemovePred = [&](const RecordImpl &R) {
      bool MayDelete = true;
      if (R.RegUnits.empty()) {
        if (!(ExistingWithoutRUs & R.Kind)) {
          ExistingWithoutRUs |= R.Kind;
          MayDelete = false;
        }
      } else {
        for (MCRegUnit RU : R.RegUnits) {
          auto [It, Inserted] = Existing.try_emplace({RU, R.Kind}, R.Stamp);
          if (Inserted || It->second == R.Stamp)
            MayDelete = false;
        }
      }
      return MayDelete && !R.IsPersistent;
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
  return Counters[T].PendingEventsCache;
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
  for (const RecordImpl &R : CD.Timeline) {
    if (CD.waitOf(R) >= Cap)
      ++NumAboveCap;
    else
      break;
  }

  CD.eraseOldest(NumAboveCap);
}

iterator_range<EventTracker::TimelineIt>
EventTracker::getTimeline(InstCounterType T, ArrayRef<MCRegUnit> Hints) const {
  const auto &CD = Counters[T];

  EventTrackerRecordMapper Mapper{&CD};
  if (Hints.empty() || CD.Timeline.empty())
    return map_range(CD.Timeline, Mapper);

  // The range ends after the youngest record that has one of the hinted
  // register units.
  std::optional<uint32_t> EndStamp = CD.getYoungestStamp(Hints);

  // No record mentions any of the hints.
  if (!EndStamp) {
    auto End = map_iterator(CD.Timeline.end(), Mapper);
    return {End, End};
  }

  // Timeline is sorted by Stamp in priority, with other tie breakers, meaning
  // it's safe to search purely with the stamp.
  auto It = upper_bound(
      CD.Timeline, *EndStamp,
      [](unsigned Stamp, const RecordImpl &R) { return Stamp < R.Stamp; });
  return {map_iterator(CD.Timeline.begin(), Mapper), map_iterator(It, Mapper)};
}

std::optional<unsigned>
EventTracker::getWaitValueForYoungest(InstCounterType T,
                                      ArrayRef<MCRegUnit> RegUnits) const {
  const CounterData &CD = Counters[T];
  if (!CD.isTracked())
    return std::nullopt;

  if (std::optional<uint32_t> Stamp = CD.getYoungestStamp(RegUnits))
    return CD.waitOf(*Stamp);
  return std::nullopt;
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
    //  - The register units of a record are sorted and unique.
    if (C.Watermark > C.Clock) {
      OnError();
      dbgs() << "Watermark=" << C.Watermark << " Clock=" << C.Clock << '\n';
      llvm_unreachable("watermark is ahead of the clock");
    }

    for (const RecordImpl &CR : C.Timeline) {
      EventTrackerRecord ETR(CR, C);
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
        ETR.print(dbgs());
        llvm_unreachable("record wait value is out of range");
      }

      if (adjacent_find(CR.RegUnits, std::greater_equal<MCRegUnit>()) !=
          CR.RegUnits.end()) {
        OnError();
        dbgs() << "Concerning Record:";
        ETR.print(dbgs());
        llvm_unreachable("record register units are not sorted and unique");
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

    HWEvents PendingEvents = calcPendingEvents(C);
    if (PendingEvents != C.PendingEventsCache) {
      OnError();
      dbgs() << "Current Pending Events: " << PendingEvents << "\n";
      dbgs() << "Cached Pending Events: " << C.PendingEventsCache << "\n";
      llvm_unreachable("pending events cache is incorrect!");
    }

    if (CounterData::computeYoungestByRegUnit(C.Timeline) !=
        C.YoungestByRegUnit) {
      OnError();
      llvm_unreachable("register unit cache is out of sync with the timeline!");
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
  // Map of MachineInstr* -> record + merged wait value.
  DenseMap<MachineInstr *, std::pair<RecordImpl, unsigned>> Acc;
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

    for (const RecordImpl &PredEntry : PredCData.Timeline) {
      // At a join, collapse records from all predecessors with the same
      // MachineInstr into a single record whose wait value is the minimum
      // across predecessors (i.e. the most conservative one).
      uint32_t Wait = PredCData.waitOf(PredEntry);
      auto [It, Inserted] = Acc.try_emplace(PredEntry.MI, PredEntry, Wait);
      if (!Inserted) {
        // FIXME: Known limitation: records are only identified by their
        // MachineInstr.
        assert(It->second.first.Kind == PredEntry.Kind &&
               "records of the same MachineInstr have different kinds");
        assert(It->second.first.IsPersistent == PredEntry.IsPersistent &&
               "records of the same MachineInstr have different IsPersistent "
               "values");
        assert(It->second.first.RegUnits == PredEntry.RegUnits &&
               "records of the same MachineInstr have different register "
               "units");
        auto &AccVal = It->second.second;
        AccVal = std::min(AccVal, Wait);
      }
    }
  }

  // Rebase all records on a fresh clock. A live record's wait value is below
  // its predecessor's span, so LargestSpan is > every merged wait value and no
  // stamp underflows or lands on the watermark. Stamps are only meaningful
  // relative to the clock.
  CData.Clock = LargestSpan;
  CData.Watermark = 0;
  for (auto &[MI, RecAndWait] : Acc) {
    auto &[Rec, Wait] = RecAndWait;
    Rec.Stamp = CData.Clock - Wait;
    CData.Timeline.push_back(Rec);
  }

  // Sort records by descending wait value for consistent iteration.
  stable_sort(CData.Timeline, compareRecords);

  CData.rebuildYoungestByRegUnit();
  CData.PendingEventsCache = calcPendingEvents(CData);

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
    // the predecessor, unless records of the same MachineInstr must be
    // collapsed (e.g. one carried over a backedge and a younger one).
    const CounterData *SinglePred =
        Preds.size() == 1 ? &Preds.front()->Counters[T] : nullptr;
    assert(!SinglePred || SinglePred->IC == OldCData.IC);
    if (SinglePred && !hasDuplicateMIs(*SinglePred)) {
      // Only false if this tracker is its own predecessor (allowed by
      // enterBlock).
      if (SinglePred != &OldCData)
        OldCData = *SinglePred;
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
