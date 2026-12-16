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
namespace et_detail {

//===----------------------------------------------------------------------===//
// TimelineFrame
//===----------------------------------------------------------------------===//

void TimelineFrame::drain(unsigned N) {
  // Saturates: N > Clock is routine (e.g. a wait on a counter that saw few
  // events).
  Watermark = std::max(Watermark, Clock - std::min<StampT>(N, Clock));
}

std::optional<StampT> TimelineFrame::rebase(StampT S, StampT NewClock) const {
  if (!isLive(S))
    return std::nullopt;

  // The wait value of a live stamp is below the span of this frame, which is
  // at most the new clock: the new stamp does not underflow, and is above a
  // watermark of 0.
  const uint32_t Wait = getWaitValue(S);
  assert(Wait < NewClock && "stamp does not fit in the new frame");
  return NewClock - Wait;
}

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
void TimelineFrame::verify(function_ref<void()> OnError) const {
  if (Watermark > Clock) {
    OnError();
    dbgs() << "Watermark=" << Watermark << " Clock=" << Clock << '\n';
    llvm_unreachable("watermark is ahead of the clock");
  }
}
#endif

//===----------------------------------------------------------------------===//
// TimelineRecord
//===----------------------------------------------------------------------===//

bool TimelineRecord::compare(const TimelineRecord &A, const TimelineRecord &B) {
  if (A.Stamp != B.Stamp)
    return A.Stamp < B.Stamp;
  return A.Info->Ord < B.Info->Ord;
}

//===----------------------------------------------------------------------===//
// InstCounterTimeline
//===----------------------------------------------------------------------===//

StampT InstCounterTimeline::append(const EventInfo &Info) {
  // Ticking the clock ages every pre-existing record by the increment.
  Frame.tick(Info.Increment);
  // NOTE: Unlike join, we do not collapse with a previous record of the same
  // EventInfo. Having two such records is fine: one is carried over from a
  // backedge and the other is from a more recent iteration. We'll remove it at
  // compaction. This keeps the `record` operation fast.
  Records.push_back({&Info, Frame.getClock()});
  return Frame.getClock();
}

unsigned InstCounterTimeline::countWaitValuesAtLeast(unsigned N) const {
  // The timeline is sorted by descending wait value, so the matching records
  // form a prefix.
  const auto *End = find_if(
      Records, [&](const TimelineRecord &R) { return getWaitValue(R) < N; });
  return End - Records.begin();
}

void InstCounterTimeline::drain(
    unsigned N, function_ref<void(ArrayRef<TimelineRecord> Dead)> BeforeErase) {
  Frame.drain(N);

  // With N = 0, every record is dead.
  const unsigned NumDead = N == 0 ? size() : countWaitValuesAtLeast(N);
  if (!NumDead)
    return;

  // NOTE: we could eventually do a "lazy deletion" and remove later, because
  // raising the watermark is enough to mark records as dead. It makes things a
  // bit more complicated (have to handle potentially dead records) but may be
  // worth considering later.
  BeforeErase(getRecords().take_front(NumDead));
  eraseOldest(NumDead);
}

void InstCounterTimeline::eraseOldest(unsigned N) {
  assert(N <= Records.size());
  Records.erase(Records.begin(), Records.begin() + N);
}

InstCounterTimeline
InstCounterTimeline::join(ArrayRef<const InstCounterTimeline *> Preds) {
  // Joined wait value of each EventInfo. EventInfos are unique per
  // (MachineInstr, counter), so this collapses the records of each
  // MachineInstr.
  DenseMap<const EventInfo *, uint32_t> Acc;
  // Every joined wait value is below the largest span across predecessors.
  uint32_t LargestSpan = 0;

  for (const InstCounterTimeline *Pred : Preds) {
    LargestSpan = std::max(LargestSpan, Pred->Frame.getSpan());

    for (const TimelineRecord &R : Pred->Records) {
      const uint32_t Wait = Pred->getWaitValue(R);
      auto [It, Inserted] = Acc.try_emplace(R.Info, Wait);
      if (!Inserted)
        It->second = std::min(It->second, Wait);
    }
  }

  InstCounterTimeline Joined;
  Joined.Frame = TimelineFrame::forSpan(LargestSpan);
  for (auto [Info, Wait] : Acc)
    Joined.Records.push_back({Info, Joined.Frame.getClock() - Wait});

  // The order is total, so the iteration order of Acc does not matter.
  sort(Joined.Records, TimelineRecord::compare);
  return Joined;
}

bool InstCounterTimeline::isEquivalentTo(
    const InstCounterTimeline &Other) const {
  // Records are compared by EventInfo, which is unique per (MI, counter).
  // Timelines are sorted by a strict total order (see
  // TimelineRecord::compare), so an element-wise compare is exact.
  return equal(Records, Other.Records,
               [&](const TimelineRecord &A, const TimelineRecord &B) {
                 return A.Info == B.Info &&
                        getWaitValue(A) == Other.getWaitValue(B);
               });
}

void InstCounterTimeline::printRecord(raw_ostream &OS,
                                      const TimelineRecord &R) const {
  const EventInfo &Info = *R.Info;
  OS << "Record Kind=" << Info.Kind << " WaitValue=" << getWaitValue(R)
     << " RegUnits=[";
  interleaveComma(
      map_range(Info.RUs, [](MCRegUnit RU) { return unsigned(RU); }), OS);
  OS << "]: ";
  if (Info.MI)
    OS << *Info.MI;
  else
    OS << "MI@null\n";
}

void InstCounterTimeline::print(raw_ostream &OS, unsigned Indent) const {
  for (const TimelineRecord &R : Records) {
    OS.indent(Indent);
    printRecord(OS, R);
  }
}

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
void InstCounterTimeline::verify(function_ref<void()> OnError) const {
  Frame.verify(OnError);

  for (const TimelineRecord &R : Records) {
    if (R.Stamp > Frame.getClock()) {
      OnError();
      dbgs() << "Concerning Record: Stamp=" << R.Stamp
             << " Clock=" << Frame.getClock() << '\n';
      llvm_unreachable("record stamp is ahead of the clock");
    }

    if (!Frame.isLive(R.Stamp)) {
      OnError();
      dbgs() << "Concerning Record: Stamp=" << R.Stamp
             << " Watermark=" << Frame.getWatermark() << '\n';
      llvm_unreachable("record stamp is at or below the watermark");
    }
  }

  if (!is_sorted(Records, TimelineRecord::compare)) {
    OnError();
    llvm_unreachable("live records are not sorted!");
  }
}
#endif

//===----------------------------------------------------------------------===//
// InstCounterQueryCache
//===----------------------------------------------------------------------===//

/// Encoding: the register unit is in the low 16 bits, and the kind above it
/// (raw value + 1, or 0 for any kind).
///
/// The register unit must stay in the low bits: the default hash of integers
/// (`Val * 37`) only spreads low bits, so with this layout the keys of a
/// register unit share a bucket chain, but different register units do not.
InstCounterQueryCache::RegUnitEventKey
InstCounterQueryCache::makeKey(MCRegUnit RU, std::optional<SingleHWEvent> K) {
  const unsigned RUValue = static_cast<unsigned>(RU);
  assert(RUValue <= 0xFFFF && "register unit does not fit in the key");
  const uint32_t KindValue = K ? uint32_t(K->rawValue()) + 1 : 0;
  return RUValue | (KindValue << 16);
}

InstCounterQueryCache::InstCounterQueryCache(ArrayRef<TimelineRecord> Records) {
  // The timeline is sorted by ascending stamp: walk it from the youngest
  // record so the first stamp seen for a key is its youngest.
  for (const TimelineRecord &R : reverse(Records)) {
    const EventInfo &Info = *R.Info;
    for (MCRegUnit RU : Info.RUs) {
      YoungestByRegUnit.try_emplace(makeKey(RU, Info.Kind), R.Stamp);
      YoungestByRegUnit.try_emplace(makeKey(RU), R.Stamp);
    }
    YoungestByKind.try_emplace(Info.Kind, R.Stamp);
    PendingEvents |= Info.Kind;
  }
}

void InstCounterQueryCache::append(const TimelineRecord &R) {
  const EventInfo &Info = *R.Info;
  PendingEvents |= Info.Kind;
  YoungestByKind[Info.Kind] = R.Stamp;
  for (MCRegUnit RU : Info.RUs) {
    YoungestByRegUnit[makeKey(RU, Info.Kind)] = R.Stamp;
    YoungestByRegUnit[makeKey(RU)] = R.Stamp;
  }
}

void InstCounterQueryCache::eraseOldest(ArrayRef<TimelineRecord> Records,
                                        unsigned N) {
  assert(N <= Records.size());
  if (N == 0)
    return;

  if (N == Records.size()) {
    YoungestByRegUnit.clear();
    YoungestByKind.clear();
    PendingEvents = HWEvents();
    return;
  }

  // The caches hold the stamp of the youngest record of each key. Records are
  // removed oldest first, and the removed records are strictly older than the
  // kept ones, so an entry is stale iff its record is removed, i.e. iff its
  // stamp is below the first kept stamp. Only the keys of removed records can
  // have such an entry.
  const StampT FirstKept = Records[N].Stamp;
  assert(Records[N - 1].Stamp < FirstKept &&
         "removed and kept records must have distinct stamps");
  const auto EraseIfStale = [&](RegUnitEventKey Key) {
    auto It = YoungestByRegUnit.find(Key);
    if (It != YoungestByRegUnit.end() && It->second < FirstKept)
      YoungestByRegUnit.erase(It);
  };
  for (const TimelineRecord &R : Records.take_front(N)) {
    for (MCRegUnit RU : R.Info->RUs) {
      EraseIfStale(makeKey(RU, R.Info->Kind));
      EraseIfStale(makeKey(RU));
    }
  }

  const HWEvents Pending = PendingEvents;
  for (HWEvents K : Pending) {
    auto It = YoungestByKind.find(SingleHWEvent::encode(K));
    assert(It != YoungestByKind.end() && "kind cache out of sync");
    if (It->second < FirstKept) {
      YoungestByKind.erase(It);
      PendingEvents -= K;
    }
  }
}

std::optional<StampT>
InstCounterQueryCache::findYoungest(ArrayRef<MCRegUnit> RUs,
                                    std::optional<SingleHWEvent> Kind) const {
  // Fast path, also guarantees that Kind is an event of the counter.
  if (Kind && !PendingEvents.contains(*Kind))
    return std::nullopt;

  if (RUs.empty()) {
    if (!Kind)
      return std::nullopt;
    auto It = YoungestByKind.find(*Kind);
    assert(It != YoungestByKind.end() &&
           "pending events cache is out of sync with the kind cache");
    return It->second;
  }

  // The youngest record has the highest stamp.
  std::optional<StampT> Res;
  for (MCRegUnit RU : RUs) {
    auto It = YoungestByRegUnit.find(makeKey(RU, Kind));
    if (It != YoungestByRegUnit.end())
      Res = std::max(Res.value_or(0), It->second);
  }
  return Res;
}

bool InstCounterQueryCache::operator==(
    const InstCounterQueryCache &Other) const {
  return YoungestByRegUnit == Other.YoungestByRegUnit &&
         YoungestByKind == Other.YoungestByKind &&
         PendingEvents == Other.PendingEvents;
}

//===----------------------------------------------------------------------===//
// InstCounterTracker
//===----------------------------------------------------------------------===//

#ifndef NDEBUG
/// Prints \p Counter if `-amdgpu-event-tracker-print-all` is set.
static void printIfRequested(const InstCounterTracker &Counter) {
  if (!EventTrackerPrintAll)
    return;
  dbgs().indent(2) << "Updated Timeline:\n";
  Counter.print(dbgs(), /*Indent=*/4);
}
#endif

bool InstCounterTracker::isCapped() const {
  // A limit of 0 happens with an unknown CPU, handle that gracefully.
  const unsigned Limit = IC->getLimit();
  if (!Limit)
    return false;
  assert(Count <= Limit && "Counter already overflowed!");
  return Count >= Limit;
}

void InstCounterTracker::eraseOldest(unsigned N) {
  // The cache is updated from the records, so before they are erased.
  Cache.eraseOldest(Timeline.getRecords(), N);
  Timeline.eraseOldest(N);
}

StampT InstCounterTracker::record(const EventInfo &Info) {
  if (!isCapped()) {
    Count += Info.Increment;
    if (IC->getLimit())
      Count = std::min<uint32_t>(Count, IC->getLimit());
  }

  const StampT S = Timeline.append(Info);
  Cache.append(Timeline.getRecords().back());
  LLVM_DEBUG(printIfRequested(*this));
  return S;
}

void InstCounterTracker::drain(unsigned N) {
  Timeline.drain(N, [&](ArrayRef<TimelineRecord> Dead) {
    // A full drain removes everything: no need to list the records.
    LLVM_DEBUG(if (N != 0) for (const TimelineRecord &R : Dead) {
      dbgs() << "  | Removing ";
      Timeline.printRecord(dbgs(), R);
    });
    Cache.eraseOldest(Timeline.getRecords(), Dead.size());
  });

  Count = std::min<uint32_t>(Count, N);
  // Only a full drain guarantees that no untracked event is left.
  if (N == 0) {
    IsIndeterminate = false;
    LLVM_DEBUG(dbgs() << "  | => Timeline cleared\n");
    return;
  }

  LLVM_DEBUG(dbgs() << "  | => Updated Count:" << Count << '\n');
  LLVM_DEBUG(printIfRequested(*this));
}

void InstCounterTracker::drainIf(function_ref<bool(const EventInfo &)> Pred) {
  // Wait values are derived from the clock, so removing a record from the
  // middle of the timeline does not change the wait values of the others.
  const unsigned NumErased = Timeline.eraseIf([&](const TimelineRecord &R) {
    // Non-persistent records are not visible to clients.
    if (!R.Info->IsPersistent || !Pred(*R.Info))
      return false;
    LLVM_DEBUG({
      dbgs() << "[EventTracker] DrainIf " << IC->getName() << ": removing ";
      Timeline.printRecord(dbgs(), R);
    });
    return true;
  });
  if (!NumErased)
    return;

  // Compaction never removes a record because of a persistent one, so the
  // older records that the removed ones shadowed are still in the timeline:
  // rebuilding the cache from it is exact.
  Cache = InstCounterQueryCache(Timeline.getRecords());
  LLVM_DEBUG(printIfRequested(*this));
}

void InstCounterTracker::drainCappedRecords() {
  if (!isCapped())
    return;
  eraseOldest(Timeline.countWaitValuesAtLeast(IC->getLimit()));
}

bool InstCounterTracker::widen() {
  if (!IC->getLimit())
    return false;
  LLVM_DEBUG(dbgs() << "[EventTracker] Widening " << IC->getName() << "\n");
  Count = IC->getLimit();
  return true;
}

void InstCounterTracker::markIndeterminate() {
  IsIndeterminate = true;
  widen();
}

void InstCounterTracker::compact() {
  // A single record is never shadowed.
  if (Timeline.size() <= 1)
    return;

  // See EventTracker::exitBlock for what is kept. Only non-persistent records
  // shadow others: a persistent record may be removed out of order later (see
  // drainIf), which must not expose a hole where the records it shadowed used
  // to be.
  //
  // A removed record is never the youngest record of any of its keys, so the
  // cache is left untouched.
  SmallPtrSet<const EventInfo *, 16> SeenInfos;
  // Avoids repeated growth of the set on long timelines.
  SeenInfos.reserve(Timeline.size());
  // Stamp of the youngest non-persistent record of each kind and of each
  // (RU, Kind) pair seen so far.
  SmallDenseMap<SingleHWEvent::value_type, StampT, 8> YoungestOfKind;
  DenseMap<InstCounterQueryCache::RegUnitEventKey, StampT> YoungestOfKey;
  // Visits the records youngest first.
  auto RemovePred = [&](const TimelineRecord &R) {
    if (!SeenInfos.insert(R.Info).second)
      return true;

    const EventInfo &Info = *R.Info;
    if (Info.IsPersistent)
      return false;

    bool Shadowed = true;
    const auto Visit = [&](auto &Map, auto Key) {
      auto [It, Inserted] = Map.try_emplace(Key, R.Stamp);
      // Records with the same stamp (they come from a join) do not shadow
      // each other: all of them are kept, whatever their order.
      if (Inserted || It->second == R.Stamp)
        Shadowed = false;
    };
    Visit(YoungestOfKind, Info.Kind.rawValue());
    for (MCRegUnit RU : Info.RUs)
      Visit(YoungestOfKey, InstCounterQueryCache::makeKey(RU, Info.Kind));
    return Shadowed;
  };
  [[maybe_unused]] const unsigned NumErased = Timeline.eraseIf(RemovePred);
  LLVM_DEBUG({
    if (NumErased)
      dbgs() << "[EventTracker] Compaction deleted " << NumErased
             << " records of " << IC->getName() << '\n';
  });
}

InstCounterTracker
InstCounterTracker::join(const AMDGPUInstCounter &IC,
                         ArrayRef<const InstCounterTracker *> Preds) {
  InstCounterTracker Joined;
  Joined.IC = &IC;

  SmallVector<const InstCounterTimeline *, 4> PredTimelines;
  PredTimelines.reserve(Preds.size());
  for (const InstCounterTracker *Pred : Preds) {
    assert(Pred->IC == &IC);
    Joined.Count = std::max(Joined.Count, Pred->Count);
    Joined.IsIndeterminate |= Pred->IsIndeterminate;
    PredTimelines.push_back(&Pred->Timeline);
  }

  Joined.Timeline = InstCounterTimeline::join(PredTimelines);
  Joined.Cache = InstCounterQueryCache(Joined.Timeline.getRecords());
  return Joined;
}

std::optional<unsigned> InstCounterTracker::getWaitValueForYoungest(
    ArrayRef<MCRegUnit> RUs, std::optional<SingleHWEvent> Kind) const {
  const std::optional<StampT> S = Cache.findYoungest(RUs, Kind);
  if (!S)
    return std::nullopt;
  return Timeline.getFrame().getWaitValue(*S);
}

bool InstCounterTracker::findPersistentRecord(
    function_ref<bool(const EventInfo &, uint32_t WaitValue)> Fn) const {
  // The timeline is sorted by descending wait value: walk it in reverse to
  // visit the youngest records first.
  for (const TimelineRecord &R : reverse(Timeline.getRecords())) {
    if (R.Info->IsPersistent && Fn(*R.Info, Timeline.getWaitValue(R)))
      return true;
  }
  return false;
}

bool InstCounterTracker::isEquivalentTo(const InstCounterTracker &Other) const {
  return Count == Other.Count && IsIndeterminate == Other.IsIndeterminate &&
         Timeline.isEquivalentTo(Other.Timeline);
}

void InstCounterTracker::print(raw_ostream &OS, unsigned Indent) const {
  OS.indent(Indent) << IC->getName() << " (Count=" << Count
                    << ", Timeline=" << Timeline.size()
                    << ", Indeterminate=" << IsIndeterminate << ")\n";
  Timeline.print(OS, Indent + 2);
}

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
void InstCounterTracker::verify(bool IsCompacted) const {
  const auto OnError = [&]() {
    dbgs() << "EventTracker verification error\n";
    print(dbgs());
  };

  Timeline.verify(OnError);

  // The wait value of a record cannot exceed the value of the counter.
  for (const TimelineRecord &R : Timeline.getRecords()) {
    if (Timeline.getWaitValue(R) > Count && !isCapped()) {
      OnError();
      dbgs() << "Concerning Record:";
      Timeline.printRecord(dbgs(), R);
      llvm_unreachable("record wait value is out of range");
    }
  }

  // A compacted timeline has at most one record per EventInfo.
  if (IsCompacted) {
    SmallPtrSet<const EventInfo *, 16> Seen;
    for (const TimelineRecord &R : Timeline.getRecords()) {
      if (!Seen.insert(R.Info).second) {
        OnError();
        dbgs() << "Concerning Record:";
        Timeline.printRecord(dbgs(), R);
        llvm_unreachable("compacted timeline has duplicate records");
      }
    }
  }

  // A pending record implies a non-zero count.
  if (!Timeline.empty() && Count == 0) {
    OnError();
    llvm_unreachable("records are pending but the count is zero");
  }

  const InstCounterQueryCache Expected(Timeline.getRecords());
  if (!(Expected == Cache)) {
    OnError();
    dbgs() << "Expected Pending Events: " << Expected.getPendingEvents()
           << "\n";
    dbgs() << "Cached Pending Events: " << Cache.getPendingEvents() << "\n";
    llvm_unreachable("cache is out of sync with the timeline!");
  }
}
#endif

} // namespace et_detail

//===----------------------------------------------------------------------===//
// EventTrackerContext
//===----------------------------------------------------------------------===//

EventTrackerContext::EventInfo::EventInfo(EventTrackerContext &Ctx,
                                          MachineInstr *MI, SingleHWEvent Kind,
                                          bool IsPersistent,
                                          ArrayRef<MCRegUnit> InRUs,
                                          uint8_t Increment)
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

const EventTrackerContext::EventInfo *
EventTrackerContext::getOrCreate(MachineInstr *MI,
                                 const AMDGPUInstCounter &IC) {
  const KeyT Key = {MI, IC.getType()};
  if (const EventInfo *Info = Events.lookup(Key))
    return Info;

  static_assert(std::is_trivially_destructible_v<EventInfo>,
                "EventInfo is not trivially destructible and thus not safe to "
                "allocate in the arena!");
  // compute() may use the map (e.g. through a nested getOrCreate), so do not
  // hold a reference into it across the call.
  EventInfo *Info =
      new (Alloc.Allocate<EventInfo>()) EventInfo(compute(MI, IC));
  assert(Info->MI == MI && "computed the EventInfo of another MachineInstr");
  assert(IC.getEvents().contains(Info->Kind) && "event is not on this counter");
  Info->Ord = NextOrd++;
  [[maybe_unused]] bool Inserted = Events.try_emplace(Key, Info).second;
  assert(Inserted && "EventInfo computed twice");
  return Info;
}

//===----------------------------------------------------------------------===//
// EventTracker
//===----------------------------------------------------------------------===//

EventTracker::EventTracker(EventTrackerContext &Ctx,
                           const MachineBasicBlock &MBB,
                           ArrayRef<AMDGPUInstCounter> CounterInfos)
    : Ctx(&Ctx), MBB(&MBB), Counters(CounterInfos) {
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
  // Capture the frames of the predecessors before the join overwrites them:
  // this tracker may be one of them.
  EventTrackerRebaser RB(Preds);
  joinPredecessors(Preds);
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
  for (InstCounterTracker &Counter : Counters)
    Counter.compact();

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
  // TODO: Free the caches in release builds ? The verifier can use them
  //       in debug builds, but in release builds nothing needs them.
}

et_detail::TimelineFrame EventTracker::getFrame(InstCounterType T) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  return Counter ? Counter->getTimeline().getFrame()
                 : et_detail::TimelineFrame();
}

EventTrackerCheckpoint EventTracker::record(InstCounterType T,
                                            MachineInstr &MI) {
  assert(InBlock && "mutating a tracker outside of a block");
  InstCounterTracker &Counter = Counters[T];
  const EventInfo *Info = Ctx->getOrCreate(&MI, *Counter.IC);
  LLVM_DEBUG(dbgs() << "[EventTracker] Recording " << Info->Kind << " on "
                    << Counter.IC->getName();
             if (Info->Increment != 1) dbgs()
             << " (x" << unsigned(Info->Increment) << ')';
             dbgs() << ": " << MI);

  const StampT S = Counter.record(*Info);

#ifdef EXPENSIVE_CHECKS
  verify();
#endif

  return EventTrackerCheckpoint(T, S);
}

std::optional<unsigned>
EventTracker::getWaitValue(EventTrackerCheckpoint CP) const {
  const TimelineFrame &Frame = Counters[CP.T].getTimeline().getFrame();
  if (!Frame.isLive(CP.Stamp))
    return std::nullopt;
  return Frame.getWaitValue(CP.Stamp);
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
  for (const auto &[Counter, OldCounter] : zip_equal(Counters, Old.Counters)) {
    assert(Counter.IC == OldCounter.IC &&
           "widening trackers with different counters");
    // Only the count grew: widen it to the limit.
    if (OldCounter.getCount() < Counter.getCount() &&
        Counter.getTimeline().isEquivalentTo(OldCounter.getTimeline())) {
      if (Counter.widen())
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
  LLVM_DEBUG(dbgs() << "[EventTracker] Drain " << getInstCounterName(T)
                    << " at " << N << '\n');
  Counters[T].drain(N);

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
}

void EventTracker::drainIf(InstCounterType T,
                           function_ref<bool(const EventInfo &)> Pred) {
  assert(InBlock && "mutating a tracker outside of a block");
  Counters[T].drainIf(Pred);

#ifdef EXPENSIVE_CHECKS
  verify();
#endif
}

void EventTracker::markIndeterminate(InstCounterType T) {
  assert(InBlock && "mutating a tracker outside of a block");
  InstCounterTracker &Counter = Counters[T];
  LLVM_DEBUG(dbgs() << "[EventTracker] Marking as indeterminate: "
                    << Counter.IC->getName() << "\n");
  Counter.markIndeterminate();
}

bool EventTracker::isIndeterminate(InstCounterType T) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  return Counter && Counter->isIndeterminate();
}

bool EventTracker::isEquivalentTo(const EventTracker &Other) const {
  assert(Counters.size() == Other.Counters.size());
  assert(Ctx == Other.Ctx && "comparing trackers with different contexts");
  for (const auto &[A, B] : zip_equal(Counters, Other.Counters)) {
    assert(A.IC == B.IC && "comparing trackers with different counters");
    if (!A.isEquivalentTo(B))
      return false;
  }
  return true;
}

unsigned EventTracker::count(InstCounterType T) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  return Counter ? Counter->getCount() : 0;
}

HWEvents EventTracker::getPendingEvents(InstCounterType T) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  return Counter ? Counter->getCache().getPendingEvents() : HWEvents();
}

bool EventTracker::empty() const {
  return all_of(Counters, [](const InstCounterTracker &Counter) {
    return Counter.empty();
  });
}

void EventTracker::drainCappedRecords(InstCounterType T) {
  assert(InBlock && "mutating a tracker outside of a block");
  Counters[T].drainCappedRecords();
}

bool EventTracker::findPersistentRecord(
    InstCounterType T,
    function_ref<bool(const EventInfo &, uint32_t WaitValue)> Fn) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  return Counter && Counter->findPersistentRecord(Fn);
}

std::optional<unsigned>
EventTracker::getWaitValueForYoungest(InstCounterType T,
                                      ArrayRef<MCRegUnit> RegUnits,
                                      std::optional<SingleHWEvent> Kind) const {
  const InstCounterTracker *Counter = Counters.getOrNull(T);
  if (!Counter)
    return std::nullopt;
  return Counter->getWaitValueForYoungest(RegUnits, Kind);
}

#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
void EventTracker::verify() const {
  if (!MBB)
    llvm_unreachable("EventTracker has no MBB!");

  // Outside of a block, the timelines are compacted.
  for (const InstCounterTracker &Counter : Counters)
    Counter.verify(/*IsCompacted=*/!InBlock);
}
#endif

void EventTracker::print(raw_ostream &OS, bool IgnoreEmpty,
                         unsigned Indent) const {
  OS.indent(Indent) << "EventTracker for ";
  MBB->printAsOperand(OS);
  OS << ':';
  const auto IsZero = [](const InstCounterTracker &Counter) {
    return Counter.getCount() == 0;
  };
  if (IgnoreEmpty && all_of(Counters, IsZero)) {
    OS << " (empty)\n";
    return;
  }

  OS << '\n';
  for (const InstCounterTracker &Counter : Counters) {
    if (IgnoreEmpty && IsZero(Counter))
      continue;
    Counter.print(OS, Indent + 2);
  }
}

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
LLVM_DUMP_METHOD void EventTracker::dump() const {
  dbgs() << '\n';
  print(dbgs());
  dbgs() << '\n';
}
#endif

void EventTracker::joinPredecessors(ArrayRef<const EventTracker *> Preds) {
  LLVM_DEBUG(if (!Preds.empty()) {
    dbgs() << "[EventTracker] Joining predecessors:\n";
    for (const EventTracker *Pred : Preds) {
      Pred->print(dbgs(), /*IgnoreEmpty=*/true, /*Indent=*/2);
    }
  });

  for (InstCounterTracker &Counter : Counters) {
    const InstCounterType T = Counter.IC->getType();

    // Fast path: with a single predecessor, the joined state is the state of
    // the predecessor. Its timeline is compacted, so it has at most one record
    // per MachineInstr and there is nothing to collapse.
    if (Preds.size() == 1) {
      const InstCounterTracker &SinglePred = Preds.front()->Counters[T];
      assert(SinglePred.IC == Counter.IC);
      // Only false if this tracker is its own predecessor (allowed by
      // enterBlock).
      if (&SinglePred != &Counter)
        Counter = SinglePred;
      continue;
    }

    SmallVector<const InstCounterTracker *, 4> PredCounters;
    PredCounters.reserve(Preds.size());
    for (const EventTracker *Pred : Preds)
      PredCounters.push_back(&Pred->Counters[T]);
    Counter = InstCounterTracker::join(*Counter.IC, PredCounters);
  }

#ifdef EXPENSIVE_CHECKS
  verify();
#endif

  LLVM_DEBUG(if (!Preds.empty()) {
    dbgs() << "[EventTracker] State after join:\n";
    print(dbgs(), /*IgnoreEmpty=*/true, /*Indent=*/2);
  });
}

//===----------------------------------------------------------------------===//
// EventTrackerRebaser
//===----------------------------------------------------------------------===//

EventTrackerRebaser::EventTrackerRebaser(ArrayRef<const EventTracker *> Preds) {
  const auto ByNumber = [](const EventTracker *A, const EventTracker *B) {
    return A->getMBB().getNumber() < B->getMBB().getNumber();
  };
  const auto SameMBB = [](const EventTracker *A, const EventTracker *B) {
    return &A->getMBB() == &B->getMBB();
  };

  // Sort by block number for translate. A predecessor may be listed twice.
  SmallVector<const EventTracker *, 4> Sorted(Preds);
  sort(Sorted, ByNumber);
  Sorted.erase(unique(Sorted, SameMBB), Sorted.end());

  for (const EventTracker *Pred : Sorted) {
    PredFrame &Frame = PredFrames.emplace_back();
    Frame.MBBNumber = Pred->getMBB().getNumber();
    for (InstCounterType T : inst_counter_types())
      Frame.Counters[T] = Pred->getFrame(T);
  }
}

void EventTrackerRebaser::setNewClocks(const EventTracker &ET) {
  for (InstCounterType T : inst_counter_types())
    NewClocks[T] = ET.getFrame(T).getClock();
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
  const std::optional<StampT> S =
      It->Counters[PredPoint.T].rebase(PredPoint.Stamp, NewClocks[PredPoint.T]);
  if (!S)
    return std::nullopt;
  return EventTrackerCheckpoint(PredPoint.T, *S);
}

} // namespace AMDGPU

} // namespace llvm
