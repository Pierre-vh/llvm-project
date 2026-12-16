//===- AMDGPUEventTrackingTest.cpp ------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

// FIXME: Tests are extensively written by AI and cannot go upstream-as is.
//        They must be rewritten. I need to do a pass over them to check
//        whether they make sense.
//
// FIXME: All tests use isUnique=false, need to re-think tests and add some
//        that depend on it.
//
// Testcases missing:
//   - Compaction:
//      - Check we preserve insts without RUs.

#include "AMDGPUEventTracking.h"
#include "AMDGPUNewInsertWaitcntsUtils.h"
#include "AMDGPUUnitTests.h"
#include "AMDGPUWaitcntUtils.h"
#include "MCTargetDesc/AMDGPUMCTargetDesc.h"
#include "llvm/CodeGen/MachineFunction.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "gtest/gtest.h"

using namespace llvm;
using namespace llvm::AMDGPU;

namespace {

/// By default, records have the same kind and register units as in
/// AMDGPUNewInsertWaitcnts, and are persistent so that \ref
/// EventTracker::finalize keeps every record. Tests can override this per
/// (MI, counter) with \ref setSpec, before the first record.
class TestEventTrackerContext final : public EventTrackerContext {
public:
  struct Spec {
    SingleHWEvent Kind;
    bool IsPersistent;
    SmallVector<MCRegUnit, 4> RUs;
    uint8_t Increment = 1;

    bool operator==(const Spec &O) const {
      return Kind == O.Kind && IsPersistent == O.IsPersistent && RUs == O.RUs &&
             Increment == O.Increment;
    }
  };

  /// Sets the spec of the records of \p MI on \p T.
  /// \returns false if a different spec was already set.
  bool setSpec(MachineInstr &MI, InstCounterType T, Spec S) {
    auto [It, Inserted] = Specs.try_emplace({&MI, T}, S);
    return Inserted || It->second == S;
  }

  /// Number of calls to \ref compute.
  unsigned NumComputed = 0;

protected:
  EventInfo compute(MachineInstr *MI, const AMDGPUInstCounter &IC) override {
    ++NumComputed;
    auto It = Specs.find({MI, IC.getType()});
    if (It != Specs.end())
      return EventInfo(*this, MI, It->second.Kind, It->second.IsPersistent,
                       It->second.RUs, It->second.Increment);

    const MachineFunction &MF = *MI->getMF();
    const GCNSubtarget &ST = MF.getSubtarget<GCNSubtarget>();
    const HWEvents Events =
        getEventsFor(*MI, ST, /*IsExpertMode=*/false, /*TgSplit=*/false) &
        IC.getEvents();
    SmallVector<MCRegUnit, 8> RegUnits;
    getTrackedRegUnits(*ST.getInstrInfo(), *ST.getRegisterInfo(),
                       MF.getRegInfo(), *MI, IC.getType(), RegUnits);
    return EventInfo(*this, MI, SingleHWEvent::encode(Events),
                     /*IsPersistent=*/true, RegUnits);
  }

private:
  DenseMap<std::pair<MachineInstr *, InstCounterType>, Spec> Specs;
};

class AMDGPUGFX12EventTrackingTest : public AMDGPUCodeGenTestBase {
public:
  void SetUp() override { setUpImpl("amdgpu12.00-amd-amdhsa", "", ""); }

  /// \returns the tracker of \p MBB, creating it if needed.
  EventTracker &getTracker(const MachineBasicBlock &MBB) {
    const GCNSubtarget &ST = MBB.getParent()->getSubtarget<GCNSubtarget>();
    // EventTracker stores pointers into the counter list, so it must outlive
    // the trackers.
    if (Counters.empty())
      Counters = getCounters(ST, /*IsExpertMode=*/false);
    auto &Entry = Trackers[&MBB];
    if (!Entry)
      Entry = std::make_unique<EventTracker>(Ctx, MBB, Counters);
    return *Entry;
  }

  /// Records \p MI on \p T in \p ET, after setting the spec of its records
  /// (see \ref TestEventTrackerContext::setSpec).
  EventTrackerCheckpoint record(EventTracker &ET, InstCounterType T,
                                MachineInstr &MI, bool IsPersistent,
                                SingleHWEvent Kind,
                                ArrayRef<MCRegUnit> RUs = {},
                                uint8_t Increment = 1) {
    if (!Ctx.setSpec(
            MI, T,
            {Kind, IsPersistent, SmallVector<MCRegUnit, 4>(RUs), Increment}))
      ADD_FAILURE() << "records of the same (MI, counter) with different specs";
    return ET.record(T, MI);
  }

  /// \returns the tracker of \p MBB, replaced by the join of the trackers of
  /// its predecessors. Finalizes those that are not, and the previous tracker
  /// of \p MBB.
  EventTracker &joinBlock(const MachineBasicBlock &MBB) {
    EventTracker &ET = getTracker(MBB);
    if (!ET.isFinalized())
      ET.finalize();
    SmallVector<const EventTracker *, 4> Preds;
    for (const MachineBasicBlock *P : MBB.predecessors()) {
      EventTracker &PredET = getTracker(*P);
      if (!PredET.isFinalized())
        PredET.finalize();
      Preds.push_back(&PredET);
    }
    // Assigned in place, so that references to the tracker of MBB stay valid.
    ET = EventTracker::join(Ctx, MBB, Counters, Preds);
    return ET;
  }

  /// Records every event of the instructions of \p MBB, with the default spec
  /// of \ref TestEventTrackerContext.
  EventTracker &
  visitAll(MachineBasicBlock &MBB,
           function_ref<void(EventTracker &ET)> AfterVisit = nullptr) {
    const GCNSubtarget &ST = MBB.getParent()->getSubtarget<GCNSubtarget>();

    EventTracker &ET = joinBlock(MBB);
    for (MachineInstr &MI : MBB) {
      HWEvents Events =
          getEventsFor(MI, ST, /*IsExpertMode=*/false, /*TgSplit=*/false);
      for (const AMDGPUInstCounter &IC : Counters) {
        if (!(Events & IC.getEvents()).any())
          continue;
        ET.record(IC.getType(), MI);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
        ET.verify();
#endif
      }
    }
    if (AfterVisit)
      AfterVisit(ET);
    return ET;
  }

  /// Owns the records. Declared before the trackers so that it outlives them.
  TestEventTrackerContext Ctx;
  SmallVector<AMDGPUInstCounter, NUM_INST_CNTS> Counters;
  DenseMap<const MachineBasicBlock *, std::unique_ptr<EventTracker>> Trackers;
};

/// Copy of one timeline record. It stays valid when the tracker is modified.
struct RecordSnapshot {
  MachineInstr *MI;
  unsigned WaitValue;
};

/// Expected state of one timeline record, for
/// \ref TrackerRecordsChecker::hasRecords.
struct ExpectedRecord {
  unsigned Opcode;
  unsigned WaitValue;
  /// If set, the parent block of the record's MachineInstr.
  const MachineBasicBlock *Parent = nullptr;
};

/// Snapshot of the state of one counter of an \ref EventTracker, taken at
/// construction. Allows declaratively checking the counter state and the
/// timeline, from the oldest to the youngest record.
///
/// The snapshot does not reference the tracker, so it stays valid when the
/// tracker is modified afterwards.
class TrackerRecordsChecker {
public:
  TrackerRecordsChecker(const EventTracker &ET, InstCounterType T)
      : Count(ET.count(T)) {
    ET.findPersistentRecord(
        T, [&](const EventTracker::EventInfo &R, uint32_t WaitValue) {
          Records.push_back({R.MI, WaitValue});
          return false;
        });
    // Records are visited youngest first, but are checked oldest first.
    std::reverse(Records.begin(), Records.end());
  }

  unsigned getCount() const { return Count; }

  size_t size() const { return Records.size(); }
  bool empty() const { return Records.empty(); }

  /// Has no records and count is zero.
  bool unused() const { return empty() && !getCount(); }

  /// \returns the oldest record.
  const RecordSnapshot &front() const { return Records.front(); }
  /// \returns the youngest record.
  const RecordSnapshot &back() const { return Records.back(); }

  /// Checks that the timeline matches \p Expected exactly, in order (oldest
  /// first). Use with EXPECT_TRUE/ASSERT_TRUE to get a readable diagnostic.
  testing::AssertionResult hasRecords(ArrayRef<ExpectedRecord> Expected) const {
    if (Records.size() != Expected.size()) {
      testing::AssertionResult Res = testing::AssertionFailure();
      Res << "expected " << Expected.size() << " records, got "
          << Records.size() << ':';
      for (const RecordSnapshot &R : Records)
        Res << ' '
            << describe(R.MI, R.MI->getOpcode(), R.WaitValue,
                        R.MI->getParent());
      return Res;
    }

    for (auto [Idx, R, E] : enumerate(Records, Expected)) {
      if (R.MI->getOpcode() == E.Opcode && R.WaitValue == E.WaitValue &&
          (!E.Parent || R.MI->getParent() == E.Parent))
        continue;
      return testing::AssertionFailure()
             << "record #" << Idx << ": expected "
             << describe(R.MI, E.Opcode, E.WaitValue, E.Parent) << ", got "
             << describe(R.MI, R.MI->getOpcode(), R.WaitValue,
                         R.MI->getParent());
    }
    return testing::AssertionSuccess();
  }

private:
  /// \returns "{OPCODE, wait N[, bb.M]}". \p MI is only used to fetch the
  /// opcode names.
  static std::string describe(const MachineInstr *MI, unsigned Opcode,
                              unsigned WaitValue,
                              const MachineBasicBlock *Parent) {
    const TargetInstrInfo *TII = MI->getMF()->getSubtarget().getInstrInfo();
    std::string Str;
    raw_string_ostream OS(Str);
    OS << '{' << TII->getName(Opcode) << ", wait " << WaitValue;
    if (Parent)
      OS << ", bb." << Parent->getNumber();
    OS << '}';
    return Str;
  }

  unsigned Count;
  SmallVector<RecordSnapshot> Records;
};

/// Check trivial straight line counting.
TEST_F(AMDGPUGFX12EventTrackingTest, BasicTimeline) {
  StringRef MIR = R"(
name:            BasicTimeline
body:             |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr1_vgpr2, $vgpr3_vgpr4, $vgpr4_vgpr5

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("BasicTimeline");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);

  auto &ET = visitAll(BB0);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 1u);
  EXPECT_TRUE(DsCnt.hasRecords({{AMDGPU::DS_READ_B32_gfx9, 0}}));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  EXPECT_EQ(StoreCnt.getCount(), 2u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 1},
      {AMDGPU::GLOBAL_STORE_DWORDX2, 0},
  }));
}

/// Check partial and full drains of a counter.
TEST_F(AMDGPUGFX12EventTrackingTest, Drain) {
  StringRef MIR = R"(
name:            Drain
body:             |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr1_vgpr2, $vgpr3_vgpr4, $vgpr4_vgpr5

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("Drain");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);

  auto &ET = visitAll(BB0);

  EXPECT_EQ(ET.getPendingEvents(AMDGPU::STORE_CNT),
            HWEvents(HWEvents::VMEM_WRITE_ACCESS));
  EXPECT_EQ(ET.getPendingEvents(AMDGPU::LOAD_CNT),
            HWEvents(HWEvents::VMEM_READ_ACCESS));
  EXPECT_FALSE(ET.getPendingEvents(AMDGPU::DS_CNT));

  // Partial drain: only the two youngest stores remain.
  ET.drain(AMDGPU::STORE_CNT, 2);
  {
    auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
    EXPECT_EQ(StoreCnt.getCount(), 2u);
    // Drain doesn't change record wait values.
    EXPECT_TRUE(StoreCnt.hasRecords({
        {AMDGPU::GLOBAL_STORE_DWORDX2, 1},
        {AMDGPU::GLOBAL_STORE_DWORD, 0},
    }));
  }

  // Draining a counter does not affect other counters.
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), 1u);
    EXPECT_EQ(LoadCnt.size(), 1u);
  }

  // Draining above the current count is a no-op.
  ET.drain(AMDGPU::STORE_CNT, 5);
  {
    auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
    EXPECT_EQ(StoreCnt.getCount(), 2u);
    EXPECT_EQ(StoreCnt.size(), 2u);
  }

  // Full drain.
  ET.drain(AMDGPU::STORE_CNT);
  EXPECT_TRUE(TrackerRecordsChecker(ET, AMDGPU::STORE_CNT).unused());
  EXPECT_FALSE(ET.getPendingEvents(AMDGPU::STORE_CNT));
}

/// Check cases where a block loops back on itself.
TEST_F(AMDGPUGFX12EventTrackingTest, SelfPredecessor) {
  StringRef MIR = R"(
name:            SelfPredecessor
body:             |
  bb.0:
    liveins: $vgpr1_vgpr2, $vgpr3_vgpr4, $vgpr4_vgpr5, $scc

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.0, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("SelfPredecessor");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);

  // Iterate twice
  visitAll(BB0);
  auto &ET = visitAll(BB0);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 2u);
  EXPECT_TRUE(LoadCnt.hasRecords({
      {AMDGPU::GLOBAL_LOAD_DWORD, 1},
      {AMDGPU::GLOBAL_LOAD_DWORD, 0},
  }));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 2u);
  EXPECT_TRUE(DsCnt.hasRecords({
      {AMDGPU::DS_READ_B32_gfx9, 1},
      {AMDGPU::DS_READ_B32_gfx9, 0},
  }));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  EXPECT_EQ(StoreCnt.getCount(), 2u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORDX2, 1},
      {AMDGPU::GLOBAL_STORE_DWORDX2, 0},
  }));
}

/// Check all events carry into the next incoming block.
TEST_F(AMDGPUGFX12EventTrackingTest, SingleIncomingBlock) {
  StringRef MIR = R"(
name:            SingleIncomingBlock
body:             |
  bb.0:
    successors: %bb.1
    liveins: $vgpr0_vgpr1, $vgpr1_vgpr2, $vgpr3_vgpr4, $vgpr4_vgpr5

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec

  bb.1:

    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("SingleIncomingBlock");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);

  visitAll(BB0);
  auto &ET = visitAll(BB1);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 1u);
  EXPECT_TRUE(DsCnt.hasRecords({{AMDGPU::DS_READ_B32_gfx9, 0}}));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  EXPECT_EQ(StoreCnt.getCount(), 2u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 1},
      {AMDGPU::GLOBAL_STORE_DWORDX2, 0},
  }));
}

/// Check a simple merge where all events differ in each incoming block.
TEST_F(AMDGPUGFX12EventTrackingTest, SimpleDisjointMerge) {
  StringRef MIR = R"(
name:            SimpleDisjointMerge
body:             |
  bb.0:
    successors: %bb.2
    liveins: $vgpr1, $vgpr4_vgpr5

    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_BRANCH %bb.2

  bb.1:
    successors: %bb.2
    liveins: $vgpr0_vgpr1, $vgpr1_vgpr2, $vgpr3_vgpr4
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    S_BRANCH %bb.2

  bb.2:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("SimpleDisjointMerge");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);

  visitAll(BB0);
  visitAll(BB1);
  auto &ET = visitAll(BB2);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 1u);
  EXPECT_TRUE(DsCnt.hasRecords({{AMDGPU::DS_READ_B32_gfx9, 0}}));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  EXPECT_EQ(StoreCnt.getCount(), 2u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 1},
      {AMDGPU::GLOBAL_STORE_DWORDX2, 0},
  }));
}

/// Merge with divergent events in a counter.
TEST_F(AMDGPUGFX12EventTrackingTest, DivergenceMerge) {
  StringRef MIR = R"(
name:            DivergenceMerge
body:             |
  bb.0:
    successors: %bb.2
    liveins: $vgpr1, $vgpr2

    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_BRANCH %bb.2

  bb.1:
    successors: %bb.2
    liveins: $vgpr1_vgpr2, $vgpr3_vgpr4, $vgpr4_vgpr5
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    S_BRANCH %bb.2

  bb.2:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("DivergenceMerge");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);

  visitAll(BB0);
  visitAll(BB1);
  auto &ET = visitAll(BB2);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 1u);
  EXPECT_TRUE(DsCnt.hasRecords({{AMDGPU::DS_READ_B32_gfx9, 0}}));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  // Count is 1 because we have 1 event max across all predecessors.
  EXPECT_EQ(StoreCnt.getCount(), 1u);
  // Each predecessor contributes its store with a wait value of 0.
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 0},   // From bb.0.
      {AMDGPU::GLOBAL_STORE_DWORDX2, 0}, // From bb.1.
  }));
}

/// Basic diamond CFG, the store is carried all the way into bb3 and uniqued
/// again so only 1 instance of the record is present in bb3.
TEST_F(AMDGPUGFX12EventTrackingTest, BasicDiamond) {
  StringRef MIR = R"(
name:            BasicDiamond
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr0_vgpr1, $vgpr2, $vgpr4_vgpr5, $scc

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.1, implicit $scc
    S_BRANCH %bb.2

  bb.1:
    successors: %bb.3
    liveins: $vgpr1
    $vgpr0 = DS_READ_B32_gfx9 $vgpr1, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr4_vgpr5
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("BasicDiamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);

  visitAll(BB0);
  visitAll(BB1);
  visitAll(BB2);
  auto &ET = visitAll(BB3);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_EQ(DsCnt.getCount(), 1u);
  EXPECT_TRUE(DsCnt.hasRecords({{AMDGPU::DS_READ_B32_gfx9, 0}}));

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);
  EXPECT_EQ(StoreCnt.getCount(), 1u);
  EXPECT_TRUE(StoreCnt.hasRecords({{AMDGPU::GLOBAL_STORE_DWORD, 0}}));
}

/// Asymetrical diamond
///   - bb0 has two stores
///   - bb1 adds another store without any waits.
///   - bb2 adds a store and waits on the two stores from bb0 afterwards
///
/// The timeline will be:
///   - Stores from bb0 exist with wait values of 1/2
///   - The added store from bb1 exists with a wait value of 0
///   - The added store from bb2 exists with a wait value of 0
TEST_F(AMDGPUGFX12EventTrackingTest, AsymetricalDiamond) {
  StringRef MIR = R"(
name:            AsymetricalDiamond
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr0_vgpr1, $vgpr1_vgpr2, $vgpr3_vgpr4, $scc

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    GLOBAL_STORE_DWORDX2 $vgpr1_vgpr2, $vgpr3_vgpr4, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.1, implicit $scc
    S_BRANCH %bb.2

  bb.1:
    successors: %bb.3
    liveins: $vgpr1_vgpr2, $vgpr3
    GLOBAL_STORE_DWORD $vgpr1_vgpr2, $vgpr3, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr0_vgpr1, $vgpr2
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("AsymetricalDiamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);

  visitAll(BB0);
  visitAll(BB1);
  visitAll(
      BB2,
      /*AfterVisit=*/[&](EventTracker &ET) { ET.drain(AMDGPU::STORE_CNT, 1); });
  auto &ET = visitAll(BB3);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_TRUE(LoadCnt.unused());

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_TRUE(DsCnt.unused());

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);

  EXPECT_EQ(StoreCnt.getCount(), 3u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 2, &BB0},
      {AMDGPU::GLOBAL_STORE_DWORDX2, 1},
      {AMDGPU::GLOBAL_STORE_DWORD, 0, &BB1},
      {AMDGPU::GLOBAL_STORE_DWORD, 0, &BB2},
  }));
}

/// Asymetrical diamond
///   - bb0 has one store
///   - bb1 just falls through
///   - bb2 adds 1 more store.
///
/// The timeline will showcase how the value of a counter can be different from
/// the content of the timeline.
///   - The timeline will have all records with a wait value of 0.
///   - The counter will still be at 2.
TEST_F(AMDGPUGFX12EventTrackingTest, AsymetricalDiamond2) {
  StringRef MIR = R"(
name:            AsymetricalDiamond2
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr0_vgpr1, $vgpr2, $scc

    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.1, implicit $scc
    S_BRANCH %bb.2

  bb.1:
    successors: %bb.3
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr0_vgpr1, $vgpr2
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("AsymetricalDiamond2");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);

  visitAll(BB0);
  visitAll(BB1);
  visitAll(BB2);

  auto &ET = visitAll(BB3);

  auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
  EXPECT_TRUE(LoadCnt.unused());

  auto DsCnt = TrackerRecordsChecker(ET, AMDGPU::DS_CNT);
  EXPECT_TRUE(DsCnt.unused());

  auto ExpCnt = TrackerRecordsChecker(ET, AMDGPU::EXP_CNT);
  EXPECT_TRUE(ExpCnt.unused());

  auto StoreCnt = TrackerRecordsChecker(ET, AMDGPU::STORE_CNT);

  EXPECT_EQ(StoreCnt.getCount(), 2u);
  EXPECT_TRUE(StoreCnt.hasRecords({
      {AMDGPU::GLOBAL_STORE_DWORD, 0, &BB0},
      {AMDGPU::GLOBAL_STORE_DWORD, 0, &BB2},
  }));
}

/// Check that the count of a counter stops at its limit, while the
/// timeline keeps growing and record wait values keep increasing.
TEST_F(AMDGPUGFX12EventTrackingTest, CountCappedAtLimit) {
  StringRef MIR = R"(
name:            CountCappedAtLimit
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("CountCappedAtLimit");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &Load = BB0.front();
  ASSERT_EQ(Load.getOpcode(), AMDGPU::GLOBAL_LOAD_DWORD);

  EventTracker &ET = joinBlock(BB0);
  const AMDGPUInstCounter &LoadIC = getCounter(AMDGPU::LOAD_CNT, Counters);
  const unsigned Limit = LoadIC.getLimit();
  ASSERT_GT(Limit, 1u);
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // Fill the counter up to just before the cap.
  for (unsigned I = 0; I < Limit - 1; ++I)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(ET.count(AMDGPU::LOAD_CNT), Limit - 1);
  EXPECT_FALSE(ET.isCapped(AMDGPU::LOAD_CNT));

  // One more event reaches the cap.
  record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(ET.count(AMDGPU::LOAD_CNT), Limit);
  EXPECT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));

  // Further events no longer increment the count, but are still recorded and
  // still increment the wait value of existing records.
  constexpr unsigned Extra = 5;
  for (unsigned I = 0; I < Extra; ++I)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(ET.count(AMDGPU::LOAD_CNT), Limit);
  EXPECT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));

  const unsigned NumRecords = Limit + Extra;
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    ASSERT_EQ(LoadCnt.size(), NumRecords);
    EXPECT_EQ(LoadCnt.front().WaitValue, NumRecords - 1);
    EXPECT_EQ(LoadCnt.back().WaitValue, 0u);
    EXPECT_GT(LoadCnt.front().WaitValue, LoadCnt.getCount());
  }

  // Other counters are unaffected.
  EXPECT_TRUE(TrackerRecordsChecker(ET, AMDGPU::STORE_CNT).unused());
  EXPECT_FALSE(ET.isCapped(AMDGPU::STORE_CNT));

  // A partial drain uncaps the counter and removes all records at or above the
  // drained wait value.
  ET.drain(AMDGPU::LOAD_CNT, 3);
  EXPECT_FALSE(ET.isCapped(AMDGPU::LOAD_CNT));
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), 3u);
    EXPECT_EQ(LoadCnt.size(), 3u);
  }

  // The counter can be capped again afterwards.
  for (unsigned I = 0; I < Limit; ++I)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(ET.count(AMDGPU::LOAD_CNT), Limit);
  EXPECT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));
}

/// Check that an event with an increment of 2 (V_WMMA_SCALE on VA_VDST) ages
/// the older records by 2 and raises the count by 2, while the new record's
/// wait value is 0. The count still stops at its limit.
TEST_F(AMDGPUGFX12EventTrackingTest, RecordIncrement) {
  StringRef MIR = R"(
name:            RecordIncrement
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("RecordIncrement");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  // The increment is a property of the (MI, counter): Load increments by 1,
  // Load2 by 2.
  MachineInstr &Load = BB0.front();
  MachineInstr &Load2 = *std::next(BB0.begin());
  ASSERT_EQ(Load.getOpcode(), AMDGPU::GLOBAL_LOAD_DWORD);
  ASSERT_EQ(Load2.getOpcode(), AMDGPU::GLOBAL_LOAD_DWORD);

  EventTracker &ET = joinBlock(BB0);
  const AMDGPUInstCounter &LoadIC = getCounter(AMDGPU::LOAD_CNT, Counters);
  const unsigned Limit = LoadIC.getLimit();
  ASSERT_GT(Limit, 4u);
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  record(ET, LOAD_CNT, Load2, /*IsPersistent=*/true, Ev, /*RegUnits=*/{},
         /*Increment=*/2);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), 3u);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 2},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }

  // A regular event after it ages every record by 1.
  record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), 4u);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 3},
        {AMDGPU::GLOBAL_LOAD_DWORD, 1},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }

  // Fill the counter up to 1 below the cap, then go over it with an increment
  // of 2: the count is clamped to the cap.
  while (ET.count(AMDGPU::LOAD_CNT) < Limit - 1)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_FALSE(ET.isCapped(AMDGPU::LOAD_CNT));
  record(ET, LOAD_CNT, Load2, /*IsPersistent=*/true, Ev, /*RegUnits=*/{},
         /*Increment=*/2);
  EXPECT_EQ(ET.count(AMDGPU::LOAD_CNT), Limit);
  EXPECT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));

  // Once capped, the count no longer moves, but older records still age by 2.
  const unsigned OldestWait =
      TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT).front().WaitValue;
  record(ET, LOAD_CNT, Load2, /*IsPersistent=*/true, Ev, /*RegUnits=*/{},
         /*Increment=*/2);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), Limit);
    EXPECT_EQ(LoadCnt.front().WaitValue, OldestWait + 2);
    EXPECT_EQ(LoadCnt.back().WaitValue, 0u);
  }
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
}

/// Check that drainCappedRecords only acts on capped counters, removes exactly
/// the records whose wait value is at or above the cap (the limit), and leaves
/// the count and the younger records untouched.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainCappedRecords) {
  StringRef MIR = R"(
name:            DrainCappedRecords
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("DrainCappedRecords");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &Load = BB0.front();

  EventTracker &ET = joinBlock(BB0);
  const unsigned Limit = getCounter(AMDGPU::LOAD_CNT, Counters).getLimit();
  const unsigned Cap = Limit;
  ASSERT_GT(Limit, 3u);
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // Not capped: nothing is removed.
  for (unsigned I = 0; I < 3; ++I)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  ASSERT_FALSE(ET.isCapped(AMDGPU::LOAD_CNT));
  ET.drainCappedRecords(AMDGPU::LOAD_CNT);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), 3u);
    EXPECT_EQ(LoadCnt.size(), 3u);
  }

  // Capped, with Extra records at or above the cap.
  constexpr unsigned Extra = 4;
  for (unsigned I = 3; I < Cap + Extra; ++I)
    record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  ASSERT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));
  ASSERT_EQ(TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT).size(), Cap + Extra);

  ET.drainCappedRecords(AMDGPU::LOAD_CNT);
  EXPECT_TRUE(ET.isCapped(AMDGPU::LOAD_CNT));
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    // The hardware counter stays saturated: the count is not lowered.
    EXPECT_EQ(LoadCnt.getCount(), Cap);
    ASSERT_EQ(LoadCnt.size(), Cap);
    EXPECT_EQ(LoadCnt.front().WaitValue, Cap - 1);
    EXPECT_EQ(LoadCnt.back().WaitValue, 0u);
  }

  // Idempotent.
  ET.drainCappedRecords(AMDGPU::LOAD_CNT);
  EXPECT_EQ(TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT).size(), Cap);

  // One more event brings the oldest record's wait value to the cap; it is
  // removed again.
  record(ET, LOAD_CNT, Load, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT).front().WaitValue, Cap);
  ET.drainCappedRecords(AMDGPU::LOAD_CNT);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT);
    ASSERT_EQ(LoadCnt.size(), Cap);
    EXPECT_EQ(LoadCnt.front().WaitValue, Cap - 1);
  }

  // Other counters are unaffected.
  ET.drainCappedRecords(AMDGPU::STORE_CNT);
  EXPECT_TRUE(TrackerRecordsChecker(ET, AMDGPU::STORE_CNT).unused());
}

constexpr const char *TwoLoadsMIR = R"(
name:            TwoLoads
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";

/// finalize caps a counter whose timeline is unchanged since the previous state
/// but whose count grew. Records are untouched, so checkpoints stay valid.
TEST_F(AMDGPUGFX12EventTrackingTest, FinalizeWidensGrownCount) {
  ASSERT_TRUE(parseMIR(TwoLoadsMIR));
  MachineFunction &MF = getMF("TwoLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &L1 = BB0.front();
  MachineInstr &L2 = *std::next(BB0.begin());
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  // Fixture-owned, which also initializes Counters.
  EventTracker &New = joinBlock(BB0);
  const unsigned Cap = getCounter(AMDGPU::LOAD_CNT, Counters).getLimit();

  // Old: L1, L2, then wait until only L2 may be in flight. Count is 1.
  EventTracker Old = EventTracker::join(Ctx, BB0, Counters, {});
  record(Old, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  record(Old, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  Old.drain(AMDGPU::LOAD_CNT, 1);
  ASSERT_EQ(Old.count(AMDGPU::LOAD_CNT), 1u);
  EXPECT_EQ(Old.finalize(), 0u);

  // New: same timeline, but L1 is removed without lowering the count. Count is
  // 2.
  record(New, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  EventTrackerCheckpoint CP =
      record(New, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  New.drainIf(AMDGPU::LOAD_CNT,
              [&](const EventTracker::EventInfo &R) { return R.MI == &L1; });
  ASSERT_EQ(New.count(AMDGPU::LOAD_CNT), 2u);
  const std::optional<unsigned> WaitBefore = New.getWaitValue(CP);
  ASSERT_EQ(WaitBefore, 0u);

  EXPECT_EQ(New.finalize(&Old), 1u);
  EXPECT_TRUE(New.isFinalized());
  EXPECT_TRUE(New.isCapped(AMDGPU::LOAD_CNT));
  EXPECT_FALSE(Old.isCapped(AMDGPU::LOAD_CNT));
  {
    auto LoadCnt = TrackerRecordsChecker(New, AMDGPU::LOAD_CNT);
    EXPECT_EQ(LoadCnt.getCount(), Cap);
    EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));
  }
  EXPECT_EQ(New.getWaitValue(CP), WaitBefore);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  Old.verify();
  New.verify();
#endif
}

/// finalize leaves a counter alone if its timeline changed, or if its count
/// did not grow.
TEST_F(AMDGPUGFX12EventTrackingTest, FinalizeWidensNothing) {
  ASSERT_TRUE(parseMIR(TwoLoadsMIR));
  MachineFunction &MF = getMF("TwoLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &L1 = BB0.front();
  MachineInstr &L2 = *std::next(BB0.begin());
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // Fixture-owned, which also initializes Counters.
  EventTracker &Old = joinBlock(BB0);
  record(Old, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  // Copies of a tracker that is not finalized are not finalized either.
  EventTracker Same = Old;
  EventTracker Grown = Old;
  EXPECT_EQ(Old.finalize(), 0u);

  // Same state: nothing grew.
  EXPECT_EQ(Same.finalize(&Old), 0u);
  EXPECT_TRUE(Same.isEquivalentTo(Old));

  // Count grew, but the timeline changed too.
  record(Grown, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  ASSERT_GT(Grown.count(AMDGPU::LOAD_CNT), Old.count(AMDGPU::LOAD_CNT));
  EXPECT_EQ(Grown.finalize(&Old), 0u);
  EXPECT_EQ(Grown.count(AMDGPU::LOAD_CNT), 2u);
  EXPECT_FALSE(Grown.isCapped(AMDGPU::LOAD_CNT));

  // Count shrank with the timeline unchanged.
  {
    EventTracker Old2 = EventTracker::join(Ctx, BB0, Counters, {});
    record(Old2, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
    record(Old2, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
    Old2.drainIf(AMDGPU::LOAD_CNT,
                 [&](const EventTracker::EventInfo &R) { return R.MI == &L1; });
    EventTracker New = Old2;
    New.drain(AMDGPU::LOAD_CNT, 1);
    Old2.finalize();
    ASSERT_LT(New.count(AMDGPU::LOAD_CNT), Old2.count(AMDGPU::LOAD_CNT));
    EXPECT_EQ(New.finalize(&Old2), 0u);
    EXPECT_EQ(New.count(AMDGPU::LOAD_CNT), 1u);
  }
}

constexpr const char *TwoLoadsThenOneMIR = R"(
name:            TwoLoadsThenOne
body:             |
  bb.0:
    successors: %bb.1
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $vgpr8_vgpr9

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec

  bb.1:
    liveins: $vgpr8_vgpr9

    $vgpr8 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";

/// A count widened by finalize stays at the cap in the successor, through new
/// records, until a drain bounds it again.
TEST_F(AMDGPUGFX12EventTrackingTest, WidenedCountInSuccessor) {
  ASSERT_TRUE(parseMIR(TwoLoadsThenOneMIR));
  MachineFunction &MF = getMF("TwoLoadsThenOne");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineInstr &L1 = BB0.front();
  MachineInstr &L2 = *std::next(BB0.begin());
  MachineInstr &L3 = BB1.front();
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  EventTracker &ET0 = joinBlock(BB0);
  const unsigned Cap = getCounter(AMDGPU::LOAD_CNT, Counters).getLimit();

  // Same setup as FinalizeWidensGrownCount: the count of bb.0 grew from 1 to
  // 2 on an unchanged timeline.
  EventTracker Old = EventTracker::join(Ctx, BB0, Counters, {});
  record(Old, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  record(Old, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  Old.drain(AMDGPU::LOAD_CNT, 1);
  Old.finalize();

  record(ET0, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  record(ET0, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  ET0.drainIf(AMDGPU::LOAD_CNT,
              [&](const EventTracker::EventInfo &R) { return R.MI == &L1; });
  ASSERT_EQ(ET0.finalize(&Old), 1u);

  EventTracker &ET1 = joinBlock(BB1);
  EXPECT_TRUE(ET1.isCapped(AMDGPU::LOAD_CNT));
  EXPECT_EQ(ET1.count(AMDGPU::LOAD_CNT), Cap);

  record(ET1, LOAD_CNT, L3, /*IsPersistent=*/true, Ev);
  EXPECT_TRUE(ET1.isCapped(AMDGPU::LOAD_CNT));
  EXPECT_EQ(ET1.count(AMDGPU::LOAD_CNT), Cap);

  // Only L3 may still be pending.
  ET1.drain(AMDGPU::LOAD_CNT, 1);
  EXPECT_FALSE(ET1.isCapped(AMDGPU::LOAD_CNT));
  auto LoadCnt = TrackerRecordsChecker(ET1, AMDGPU::LOAD_CNT);
  EXPECT_EQ(LoadCnt.getCount(), 1u);
  EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));
}

/// Checkpoints rebased through a single-predecessor join (copy): one that is
/// dead in the predecessor stays dead, a live one keeps its wait value.
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointSinglePredecessor) {
  ASSERT_TRUE(parseMIR(TwoLoadsThenOneMIR));
  MachineFunction &MF = getMF("TwoLoadsThenOne");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineInstr &L1 = BB0.front();
  MachineInstr &L2 = *std::next(BB0.begin());
  MachineInstr &L3 = BB1.front();
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET0 = joinBlock(BB0);
  const EventTrackerCheckpoint CP1 =
      record(ET0, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  const EventTrackerCheckpoint CP2 =
      record(ET0, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  ET0.drain(AMDGPU::LOAD_CNT, 1);
  ASSERT_EQ(ET0.getWaitValue(CP1), std::nullopt);
  ASSERT_EQ(ET0.getWaitValue(CP2), 0u);

  EventTracker &ET1 = joinBlock(BB1);
  EXPECT_FALSE(ET1.rebase(ET0, CP1));
  const std::optional<EventTrackerCheckpoint> CP2In1 = ET1.rebase(ET0, CP2);
  ASSERT_TRUE(CP2In1);
  EXPECT_EQ(ET1.getWaitValue(*CP2In1), 0u);
  record(ET1, LOAD_CNT, L3, /*IsPersistent=*/true, Ev);
  EXPECT_EQ(ET1.getWaitValue(*CP2In1), 1u);
}

/// Equality compares derived wait values, not the internal clock/stamps: two
/// trackers that reach the same timeline through different histories are
/// equal.
TEST_F(AMDGPUGFX12EventTrackingTest, EqualityIgnoresClock) {
  StringRef MIR = R"(
name:            EqualityIgnoresClock
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7

    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("EqualityIgnoresClock");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &L1 = BB0.front();
  MachineInstr &L2 = *std::next(BB0.begin());
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // A: L1, L2, then drain L1 away.
  EventTracker &A = joinBlock(BB0);
  record(A, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  record(A, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);
  A.drain(AMDGPU::LOAD_CNT, 1);

  // B: only L2.
  EventTracker B = EventTracker::join(Ctx, BB0, Counters, {});
  record(B, LOAD_CNT, L2, /*IsPersistent=*/true, Ev);

  EXPECT_TRUE(TrackerRecordsChecker(A, AMDGPU::LOAD_CNT)
                  .hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));
  EXPECT_TRUE(A.isEquivalentTo(B));

  // Aging A's L2 record makes the trackers differ again.
  record(A, LOAD_CNT, L1, /*IsPersistent=*/true, Ev);
  EXPECT_FALSE(A.isEquivalentTo(B));
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  A.verify();
  B.verify();
#endif
}

/// Two loads in bb.0, then a diamond: bb.0 -> {bb.1, bb.2} -> bb.3.
constexpr const char *DiamondMIR = R"(
name:            Diamond
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.2, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    S_BRANCH %bb.3

  bb.2:
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";

/// markIndeterminate widens the count. A partial drain keeps the flag; only a
/// drain to 0 clears it.
TEST_F(AMDGPUGFX12EventTrackingTest, IndeterminateAndDrain) {
  ASSERT_TRUE(parseMIR(DiamondMIR));
  MachineFunction &MF = getMF("Diamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &Load = BB0.front();

  EventTracker &ET = joinBlock(BB0);
  const unsigned Cap = getCounter(AMDGPU::STORE_CNT, Counters).getLimit();

  // Indeterminate with an empty timeline (e.g. unknown stores at entry).
  ET.markIndeterminate(AMDGPU::STORE_CNT);
  EXPECT_TRUE(ET.isIndeterminate(AMDGPU::STORE_CNT));
  EXPECT_EQ(ET.count(AMDGPU::STORE_CNT), Cap);
  EXPECT_TRUE(TrackerRecordsChecker(ET, AMDGPU::STORE_CNT).empty());

  record(ET, STORE_CNT, Load, /*IsPersistent=*/true,
         SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS));
  EXPECT_EQ(ET.count(AMDGPU::STORE_CNT), Cap);

  ET.drain(AMDGPU::STORE_CNT, 1);
  EXPECT_TRUE(ET.isIndeterminate(AMDGPU::STORE_CNT));

  ET.drain(AMDGPU::STORE_CNT, 0);
  EXPECT_FALSE(ET.isIndeterminate(AMDGPU::STORE_CNT));
  EXPECT_TRUE(TrackerRecordsChecker(ET, AMDGPU::STORE_CNT).unused());
  EXPECT_EQ(ET.getPendingEvents(AMDGPU::STORE_CNT), HWEvents());
}

/// The cached pending events follow record, partial drain and joins.
TEST_F(AMDGPUGFX12EventTrackingTest, PendingEventsCache) {
  ASSERT_TRUE(parseMIR(DiamondMIR));
  MachineFunction &MF = getMF("Diamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &L0 = BB0.front();
  MachineInstr &L1 = *std::next(BB0.begin());

  EventTracker &ET = joinBlock(BB0);
  // STORE_CNT tracks two kinds; the MIs do not matter to the tracker.
  record(ET, STORE_CNT, L0, /*IsPersistent=*/true,
         SingleHWEvent::encode(HWEvents::SCRATCH_WRITE_ACCESS));
  record(ET, STORE_CNT, L1, /*IsPersistent=*/true,
         SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS));
  EXPECT_EQ(ET.getPendingEvents(AMDGPU::STORE_CNT),
            HWEvents::SCRATCH_WRITE_ACCESS | HWEvents::VMEM_WRITE_ACCESS);

  // Partial drain removes the older (scratch) record.
  ET.drain(AMDGPU::STORE_CNT, 1);
  EXPECT_EQ(ET.getPendingEvents(AMDGPU::STORE_CNT),
            HWEvents::VMEM_WRITE_ACCESS);

  // Join into bb.1.
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  EventTracker &ET1 = joinBlock(BB1);
  EXPECT_EQ(ET1.getPendingEvents(AMDGPU::STORE_CNT),
            HWEvents::VMEM_WRITE_ACCESS);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
  ET1.verify();
#endif
}

/// The indeterminate flag is sticky across joins: one predecessor in the
/// state is enough. It takes part in isEquivalentTo.
TEST_F(AMDGPUGFX12EventTrackingTest, IndeterminatePropagatesThroughJoin) {
  ASSERT_TRUE(parseMIR(DiamondMIR));
  MachineFunction &MF = getMF("Diamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);

  visitAll(BB0);
  visitAll(BB1,
           [](EventTracker &ET) { ET.markIndeterminate(AMDGPU::STORE_CNT); });
  visitAll(BB2);
  EventTracker &ET3 = visitAll(BB3);

  EXPECT_FALSE(getTracker(BB2).isIndeterminate(AMDGPU::STORE_CNT));
  EXPECT_TRUE(ET3.isIndeterminate(AMDGPU::STORE_CNT));
  EXPECT_FALSE(ET3.isIndeterminate(AMDGPU::LOAD_CNT));
  // Count is the max over predecessors: the widened one.
  EXPECT_EQ(ET3.count(AMDGPU::STORE_CNT),
            getTracker(BB1).count(AMDGPU::STORE_CNT));

  // Two states that differ only by the flag are not equal.
  EventTracker A = EventTracker::join(Ctx, BB0, Counters, {});
  EventTracker B = EventTracker::join(Ctx, BB0, Counters, {});
  A.markIndeterminate(AMDGPU::STORE_CNT);
  // Cap B through widening: grow its count while keeping its (empty) timeline
  // identical to the fresh state.
  {
    EventTracker BOld = B;
    BOld.finalize();
    record(B, STORE_CNT, BB0.front(), /*IsPersistent=*/true,
           SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS));
    B.drainIf(AMDGPU::STORE_CNT,
              [](const EventTracker::EventInfo &) { return true; });
    ASSERT_EQ(B.finalize(&BOld), 1u);
  }
  ASSERT_EQ(A.count(AMDGPU::STORE_CNT), B.count(AMDGPU::STORE_CNT));
  EXPECT_FALSE(A.isEquivalentTo(B));
}

/// \returns register unit \p N. The tracker doesn't care about the actual
/// registers, so tests use small arbitrary units.
static MCRegUnit RU(unsigned N) { return static_cast<MCRegUnit>(N); }

/// \returns the number of persistent records of \p T in \p ET.
static size_t numPersistentRecords(const EventTracker &ET, InstCounterType T) {
  size_t N = 0;
  ET.findPersistentRecord(T, [&](const EventTracker::EventInfo &, uint32_t) {
    ++N;
    return false;
  });
  return N;
}

/// \returns the oldest persistent record of \p T in \p ET, or nullptr.
static const EventTracker::EventInfo *
oldestPersistentRecord(const EventTracker &ET, InstCounterType T) {
  const EventTracker::EventInfo *Oldest = nullptr;
  ET.findPersistentRecord(T, [&](const EventTracker::EventInfo &R, uint32_t) {
    Oldest = &R;
    return false;
  });
  return Oldest;
}

constexpr const char *ThreeLoadsMIR = R"(
name:            ThreeLoads
body:             |
  bb.0:
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $vgpr8_vgpr9
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    $vgpr8 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec
    S_ENDPGM 0
...
)";

/// Check that the youngest record of each register unit is found through the
/// cache, before and after drains.
TEST_F(AMDGPUGFX12EventTrackingTest, RegUnitsYoungest) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  auto It = BB0.begin();
  MachineInstr &L0 = *It++;
  MachineInstr &L1 = *It++;
  MachineInstr &L2 = *It++;

  EventTracker &ET = joinBlock(BB0);
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const MCRegUnit L0Units[] = {RU(1), RU(2)};
  const MCRegUnit L1Units[] = {RU(2), RU(3)};
  const MCRegUnit L2Units[] = {RU(4)};
  record(ET, LOAD_CNT, L0, /*IsPersistent=*/true, Ev, L0Units);
  record(ET, LOAD_CNT, L1, /*IsPersistent=*/true, Ev, L1Units);
  record(ET, LOAD_CNT, L2, /*IsPersistent=*/true, Ev, L2Units);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif

  // Wait values: L0 = 2, L1 = 1, L2 = 0.
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 2u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(5)), std::nullopt);
  // Multiple register units: the minimum wait value among the ones that are
  // present.
  EXPECT_EQ(ET.getWaitValueForYoungest(T, {RU(1), RU(4)}), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, {RU(1), RU(5)}), 2u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, ArrayRef<MCRegUnit>()), std::nullopt);
  // Register units are per counter.
  EXPECT_EQ(ET.getWaitValueForYoungest(AMDGPU::STORE_CNT, RU(1)), std::nullopt);

  // Records expose their register units.
  EXPECT_EQ(oldestPersistentRecord(ET, T)->RUs, ArrayRef(L0Units));
  EXPECT_EQ(numPersistentRecords(ET, T), 3u);

  // Partial drain: L0 completes. Unit 1 is gone, unit 2 now points to L1.
  ET.drain(T, 2);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), 0u);

  // A new record of an existing register unit becomes its youngest.
  record(ET, LOAD_CNT, L0, /*IsPersistent=*/true, Ev, L0Units);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 2u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), 1u);

  // Full drain.
  ET.drain(T);
  for (unsigned N : {1, 2, 3, 4})
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(N)), std::nullopt);
}

/// drainCappedRecords removes the oldest records from the register unit cache.
TEST_F(AMDGPUGFX12EventTrackingTest, RegUnitsDrainCappedRecords) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &L0 = BB0.front();
  MachineInstr &L1 = *std::next(BB0.begin());

  EventTracker &ET = joinBlock(BB0);
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const unsigned Cap = getCounter(T, Counters).getLimit() - 1;
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // The oldest record has its own register unit, all the others share another
  // one.
  record(ET, LOAD_CNT, L0, /*IsPersistent=*/true, Ev, RU(9));
  constexpr unsigned Extra = 3;
  for (unsigned I = 1; I < Cap + Extra; ++I)
    record(ET, LOAD_CNT, L1, /*IsPersistent=*/true, Ev, RU(7));
  ASSERT_TRUE(ET.isCapped(T));
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(9)), Cap + Extra - 1);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(7)), 0u);

  ET.drainCappedRecords(T);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(9)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(7)), 0u);
}

/// At a join, the youngest record of a register unit is the one with the
/// lowest merged wait value across all predecessors.
TEST_F(AMDGPUGFX12EventTrackingTest, RegUnitsMerge) {
  StringRef MIR = R"(
name:            RegUnitsMerge
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $vgpr8_vgpr9, $vgpr10_vgpr11, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.2, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    successors: %bb.3
    liveins: $vgpr6_vgpr7
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr8_vgpr9, $vgpr10_vgpr11
    $vgpr8 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec
    $vgpr10 = GLOBAL_LOAD_DWORD $vgpr10_vgpr11, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("RegUnitsMerge");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &A = BB0.front();
  MachineInstr &B = BB1.front();
  MachineInstr &C = BB2.front();
  MachineInstr &D = *std::next(BB2.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Ev = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  record(joinBlock(BB0), LOAD_CNT, A, /*IsPersistent=*/true, Ev, RU(1));
  record(joinBlock(BB1), LOAD_CNT, B, /*IsPersistent=*/true, Ev, RU(2));
  EventTracker &ET2 = joinBlock(BB2);
  record(ET2, LOAD_CNT, C, /*IsPersistent=*/true, Ev, {RU(1), RU(3)});
  record(ET2, LOAD_CNT, D, /*IsPersistent=*/true, Ev, RU(4));

  // bb.1: A = 1, B = 0. bb.2: A = 2, C = 1, D = 0.
  // Merged: A = 1, B = 0, C = 1, D = 0.
  EventTracker &ET = joinBlock(BB3);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), 0u);
}

/// drainIf removes records from the middle of the timeline. The remaining
/// records keep their wait values, the count is unchanged, and the pending
/// events and the register unit cache are rebuilt.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainIf) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  auto It = BB0.begin();
  MachineInstr &L0 = *It++;
  MachineInstr &L1 = *It++;
  MachineInstr &L2 = *It++;

  EventTracker &ET = joinBlock(BB0);
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Inv = SingleHWEvent::encode(HWEvents::VMEM_INV_ACCESS);
  const MCRegUnit L0Units[] = {RU(1), RU(2)};
  const MCRegUnit L1Units[] = {RU(2), RU(3)};
  const MCRegUnit L2Units[] = {RU(4)};
  record(ET, LOAD_CNT, L0, /*IsPersistent=*/true, Read, L0Units);
  record(ET, LOAD_CNT, L1, /*IsPersistent=*/true, Inv, L1Units);
  record(ET, LOAD_CNT, L2, /*IsPersistent=*/true, Read, L2Units);
  ASSERT_EQ(ET.getPendingEvents(T),
            HWEvents::VMEM_READ_ACCESS | HWEvents::VMEM_INV_ACCESS);
  ASSERT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 1u);

  // Remove L1, in the middle of the timeline.
  ET.drainIf(T, [&](const EventTracker::EventInfo &R) { return R.MI == &L1; });
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif

  auto LoadCnt = TrackerRecordsChecker(ET, T);
  EXPECT_EQ(LoadCnt.getCount(), 3u);
  EXPECT_TRUE(LoadCnt.hasRecords({
      {AMDGPU::GLOBAL_LOAD_DWORD, 2},
      {AMDGPU::GLOBAL_LOAD_DWORD, 0},
  }));
  EXPECT_EQ(LoadCnt.front().MI, &L0);
  EXPECT_EQ(LoadCnt.back().MI, &L2);

  // Pending events no longer include L1's kind.
  EXPECT_EQ(ET.getPendingEvents(T), HWEvents::VMEM_READ_ACCESS);

  // The register unit cache no longer finds L1: unit 2 falls back to L0, and
  // unit 3 is gone.
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 2u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 2u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), 0u);

  // New records still age the remaining ones from the unchanged clock.
  record(ET, LOAD_CNT, L1, /*IsPersistent=*/true, Inv, L1Units);
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).hasRecords({
      {AMDGPU::GLOBAL_LOAD_DWORD, 3},
      {AMDGPU::GLOBAL_LOAD_DWORD, 1},
      {AMDGPU::GLOBAL_LOAD_DWORD, 0},
  }));
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 0u);

  // Removing every record leaves the count alone.
  ET.drainIf(T, [](const EventTracker::EventInfo &) { return true; });
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).empty());
  EXPECT_EQ(ET.count(T), 4u);
  EXPECT_FALSE(ET.getPendingEvents(T).any());
  for (unsigned N : {1, 2, 3, 4})
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(N)), std::nullopt);
}

/// On a diamond whose predecessors record different kinds, drainIf on one kind
/// keeps the records of the other kind with their post-merge wait values.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainIfAfterMerge) {
  StringRef MIR = R"(
name:            DrainIfAfterMerge
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $vgpr8_vgpr9, $vgpr10_vgpr11, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.2, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    successors: %bb.3
    liveins: $vgpr6_vgpr7
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr8_vgpr9, $vgpr10_vgpr11
    $vgpr8 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec
    $vgpr10 = GLOBAL_LOAD_DWORD $vgpr10_vgpr11, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("DrainIfAfterMerge");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &A = BB0.front();
  MachineInstr &B = BB1.front();
  MachineInstr &C = BB2.front();
  MachineInstr &D = *std::next(BB2.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Inv = SingleHWEvent::encode(HWEvents::VMEM_INV_ACCESS);
  // bb.0 and bb.1 record reads, bb.2 records invalidates.
  record(joinBlock(BB0), LOAD_CNT, A, /*IsPersistent=*/true, Read, RU(1));
  record(joinBlock(BB1), LOAD_CNT, B, /*IsPersistent=*/true, Read, RU(2));
  EventTracker &ET2 = joinBlock(BB2);
  record(ET2, LOAD_CNT, C, /*IsPersistent=*/true, Inv, RU(3));
  record(ET2, LOAD_CNT, D, /*IsPersistent=*/true, Inv, RU(4));

  // bb.1: A = 1, B = 0. bb.2: A = 2, C = 1, D = 0.
  // Merged: A = 1, C = 1, B = 0, D = 0, count = 3.
  EventTracker &ET = joinBlock(BB3);
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    ASSERT_EQ(LoadCnt.size(), 4u);
    ASSERT_EQ(LoadCnt.getCount(), 3u);
  }

  ET.drainIf(T, [](const EventTracker::EventInfo &R) {
    return HWEvents(R.Kind) == HWEvents::VMEM_INV_ACCESS;
  });
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif

  auto LoadCnt = TrackerRecordsChecker(ET, T);
  EXPECT_EQ(LoadCnt.getCount(), 3u);
  EXPECT_TRUE(LoadCnt.hasRecords({
      {AMDGPU::GLOBAL_LOAD_DWORD, 1, &BB0},
      {AMDGPU::GLOBAL_LOAD_DWORD, 0, &BB1},
  }));
  EXPECT_EQ(ET.getPendingEvents(T), HWEvents::VMEM_READ_ACCESS);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(4)), std::nullopt);
}

/// drainIf with a predicate that matches nothing leaves the tracker unchanged.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainIfNoMatch) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);

  EventTracker &ET = visitAll(BB0);
  const EventTracker Before = ET;
  ASSERT_FALSE(TrackerRecordsChecker(ET, AMDGPU::LOAD_CNT).empty());

  for (const AMDGPUInstCounter &IC : Counters)
    ET.drainIf(IC.getType(),
               [](const EventTracker::EventInfo &) { return false; });
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_TRUE(ET.isEquivalentTo(Before));
  for (const AMDGPUInstCounter &IC : Counters) {
    EXPECT_EQ(ET.getPendingEvents(IC.getType()),
              Before.getPendingEvents(IC.getType()));
  }
}

/// Entering a block with a single predecessor (fast path) gives the same state
/// as the general merge of identical predecessors.
TEST_F(AMDGPUGFX12EventTrackingTest, SinglePredecessorJoin) {
  ASSERT_TRUE(parseMIR(DiamondMIR));
  MachineFunction &MF = getMF("Diamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &L0 = BB0.front();
  MachineInstr &L1 = *std::next(BB0.begin());
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Write =
      SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS);

  // L0 is persistent, but finalize still removes its older duplicate records.
  auto VisitBB0 = [&](bool DuplicateL0) -> EventTracker & {
    EventTracker &ET0 = joinBlock(BB0);
    record(ET0, LOAD_CNT, L0, /*IsPersistent=*/true, Read, RU(1));
    record(ET0, LOAD_CNT, L1, /*IsPersistent=*/true, Read, {RU(2), RU(3)});
    record(ET0, STORE_CNT, L1, /*IsPersistent=*/true, Write);
    ET0.markIndeterminate(AMDGPU::STORE_CNT);
    ET0.drain(AMDGPU::LOAD_CNT, 1);
    record(ET0, LOAD_CNT, L0, /*IsPersistent=*/true, Read, RU(1));
    if (DuplicateL0) {
      record(ET0, LOAD_CNT, L0, /*IsPersistent=*/true, Read, RU(1));
      EXPECT_EQ(numPersistentRecords(ET0, AMDGPU::LOAD_CNT), 3u);
    }
    ET0.finalize();
    return ET0;
  };

  EventTracker &ET0 = VisitBB0(/*DuplicateL0=*/false);
  // bb.1 has a single predecessor: fast path.
  EventTracker &ET1 = joinBlock(BB1);
  // bb.3 has two predecessors: general merge, here of bb.0 twice.
  EventTracker Merged = EventTracker::join(Ctx, BB3, Counters, {&ET0, &ET0});
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET1.verify();
  Merged.verify();
#endif

  EXPECT_TRUE(ET1.isEquivalentTo(ET0));
  EXPECT_TRUE(ET1.isEquivalentTo(Merged));
  for (InstCounterType T : {AMDGPU::LOAD_CNT, AMDGPU::STORE_CNT}) {
    EXPECT_EQ(ET1.getPendingEvents(T), Merged.getPendingEvents(T));
    EXPECT_EQ(ET1.isIndeterminate(T), Merged.isIndeterminate(T));
  }
  for (unsigned N : {1, 2, 3, 4})
    EXPECT_EQ(ET1.getWaitValueForYoungest(AMDGPU::LOAD_CNT, RU(N)),
              Merged.getWaitValueForYoungest(AMDGPU::LOAD_CNT, RU(N)));

  // Two records of L0 in bb.0 (as if one came over a backedge): finalize
  // collapses them, so the single predecessor join has nothing to collapse.
  VisitBB0(/*DuplicateL0=*/true);
  ASSERT_EQ(numPersistentRecords(ET0, AMDGPU::LOAD_CNT), 2u);
  EventTracker &ET1Dup = joinBlock(BB1);
  Merged = EventTracker::join(Ctx, BB3, Counters, {&ET0, &ET0});
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET1Dup.verify();
#endif
  EXPECT_EQ(numPersistentRecords(ET1Dup, AMDGPU::LOAD_CNT), 2u);
  EXPECT_TRUE(ET1Dup.isEquivalentTo(Merged));
  EXPECT_EQ(ET1Dup.getWaitValueForYoungest(AMDGPU::LOAD_CNT, RU(1)), 0u);
}

/// Records made after a full drain get the same wait values as on a fresh
/// tracker, and later partial drains only see them.
TEST_F(AMDGPUGFX12EventTrackingTest, RecordAfterFullDrain) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());
  MachineInstr &C = *std::next(BB0.begin(), 2);

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/true, Read, RU(2));
  ET.drain(T);
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).unused());

  record(ET, T, C, /*IsPersistent=*/true, Read, RU(3));
  record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 2u);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 1},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), 1u);

  ET.drain(T, 1);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 1u);
    EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0, &BB0}}));
  }
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(3)), std::nullopt);

  // After a full drain, the tracker is equal to a fresh one that saw the same
  // records.
  ET.drain(T);
  record(ET, T, B, /*IsPersistent=*/true, Read, RU(2));
  EventTracker Fresh = EventTracker::join(Ctx, BB0, Counters, {});
  record(Fresh, T, B, /*IsPersistent=*/true, Read, RU(2));
  EXPECT_TRUE(ET.isEquivalentTo(Fresh));
}

/// A loop join where the live span of the backedge (clock minus watermark) is
/// larger than its largest record wait value, because drainIf removed the
/// oldest record. Wait values must be unaffected by the rebase.
TEST_F(AMDGPUGFX12EventTrackingTest, LoopJoinSpanAboveLargestWait) {
  StringRef MIR = R"(
name:            LoopJoinSpan
body:             |
  bb.0:
    successors: %bb.1
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $scc

  bb.1:
    successors: %bb.1, %bb.2
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.1, implicit $scc
    S_BRANCH %bb.2

  bb.2:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("LoopJoinSpan");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineInstr &A = BB1.front();
  MachineInstr &B = *std::next(BB1.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  joinBlock(BB0);
  auto VisitLoop = [&]() -> EventTracker & {
    EventTracker &ET = joinBlock(BB1);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
    ET.verify();
#endif
    record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
    record(ET, T, B, /*IsPersistent=*/true, Read, RU(2));
    return ET;
  };

  // First visit: A = 1, B = 0. Remove A: the span (2) now exceeds the largest
  // wait value (0).
  EventTracker &ET = VisitLoop();
  ET.drainIf(T, [&](const EventTracker::EventInfo &R) { return R.MI == &A; });
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 2u);
    EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 0}}));
    EXPECT_EQ(LoadCnt.front().MI, &B);
  }

  // Second visit: B from the backedge is 0 at the join, then aged by 2.
  // B is recorded twice (backedge and this iteration), A once.
  VisitLoop();
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 4u);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 2},
        {AMDGPU::GLOBAL_LOAD_DWORD, 1},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);

  // A partial drain after the rebase removes exactly the records with a wait
  // value >= N.
  ET.drain(T, 2);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 2u);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 1},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }

  // Third visit: the records from the backedge are aged by 2.
  VisitLoop();
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_TRUE(LoadCnt.hasRecords({
        {AMDGPU::GLOBAL_LOAD_DWORD, 3},
        {AMDGPU::GLOBAL_LOAD_DWORD, 2},
        {AMDGPU::GLOBAL_LOAD_DWORD, 1},
        {AMDGPU::GLOBAL_LOAD_DWORD, 0},
    }));
  }
}

using Checkpoint = EventTrackerCheckpoint;

/// The checkpoint returned by record has the wait value of the new record,
/// and ages with later records.
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointFromRecord) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());
  MachineInstr &C = *std::next(BB0.begin(), 2);

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  Checkpoint PA = record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
  EXPECT_EQ(PA.getCounter(), T);
  EXPECT_EQ(ET.getWaitValue(PA), 0u);

  Checkpoint PB = record(ET, T, B, /*IsPersistent=*/true, Read, RU(2));
  Checkpoint PC = record(ET, T, C, /*IsPersistent=*/true, Read, RU(3),
                         /*Increment=*/3);
  EXPECT_EQ(ET.getWaitValue(PA), 4u);
  EXPECT_EQ(ET.getWaitValue(PB), 3u);
  EXPECT_EQ(ET.getWaitValue(PC), 0u);
  // Same wait values as the records.
  EXPECT_EQ(ET.getWaitValue(PA), ET.getWaitValueForYoungest(T, RU(1)));
  EXPECT_EQ(ET.getWaitValue(PB), ET.getWaitValueForYoungest(T, RU(2)));
}

/// A drain kills the checkpoints of the events it guarantees completed.
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointDrain) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());
  MachineInstr &C = *std::next(BB0.begin(), 2);

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  Checkpoint PA = record(ET, T, A, /*IsPersistent=*/true, Read);
  Checkpoint PB = record(ET, T, B, /*IsPersistent=*/true, Read);
  Checkpoint PC = record(ET, T, C, /*IsPersistent=*/true, Read);

  // Draining above the count kills nothing.
  ET.drain(T, 5);
  EXPECT_EQ(ET.getWaitValue(PA), 2u);

  ET.drain(T, 1);
  EXPECT_EQ(ET.getWaitValue(PA), std::nullopt);
  EXPECT_EQ(ET.getWaitValue(PB), std::nullopt);
  EXPECT_EQ(ET.getWaitValue(PC), 0u);

  // Other counters are unaffected.
  Checkpoint PS = record(ET, AMDGPU::STORE_CNT, A, /*IsPersistent=*/true,
                         SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS));
  ET.drain(T);
  EXPECT_EQ(ET.getWaitValue(PC), std::nullopt);
  EXPECT_EQ(ET.getWaitValue(PS), 0u);

  // A checkpoint taken after a full drain is live, older ones stay dead.
  Checkpoint PA2 = record(ET, T, A, /*IsPersistent=*/true, Read);
  EXPECT_EQ(ET.getWaitValue(PA2), 0u);
  EXPECT_EQ(ET.getWaitValue(PA), std::nullopt);
}

/// A checkpoint outlives its record when the record is removed without a
/// guarantee on older events (drainIf).
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointOutlivesRecord) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  Checkpoint PA = record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/true, Read, RU(2));
  ET.drainIf(T, [&](const EventTracker::EventInfo &R) { return R.MI == &A; });
  ASSERT_EQ(ET.getWaitValueForYoungest(T, RU(1)), std::nullopt);
  EXPECT_EQ(ET.getWaitValue(PA), 1u);
}

constexpr const char *DiamondLoadsMIR = R"(
name:            DiamondLoads
body:             |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $vgpr8_vgpr9, $vgpr10_vgpr11, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.2, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    successors: %bb.3
    liveins: $vgpr6_vgpr7
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    successors: %bb.3
    liveins: $vgpr8_vgpr9, $vgpr10_vgpr11
    $vgpr8 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec
    $vgpr10 = GLOBAL_LOAD_DWORD $vgpr10_vgpr11, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";

/// Checkpoints are rebased through a single-predecessor join (copy) and a
/// two-predecessor join, keeping their wait value in each predecessor.
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointDiamond) {
  ASSERT_TRUE(parseMIR(DiamondLoadsMIR));
  MachineFunction &MF = getMF("DiamondLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &A = BB0.front();
  MachineInstr &B = BB1.front();
  MachineInstr &C = BB2.front();
  MachineInstr &D = *std::next(BB2.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET0 = joinBlock(BB0);
  Checkpoint PA0 = record(ET0, T, A, /*IsPersistent=*/true, Read);

  EventTracker &ET1 = joinBlock(BB1);
  std::optional<Checkpoint> PA1 = ET1.rebase(ET0, PA0);
  ASSERT_TRUE(PA1);
  EXPECT_EQ(ET1.getWaitValue(*PA1), 0u);
  Checkpoint PB1 = record(ET1, T, B, /*IsPersistent=*/true, Read);
  EXPECT_EQ(ET1.getWaitValue(*PA1), 1u);

  EventTracker &ET2 = joinBlock(BB2);
  std::optional<Checkpoint> PA2 = ET2.rebase(ET0, PA0);
  ASSERT_TRUE(PA2);
  record(ET2, T, C, /*IsPersistent=*/true, Read);
  Checkpoint PD2 = record(ET2, T, D, /*IsPersistent=*/true, Read);
  EXPECT_EQ(ET2.getWaitValue(*PA2), 2u);

  // bb.1: A = 1, B = 0. bb.2: A = 2, C = 1, D = 0.
  EventTracker &ET3 = joinBlock(BB3);
  std::optional<Checkpoint> PA31 = ET3.rebase(ET1, *PA1);
  std::optional<Checkpoint> PA32 = ET3.rebase(ET2, *PA2);
  std::optional<Checkpoint> PB3 = ET3.rebase(ET1, PB1);
  std::optional<Checkpoint> PD3 = ET3.rebase(ET2, PD2);
  ASSERT_TRUE(PA31 && PA32 && PB3 && PD3);
  EXPECT_EQ(ET3.getWaitValue(*PA31), 1u);
  EXPECT_EQ(ET3.getWaitValue(*PA32), 2u);
  EXPECT_EQ(ET3.getWaitValue(*PB3), 0u);
  EXPECT_EQ(ET3.getWaitValue(*PD3), 0u);

  // Rebased checkpoints age with the joined frame.
  record(ET3, T, A, /*IsPersistent=*/true, Read);
  EXPECT_EQ(ET3.getWaitValue(*PA31), 2u);
  EXPECT_EQ(ET3.getWaitValue(*PB3), 1u);

  // A predecessor drain kills the checkpoints of that predecessor only.
  EventTracker &ET2Drained = joinBlock(BB2);
  PA2 = ET2Drained.rebase(ET0, PA0);
  ASSERT_TRUE(PA2);
  record(ET2Drained, T, C, /*IsPersistent=*/true, Read);
  PD2 = record(ET2Drained, T, D, /*IsPersistent=*/true, Read);
  ET2Drained.drain(T, 1);
  EventTracker &ET3Again = joinBlock(BB3);
  EXPECT_TRUE(ET3Again.rebase(ET1, *PA1));
  EXPECT_FALSE(ET3Again.rebase(ET2Drained, *PA2));
  EXPECT_TRUE(ET3Again.rebase(ET2Drained, PD2));
}

/// Joining async marks keeps, per counter, the youngest live checkpoint of the
/// predecessors, whatever their order.
TEST_F(AMDGPUGFX12EventTrackingTest, AsyncMarkJoinKeepsYoungest) {
  ASSERT_TRUE(parseMIR(DiamondLoadsMIR));
  MachineFunction &MF = getMF("DiamondLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &A = BB0.front();
  MachineInstr &B = BB1.front();
  MachineInstr &C = BB2.front();
  MachineInstr &D = *std::next(BB2.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET0 = joinBlock(BB0);
  record(ET0, T, A, /*IsPersistent=*/true, Read);

  // bb.1 marks B: wait value 0 at the exit.
  EventTracker &ET1 = joinBlock(BB1);
  AsyncMarkState S1;
  S1.recordAsync(record(ET1, T, B, /*IsPersistent=*/true, Read));
  S1.pushMark();

  // bb.2 marks C: wait value 1 at the exit.
  EventTracker &ET2 = joinBlock(BB2);
  AsyncMarkState S2;
  S2.recordAsync(record(ET2, T, C, /*IsPersistent=*/true, Read));
  S2.pushMark();
  record(ET2, T, D, /*IsPersistent=*/true, Read);

  const AsyncMarkState *Preds[] = {&S1, &S2};
  const EventTracker *PredETs[] = {&ET1, &ET2};
  const AsyncMarkState *RevPreds[] = {&S2, &S1};
  const EventTracker *RevPredETs[] = {&ET2, &ET1};

  EventTracker &ET3 = joinBlock(BB3);
  for (const AsyncMarkState &Joined :
       {AsyncMarkState::join(ET3, Preds, PredETs),
        AsyncMarkState::join(ET3, RevPreds, RevPredETs)}) {
    ASSERT_EQ(Joined.getMarks().size(), 1u);
    EXPECT_EQ(Joined.getMarks()[0].getWaitValue(T, ET3), 0u);
  }

  // The mark of bb.1 alone resolves to B, the one of bb.2 alone to C.
  EXPECT_EQ(AsyncMarkState::join(ET3, ArrayRef(Preds).take_front(1),
                                 ArrayRef(PredETs).take_front(1))
                .getMarks()[0]
                .getWaitValue(T, ET3),
            0u);
  EXPECT_EQ(AsyncMarkState::join(ET3, ArrayRef(Preds).drop_front(1),
                                 ArrayRef(PredETs).drop_front(1))
                .getMarks()[0]
                .getWaitValue(T, ET3),
            1u);

  // C is drained in bb.2: its checkpoint is dead, the join keeps B.
  EventTracker &ET2Drained = joinBlock(BB2);
  AsyncMarkState S2Drained;
  S2Drained.recordAsync(record(ET2Drained, T, C, /*IsPersistent=*/true, Read));
  S2Drained.pushMark();
  record(ET2Drained, T, D, /*IsPersistent=*/true, Read);
  ET2Drained.drain(T, 1);
  const AsyncMarkState *DrainedPreds[] = {&S2Drained, &S1};

  EventTracker &ET3Again = joinBlock(BB3);
  const AsyncMarkState Joined =
      AsyncMarkState::join(ET3Again, DrainedPreds, RevPredETs);
  ASSERT_EQ(Joined.getMarks().size(), 1u);
  EXPECT_EQ(Joined.getMarks()[0].getWaitValue(T, ET3Again), 0u);
  EXPECT_TRUE(AsyncMarkState::join(ET3Again,
                                   ArrayRef(DrainedPreds).take_front(1),
                                   ArrayRef(RevPredETs).take_front(1))
                  .isDead(ET3Again));
}

/// A block that is its own predecessor: checkpoints are rebased from its
/// previous out-state.
TEST_F(AMDGPUGFX12EventTrackingTest, CheckpointSelfLoop) {
  StringRef MIR = R"(
name:            CheckpointSelfLoop
body:             |
  bb.0:
    successors: %bb.1
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $scc

  bb.1:
    successors: %bb.1, %bb.2
    liveins: $vgpr4_vgpr5, $vgpr6_vgpr7, $scc
    $vgpr4 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec
    $vgpr6 = GLOBAL_LOAD_DWORD $vgpr6_vgpr7, 0, 0, implicit $exec
    S_CBRANCH_SCC1 %bb.1, implicit $scc
    S_BRANCH %bb.2

  bb.2:
    S_ENDPGM 0
...
)";
  ASSERT_TRUE(parseMIR(MIR));
  MachineFunction &MF = getMF("CheckpointSelfLoop");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineInstr &A = BB1.front();
  MachineInstr &B = *std::next(BB1.begin());

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  joinBlock(BB0);
  EventTracker &ET = joinBlock(BB1);
  Checkpoint PA = record(ET, T, A, /*IsPersistent=*/true, Read);
  Checkpoint PB = record(ET, T, B, /*IsPersistent=*/true, Read);
  Checkpoint PB2 = record(ET, T, B, /*IsPersistent=*/true, Read);
  // Kill A: the join rebases bb.1 on a smaller clock (live span of 2).
  ET.drain(T, 2);

  // The fixture replaces the tracker of bb.1: keep its previous out-state.
  ET.finalize();
  const EventTracker Old = ET;
  joinBlock(BB1);
  EXPECT_FALSE(ET.rebase(Old, PA));
  std::optional<Checkpoint> NewPB = ET.rebase(Old, PB);
  std::optional<Checkpoint> NewPB2 = ET.rebase(Old, PB2);
  ASSERT_TRUE(NewPB && NewPB2);
  EXPECT_EQ(ET.getWaitValue(*NewPB), 1u);
  EXPECT_EQ(ET.getWaitValue(*NewPB2), 0u);
  // The merged record of B is the youngest one.
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).hasRecords({
      {AMDGPU::GLOBAL_LOAD_DWORD, 0},
  }));

  // The rebased checkpoints live in the new frame.
  Checkpoint PA3 = record(ET, T, A, /*IsPersistent=*/true, Read);
  EXPECT_EQ(ET.getWaitValue(*NewPB), 2u);
  EXPECT_EQ(ET.getWaitValue(*NewPB2), 1u);
  EXPECT_EQ(ET.getWaitValue(PA3), 0u);
}

/// Only persistent records are visible. finalize may remove shadowed
/// non-persistent records, but the youngest-record queries are unchanged.
TEST_F(AMDGPUGFX12EventTrackingTest, FinalizeKeepsPersistentRecords) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());
  MachineInstr &C = *std::next(BB0.begin(), 2);

  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  // A and B are shadowed by C. Only A is persistent.
  EventTracker &ET = joinBlock(BB0);
  record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/false, Read, RU(1));
  record(ET, T, C, /*IsPersistent=*/false, Read, RU(1));

  const auto Check = [&] {
    auto LoadCnt = TrackerRecordsChecker(ET, T);
    EXPECT_EQ(LoadCnt.getCount(), 3u);
    EXPECT_TRUE(LoadCnt.hasRecords({{AMDGPU::GLOBAL_LOAD_DWORD, 2}}));
    EXPECT_EQ(LoadCnt.front().MI, &A);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Read), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Read), 0u);
  };
  Check();

  ET.finalize();
  EXPECT_TRUE(ET.isFinalized());
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  Check();
}

/// The context computes the EventInfo of each (MI, counter) once, and gives
/// each one a distinct, increasing Ord.
TEST_F(AMDGPUGFX12EventTrackingTest, ContextUniquesEventInfo) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());

  EventTracker &ET = joinBlock(BB0);
  const AMDGPUInstCounter &LoadIC = getCounter(AMDGPU::LOAD_CNT, Counters);
  const AMDGPUInstCounter &StoreIC = getCounter(AMDGPU::STORE_CNT, Counters);
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Write =
      SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS);
  const MCRegUnit Units[] = {RU(1), RU(2)};

  ASSERT_TRUE(Ctx.setSpec(A, AMDGPU::LOAD_CNT,
                          {Read, /*IsPersistent=*/true, {RU(1), RU(2)}}));
  const EventTrackerContext::EventInfo *DA = Ctx.getOrCreate(&A, LoadIC);
  EXPECT_EQ(Ctx.NumComputed, 1u);
  EXPECT_EQ(DA->MI, &A);
  EXPECT_EQ(DA->Kind, Read);
  EXPECT_TRUE(DA->IsPersistent);
  EXPECT_EQ(DA->Increment, 1u);
  // The register units are copied into the context.
  EXPECT_EQ(DA->RUs, ArrayRef(Units));
  EXPECT_NE(DA->RUs.data(), Units);

  // Same (MI, counter): same EventInfo, not recomputed.
  EXPECT_EQ(Ctx.getOrCreate(&A, LoadIC), DA);
  EXPECT_EQ(Ctx.NumComputed, 1u);

  // Another MI, or another counter: another EventInfo, with a younger Ord.
  const EventTrackerContext::EventInfo *DB = Ctx.getOrCreate(&B, LoadIC);
  EXPECT_NE(DB, DA);
  EXPECT_LT(DA->Ord, DB->Ord);
  ASSERT_TRUE(
      Ctx.setSpec(A, AMDGPU::STORE_CNT, {Write, /*IsPersistent=*/false, {}}));
  const EventTrackerContext::EventInfo *DAStore = Ctx.getOrCreate(&A, StoreIC);
  EXPECT_NE(DAStore, DA);
  EXPECT_LT(DB->Ord, DAStore->Ord);
  EXPECT_EQ(Ctx.NumComputed, 3u);

  // The records of the trackers use the EventInfo of the context.
  ET.record(AMDGPU::LOAD_CNT, A);
  EXPECT_EQ(Ctx.NumComputed, 3u);
  EXPECT_EQ(oldestPersistentRecord(ET, AMDGPU::LOAD_CNT)->RUs.data(),
            DA->RUs.data());
}

constexpr const char *StoreDiamondMIR = R"(
name:            StoreDiamond
body:             |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr2, $scc
    S_CBRANCH_SCC1 %bb.2, implicit $scc
    S_BRANCH %bb.1

  bb.1:
    liveins: $vgpr0_vgpr1, $vgpr2
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.2:
    liveins: $vgpr0_vgpr1, $vgpr2
    GLOBAL_STORE_DWORD $vgpr0_vgpr1, $vgpr2, 0, 0, implicit $exec
    S_BRANCH %bb.3

  bb.3:
    S_ENDPGM 0
...
)";

/// Kind-filtered youngest queries, with and without register units, see
/// every record (persistent or not), and are stable across a join and
/// compaction.
TEST_F(AMDGPUGFX12EventTrackingTest, YoungestByKind) {
  ASSERT_TRUE(parseMIR(StoreDiamondMIR));
  MachineFunction &MF = getMF("StoreDiamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &S0 = BB0.front();
  MachineInstr &S1 = BB1.front();
  MachineInstr &S2 = BB2.front();
  constexpr InstCounterType T = AMDGPU::STORE_CNT;
  const SingleHWEvent Write =
      SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS);
  const SingleHWEvent Other =
      SingleHWEvent::encode(HWEvents::SCRATCH_WRITE_ACCESS);

  // bb.0: S0 (Other, RU 1). bb.1: S1 (Write, no RU). bb.2: S2 (Write, RU 2).
  record(joinBlock(BB0), T, S0, /*IsPersistent=*/false, Other, RU(1));
  {
    EventTracker &ET = joinBlock(BB1);
    record(ET, T, S1, /*IsPersistent=*/false, Write);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Write), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Other), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Other), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Write), std::nullopt);
    // No register units and no kind matches nothing.
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}), std::nullopt);
    EXPECT_EQ(numPersistentRecords(ET, T), 0u);
  }
  record(joinBlock(BB2), T, S2, /*IsPersistent=*/false, Write, RU(2));

  // Merged: S0 = 1, S1 = 0, S2 = 0.
  EventTracker &ET = joinBlock(BB3);
  const auto Check = [&] {
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Write), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Other), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2), Write), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2), Other), std::nullopt);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {RU(1), RU(2)}, Other), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {RU(1), RU(2)}), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(AMDGPU::LOAD_CNT, {}, Write),
              std::nullopt);
  };
  Check();
  ET.finalize();
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  Check();
}

/// drainIf only sees persistent records, and never removes the others.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainIfSkipsNonPersistent) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineInstr &A = BB0.front();
  MachineInstr &B = *std::next(BB0.begin());
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  record(ET, T, A, /*IsPersistent=*/true, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/false, Read, RU(2));

  unsigned NumCalls = 0;
  ET.drainIf(T, [&](const EventTracker::EventInfo &R) {
    ++NumCalls;
    EXPECT_TRUE(R.IsPersistent);
    return true;
  });
  EXPECT_EQ(NumCalls, 1u);
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).empty());
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);
}

/// A non-persistent record shadowed only by a younger persistent record
/// survives compaction, so removing the persistent record with drainIf after
/// a join falls back to it.
TEST_F(AMDGPUGFX12EventTrackingTest,
       CompactionKeepsRecordsShadowedByPersistent) {
  ASSERT_TRUE(parseMIR(StoreDiamondMIR));
  MachineFunction &MF = getMF("StoreDiamond");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  // Any MachineInstr can be recorded with a custom spec.
  MachineInstr &Y = BB0.front();
  MachineInstr &X = *std::next(BB0.begin());
  constexpr InstCounterType T = AMDGPU::STORE_CNT;
  const SingleHWEvent Write =
      SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS);

  EventTracker &ET0 = joinBlock(BB0);
  record(ET0, T, Y, /*IsPersistent=*/false, Write, RU(1));
  record(ET0, T, X, /*IsPersistent=*/true, Write, RU(1));
  ET0.finalize();
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET0.verify();
#endif

  EventTracker &ET = joinBlock(BB1);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);

  ET.drainIf(T, [&](const EventTracker::EventInfo &R) { return R.MI == &X; });
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_TRUE(TrackerRecordsChecker(ET, T).empty());
  EXPECT_EQ(ET.getPendingEvents(T), HWEvents::VMEM_WRITE_ACCESS);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Write), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Write), 1u);
}

/// A persistent and a non-persistent record that share a stamp after a join:
/// removing the persistent one keeps the other one visible.
TEST_F(AMDGPUGFX12EventTrackingTest, DrainIfSameStampAfterJoin) {
  ASSERT_TRUE(parseMIR(StoreDiamondMIR));
  MachineFunction &MF = getMF("StoreDiamond");
  MachineBasicBlock &BB1 = *MF.getBlockNumbered(1);
  MachineBasicBlock &BB2 = *MF.getBlockNumbered(2);
  MachineBasicBlock &BB3 = *MF.getBlockNumbered(3);
  MachineInstr &S1 = BB1.front();
  MachineInstr &S2 = BB2.front();
  constexpr InstCounterType T = AMDGPU::STORE_CNT;
  const SingleHWEvent Write =
      SingleHWEvent::encode(HWEvents::VMEM_WRITE_ACCESS);

  record(joinBlock(BB1), T, S1, /*IsPersistent=*/false, Write, RU(1));
  record(joinBlock(BB2), T, S2, /*IsPersistent=*/true, Write, RU(1));

  EventTracker &ET = joinBlock(BB3);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);
  ET.drainIf(T, [&](const EventTracker::EventInfo &R) { return R.MI == &S2; });

  const auto Check = [&] {
    EXPECT_TRUE(TrackerRecordsChecker(ET, T).empty());
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Write), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Write), 0u);
  };
  Check();
  ET.finalize();
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  Check();
}

/// (RU, Kind), (RU, any kind) and kind-only queries are answered separately
/// when kinds alternate on the same register unit, across compaction.
TEST_F(AMDGPUGFX12EventTrackingTest, AlternatingKindsOnRegUnit) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  auto It = BB0.begin();
  MachineInstr &A = *It++;
  MachineInstr &B = *It++;
  MachineInstr &C = *It++;
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Inv = SingleHWEvent::encode(HWEvents::VMEM_INV_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  record(ET, T, A, /*IsPersistent=*/false, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/false, Inv, RU(1));
  record(ET, T, C, /*IsPersistent=*/false, Read, RU(2));

  const auto Check = [&] {
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Read), 2u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Inv), 1u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2), Inv), std::nullopt);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {RU(1), RU(2)}, Read), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Read), 0u);
    EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Inv), 1u);
  };
  Check();
  ET.finalize();
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  // A is still the youngest record of (RU 1, Read): it was not compacted away.
  Check();
}

/// Partial drains keep every cache exact.
TEST_F(AMDGPUGFX12EventTrackingTest, PartialDrainUpdatesCaches) {
  ASSERT_TRUE(parseMIR(ThreeLoadsMIR));
  MachineFunction &MF = getMF("ThreeLoads");
  MachineBasicBlock &BB0 = *MF.getBlockNumbered(0);
  auto It = BB0.begin();
  MachineInstr &A = *It++;
  MachineInstr &B = *It++;
  MachineInstr &C = *It++;
  constexpr InstCounterType T = AMDGPU::LOAD_CNT;
  const SingleHWEvent Read = SingleHWEvent::encode(HWEvents::VMEM_READ_ACCESS);
  const SingleHWEvent Inv = SingleHWEvent::encode(HWEvents::VMEM_INV_ACCESS);

  EventTracker &ET = joinBlock(BB0);
  record(ET, T, A, /*IsPersistent=*/false, Read, RU(1));
  record(ET, T, B, /*IsPersistent=*/false, Inv, RU(1));
  record(ET, T, C, /*IsPersistent=*/false, Read, RU(2));

  // Removes A.
  ET.drain(T, 2);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_EQ(ET.getPendingEvents(T),
            HWEvents::VMEM_READ_ACCESS | HWEvents::VMEM_INV_ACCESS);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1), Read), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), 1u);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Read), 0u);

  // Removes B.
  ET.drain(T, 1);
#if !defined(NDEBUG) || defined(EXPENSIVE_CHECKS)
  ET.verify();
#endif
  EXPECT_EQ(ET.getPendingEvents(T), HWEvents::VMEM_READ_ACCESS);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, {}, Inv), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(1)), std::nullopt);
  EXPECT_EQ(ET.getWaitValueForYoungest(T, RU(2)), 0u);
}

} // namespace
