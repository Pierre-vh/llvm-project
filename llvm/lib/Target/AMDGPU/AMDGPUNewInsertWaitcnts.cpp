//===- AMDGPUNewInsertWaitcnts.cpp - Insert wait instructions -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
/// \file
///   Thoughts as I write this:
///     - I think there is even more opportunity to split things between files
///       here. e.g. all the stuff that computes Waitcnt values from State
///       could be in a separate class.
///       Consider putting everything into a separate folder so I can create
///       multiple files?
//
//===----------------------------------------------------------------------===//

#include "AMDGPUNewInsertWaitcnts.h"
#include "AMDGPU.h"
#include "AMDGPUEventTracking.h"
#include "AMDGPUHWEvents.h"
#include "AMDGPUMachineFunctionInfo.h"
#include "AMDGPUNewInsertWaitcntsUtils.h"
#include "AMDGPUWaitcntRewriter.h"
#include "GCNSubtarget.h"
#include "llvm/ADT/Statistic.h"
#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/CodeGen/MachineFunction.h"
#include "llvm/CodeGen/MachineFunctionPass.h"
#include "llvm/CodeGen/MachineLoopInfo.h"
#include "llvm/CodeGen/MachinePostDominators.h"
#include "llvm/InitializePasses.h"
#include "llvm/Target/TargetMachine.h"
#include <array>
#include <optional>

using namespace llvm;
using namespace llvm::AMDGPU;

#define DEBUG_TYPE "amdgpu-new-insert-waitcnts"
#define PASS_NAME "AMDGPU New Insert Waitcnts"

STATISTIC(NumCounterWidened, "Number of counters widened in retreating MBBs");

namespace {

struct PassOptions {
  /// For each "retreating" MBB, set an iteration limit:
  /// When the limit is reached, we force-drain the MBB before its terminator.
  /// Using a limit of 0 forces the pass to do a conservative "one-shot"
  /// approach of waitcnt insertion.
  ///
  /// FIXME: Number demands an investigation.
  unsigned IterationLimitForRetreatingBlocks = 16;
  /// Global limit. This is multiplied by the number of blocks to visit.
  /// When the limit is reached, we force drain every future retreating MBB so
  /// their out state is empty.
  ///
  /// FIXME: Number demands an investigation.
  unsigned GlobalLimit = 32;
};

struct State {
  /// Creates the out-state of a block that was not visited yet.
  State(EventTrackerContext &Ctx, const MachineBasicBlock &MBB,
        ArrayRef<AMDGPUInstCounter> Counters)
      : ET(Ctx, MBB, Counters) {}

  /// \returns the in-state of \p MBB: the join of \p Preds, the out-states of
  /// its predecessors.
  static State join(EventTrackerContext &Ctx, const MachineBasicBlock &MBB,
                    ArrayRef<AMDGPUInstCounter> Counters,
                    ArrayRef<const State *> Preds) {
    SmallVector<const EventTracker *, 4> PredETs;
    SmallVector<const AsyncMarkState *, 4> PredAsyncMarks;
    for (const State *P : Preds) {
      PredETs.push_back(&P->ET);
      PredAsyncMarks.push_back(&P->Async);
    }
    State S(EventTracker::join(Ctx, MBB, Counters, PredETs));
    S.Async = AsyncMarkState::join(S.ET, PredAsyncMarks, PredETs);
    return S;
  }

  EventTracker ET;
  AsyncMarkState Async;

  bool operator==(const State &Other) const {
    return ET.isEquivalentTo(Other.ET) &&
           Async.equals(ET, Other.Async, Other.ET);
  }

private:
  explicit State(EventTracker &&ET) : ET(std::move(ET)) {}
};

class AMDGPUNewInsertWaitcnts {
public:
  AMDGPUNewInsertWaitcnts(MachineFunction &MF, MachineLoopInfo &MLI,
                          MachinePostDominatorTree &PDT, AAResults *AA)
      : MF(MF), AA(AA), ST(MF.getSubtarget<GCNSubtarget>()),
        MFI(*MF.getInfo<AMDGPUMachineFunctionInfo>()), TII(*ST.getInstrInfo()),
        TRI(*ST.getRegisterInfo()), MRI(MF.getRegInfo()),
        InstCounters(MFI.getInstCounters()), IV(getIsaVersion(ST.getCPU())),
        RPO(MF), LoopPreInfo(MF, MLI) {
    SmemCounter = getCounterForEvent(HWEvents::SMEM_ACCESS, InstCounters);

    EntryBlocksNeedWaits = !MFI.isEntryFunction() &&
                           !MF.getFunction().hasFnAttribute(Attribute::Naked);

    // SIW:172-173
    OptNone = MF.getFunction().hasOptNone() ||
              MF.getTarget().getOptLevel() == CodeGenOptLevel::None;

    IsTgSplit =
        ST.hasTgSplitSupport() && AMDGPU::isTgSplitEnabled(MF.getFunction());
    if (ST.hasExtendedWaitCounts()) {
      IsExpertMode = AMDGPU::isExpertSchedulingMode(ST, MF.getFunction());
    }
  }

  /// Runs the pass on the function. \returns true if the MIR changed.
  bool run();

private:
  /// Releases the VGPRs before the S_ENDPGM wait points of \p Sol, if the
  /// function wants it (see \ref getVGPRDeallocMode).
  /// \returns true if the MIR changed.
  bool insertVGPRDeallocs(const Solution &Sol);

  /// Computes the waits of every block into \p Sol without modifying the MIR.
  void solve(Solution &Sol);

  /// Emits the waits in \p Sol into the MIR, rewriting the preceding waits of
  /// each decision point.
  /// \returns true if the MIR changed.
  bool apply(const Solution &Sol);

  /// Walks \p MBB from its in-state \p S. On return, \p S is the state at the
  /// end of the block, not yet finalized. Blocks in \p ForceDrain are fully
  /// drained before their terminator. The wait points of \p MBB are appended to
  /// \p BS.
  void walkBlock(MachineBasicBlock &MBB, State &S,
                 const DenseSet<const MachineBasicBlock *> &ForceDrain,
                 Solution::BasicBlockSolution &BS);

  /// Counters to drain at the end of a loop preheader.
  struct PreheaderFlush {
    /// All counters that can appear in \ref CountersToFlush: the VMEM load
    /// counters (LOAD_CNT, SAMPLE_CNT, BVH_CNT) and DS_CNT (GFX12+ only).
    static constexpr std::array<InstCounterType, 4> FlushableCounters = {
        LOAD_CNT, SAMPLE_CNT, BVH_CNT, DS_CNT};

    /// Counters to fully drain, a subset of \ref FlushableCounters.
    SmallVector<InstCounterType, FlushableCounters.size()> CountersToFlush;
  };

  /// \param S the state of \p MBB before its terminator
  /// \param MBB a basic block which may be a loop preheader.
  /// \returns the counters to drain at the end of \p MBB if it is a loop
  /// preheader
  PreheaderFlush shouldFlushPreheader(const State &S,
                                      const MachineBasicBlock &MBB);

  /// \returns true if sending the dealloc VGPRs message before an S_ENDPGM
  /// reached with state \p S is safe and useful: some store is in flight (the
  /// message lets the wave release its VGPRs while waiting for it) and none is
  /// a scratch store (it still needs its VGPRs). \p PendingForcedWait is the
  /// forced-after wait of the previous instruction, not applied to \p S yet.
  bool isSafeToDeallocVGPRs(const State &S, const Waitcnt &PendingForcedWait);

  /// \returns true if \p S has an outstanding SMEM_ACCESS event.
  bool hasPendingSMEM(const State &S) const;

  /// \returns the waits needed at the end of \p MBB, taking into account
  /// pre-header flushing (see \ref shouldFlushPreheader) if necessary. If \p
  /// MBB is in \p ForceDrain, all InstCounters will be drained.
  Waitcnt getWaitsAtEnd(const State &S, const MachineBasicBlock &MBB,
                        const DenseSet<const MachineBasicBlock *> &ForceDrain);

  /// Computes waits necessary before a certain point in a MBB.
  /// \param S the current State of a MBB.
  /// \param MI a MachineInstr, or nullptr to indicate the end of the MBB.
  /// \param Preceding Waits that precede \p MI
  /// \param ExtraWait Extra wait to take into account.
  /// \param[out] ApplyOnly If not null, set to the waits that must be applied
  /// to \p S but not emitted (see the X_CNT handling of VMEM accesses).
  /// \returns everything to wait for before \p MI; this also includes
  /// \ref getWaitsRequiredBy
  Waitcnt getWaitsBefore(const State &S, const MachineInstr *MI,
                         const PrecedingWaits &Preceding, Waitcnt ExtraWait,
                         Waitcnt *ApplyOnly = nullptr);

  /// Port of determineAsyncWait. \returns the wait of WAIT_ASYNCMARK(\p N)
  /// given \p S: wait for all but the \p N youngest remaining marks.
  /// \param[in,out] NumConsumed the number of oldest marks of \p S already
  /// consumed by earlier WAIT_ASYNCMARKs, which are not erased yet. Increased
  /// by the number of marks this one consumes.
  Waitcnt getAsyncMarkWait(const State &S, unsigned N,
                           unsigned &NumConsumed) const;

  /// Removes from \p Update the X_CNT and VM_VSRC waits implied by other waits
  /// of \p Check (which includes \p Update). All waits of \p Check are
  /// performed before the same instruction.
  void removeImpliedWaits(const State &S, const Waitcnt &Check,
                          Waitcnt &Update) const;

  /// \returns the X_CNT wait implied by the waits of \p W in \p S, or ~0u.
  unsigned getImpliedXcnt(const State &S, const Waitcnt &W) const;

  /// \returns the VM_VSRC wait implied by the waits of \p W in \p S, or ~0u.
  unsigned getImpliedVmVsrc(const State &S, const Waitcnt &W) const;

  /// Removes from \p Dep, the waits \p MI's dependencies require, the ones the
  /// hardware resolves for \p MI. Waits already in the code are not affected.
  /// \param[out] ApplyOnly If not null, set to the waits removed from \p Dep
  /// that must still be applied to the state.
  void removeWaitsResolvedByHardware(const MachineInstr &MI, Waitcnt &Dep,
                                     Waitcnt *ApplyOnly) const;

  /// \param S the current State of a MBB.
  /// \param MI a MachineInstr
  /// \returns the waits necessary to satisfy any dependency of \p MI on
  /// in-flight events.
  Waitcnt getWaitsRequiredBy(const State &S, const MachineInstr &MI);

  /// \returns a wait of 0 on every counter that must be empty before \p MI
  /// These are state-independent waits which are required by the ISA.
  Waitcnt getAlwaysRequiredWaitsBefore(const MachineInstr &MI) const;

  /// Adds to \p W the waits on the counter of \p IC that the instruction of
  /// \p Ops needs for its register (RAW, WAW, WAR) and memory dependencies.
  void addDependencyWaits(Waitcnt &W, const State &S,
                          const DependencyOperands &Ops,
                          const AMDGPUInstCounter &IC) const;

  /// Adds to \p W the waits on the counter of \p IC that \p MI needs for its
  /// memory dependencies (e.g. LDS access after an aliasing LDS DMA).
  void addMemDependencyWaits(Waitcnt &W, const State &S, const MachineInstr &MI,
                             const AMDGPUInstCounter &IC) const;

  /// \returns true if events pending on \p T may complete out of order, in
  /// which case only a wait for 0 guarantees anything.
  bool isOutOfOrder(const State &S, InstCounterType T) const;

  /// \returns \p W without the waits that can never block given \p S.
  Waitcnt removeNoOpWaits(const State &S, Waitcnt W) const;

  /// Simplifies the soft wait \p W in \p S. Must not be used at -O0.
  Waitcnt simplifySoftWait(const State &S, Waitcnt W) const;

  /// \returns \p W without its LOAD_CNT wait if, ignoring stores, only cache
  /// invalidates are pending on LOAD_CNT.
  Waitcnt removeVmemInvOnlyWait(const State &S, Waitcnt W) const;

  /// Applies the wait \p W to \p S. Non-zero waits on out-of-order counters
  /// are ignored. The only caller of EventTracker::drain.
  void applyWait(State &S, const Waitcnt &W);

  /// Removes from \p S the SCC writes of the S_BARRIER_SIGNAL_ISFIRST_IMM
  /// instructions on the same barrier as the S_BARRIER_WAIT \p MI, which waits
  /// for them to land (SIW:1483-1500).
  void clearBarrierSCCWrites(State &S, const MachineInstr &MI);

  /// Records the events of \p MI into \p S.
  void recordEvents(State &S, MachineInstr &MI);

  /// Models unknown stores left in flight by a caller or callee (T6).
  void setStateOnFunctionEntryOrReturn(State &S);

  /// \returns the waits forced right after \p MI (precise memory mode).
  Waitcnt getWaitsForcedAfter(const MachineInstr &MI) const;

  /// Flags for \ref getAllZeroWaitcnt. By default, it waits for 0 on every
  /// counter except STORE_CNT, X_CNT and ASYNC/TENSOR_CNT. These flags add
  /// them back.
  enum ZeroWaitFlags : unsigned {
    ZW_Default = 0,
    /// STORE_CNT (vscnt before gfx12).
    ZW_StoreCnt = 1 << 0,
    /// X_CNT (if applicable).
    ZW_XCnt = 1 << 1,
    /// ASYNC_CNT and TENSOR_CNT (if applicable).
    ZW_AsyncAndTensorCnt = 1 << 2,
    /// Every possible counter.
    ZW_ForceAll = ZW_StoreCnt | ZW_XCnt | ZW_AsyncAndTensorCnt,
  };

  /// \returns a wait of 0 on every counter the pass resolves dependencies on
  /// (except vscnt/STORE_CNT), including the expert counters in expert mode,
  /// plus the counters added by \p Flags (see \ref ZeroWaitFlags).
  Waitcnt getAllZeroWaitcnt(ZeroWaitFlags Flags = ZW_Default) const;

  /// \returns the wait at the start of a non-entry function, for the
  /// operations its caller left in flight (stores excluded).
  Waitcnt getEntryWait() const;

  /// Sets \p W[T] to 0 if anything is pending on \p T.
  void waitForAll(Waitcnt &W, const State &S, InstCounterType T);

  /// Adds to \p W the wait on \p T for the youngest persistent record whose
  /// MachineInstr matches \p Pred.
  /// See \ref EventTracker::findPersistentRecord.
  void
  waitForMatchingRecords(Waitcnt &W, const State &S, InstCounterType T,
                         function_ref<bool(const MachineInstr &)> Pred) const;

  /// Adds to \p W the wait on \p T for the youngest record matching \p Args,
  /// if any. \p Args are forwarded after \p T to
  /// \ref EventTracker::getWaitValueForYoungest.
  template <typename... QueryArgs>
  void waitForYoungest(Waitcnt &W, const State &S, InstCounterType T,
                       QueryArgs &&...Args) const {
    if (std::optional<unsigned> WaitValue =
            S.ET.getWaitValueForYoungest(T, std::forward<QueryArgs>(Args)...))
      W.add(T, waitFor(S, T, *WaitValue));
  }

  /// \returns true if, given \p S, a waitcnt N for \p T will have to become a
  /// conservative waitcnt 0 instead.
  bool willNeedWaitZero(const State &S, InstCounterType T) const;

#ifndef NDEBUG
  /// \returns true if \p W has a non-zero wait on a counter for which
  /// \ref willNeedWaitZero is true in \p S. applyWait ignores such a wait.
  bool hasPartialWaitOnZeroOnlyCounter(const State &S, const Waitcnt &W) const;
#endif

#ifdef EXPENSIVE_CHECKS
  /// Asserts that every dependency of \p MI is resolved in \p S, the state
  /// after applying \p W, the wait before \p MI.
  void checkDependenciesResolved(const State &S, const MachineInstr &MI,
                                 const Waitcnt &W);
#endif

  /// \returns the wait on \p T that guarantees completion of a record whose
  /// wait value is \p WaitValue: 0 if \p willNeedWaitZero returns true, else
  /// \p WaitValue capped at the counter limit - 1.
  unsigned waitFor(const State &S, InstCounterType T, unsigned WaitValue) const;

  /// \returns true if waits on \p T (LOAD_CNT or DS_CNT) must be 0 because a
  /// flat access that may hit both VMEM and LDS is pending, and the target
  /// does not decrement both counters in order.
  bool flatForcesZero(const State &S, InstCounterType T) const;

  MachineFunction &MF;
  AAResults *AA = nullptr;
  const GCNSubtarget &ST;
  const AMDGPUMachineFunctionInfo &MFI;
  const SIInstrInfo &TII;
  const SIRegisterInfo &TRI;
  const MachineRegisterInfo &MRI;
  ArrayRef<AMDGPUInstCounter> InstCounters;
  const IsaVersion IV;

  /// Counter that tracks SMEM_ACCESS (DS_CNT pre-gfx12, KM_CNT after).
  const AMDGPUInstCounter *SmemCounter = nullptr;

  WaitcntRPOInfo RPO;
  PassOptions Opts;
  WaitcntLoopPreheaderInfo LoopPreInfo;

  bool EntryBlocksNeedWaits = false;
  bool OptNone = false;
  bool IsExpertMode = false;
  bool IsTgSplit = false;
};

void AMDGPUNewInsertWaitcnts::solve(Solution &Sol) {
  // Shared by the trackers of every State, so it must outlive them. Local to
  // solve() since it caches MachineInstr pointers, which apply() may
  // invalidate.
  WaitcntEventTrackerContext ETCtx(ST, TII, TRI, MRI, IsExpertMode, IsTgSplit);
  // Most instructions have at most one record (one per counter they have events
  // on), so this rarely needs to grow.
  unsigned NumInstrs = 0;
  for (const MachineBasicBlock &MBB : MF)
    NumInstrs += MBB.size();
  ETCtx.reserve(NumInstrs);

  // Out state of each MBB, indexed by block number. Block numbers may have
  // holes, which stay empty.
  SmallVector<std::optional<State>, 0> OutStates(MF.getNumBlockIDs());
  for (const MachineBasicBlock &MBB : MF)
    OutStates[MBB.getNumber()].emplace(ETCtx, MBB, InstCounters);
  const auto OutState = [&](const MachineBasicBlock *MBB) -> State & {
    return *OutStates[MBB->getNumber()];
  };

  // MBBs marked for force draining. This means we'll ensure the output state of
  // the block is empty before moving on. This should ideally not be invoked
  // often, and provides an escape hatch to generate correct code no matter
  // what. The async marks are emptied too: once every async operation has
  // completed, no WAIT_ASYNCMARK needs a wait, whatever its operand.
  //
  // FIXME: The async marks can make the iteration budget run out:
  //  - A loop that pushes a mark per iteration without waiting on it grows the
  //    marks by one per visit until MaxMarks (16). Reaching the fixpoint takes
  //    up to 17 visits, above IterationLimitForRetreatingBlocks.
  //  - Likewise for a loop doing WAIT_ASYNCMARK(N), with N >= 15, before
  //    pushing its mark.
  // Such loops are force-drained at their latch (see
  // asyncmark-loop-budget.mir).
  //
  // TODO: Add a diagnostic when hitting a force drain?
  DenseSet<const MachineBasicBlock *> ForceDrain;

  // Only for retreating MBBs: Count how many times we changed the MBB so we can
  // put a hard cap on iteration.
  DenseMap<const MachineBasicBlock *, unsigned> RetreatingMBBChangeCount;

  unsigned Visits = 0;
  const unsigned TotalVisitBudget = Opts.GlobalLimit * RPO.getNumBlocks();
  bool WillForceDrain = false;

  // FIXME: Do we even want to support this?
  // Short-circuit if we are doing a single RPO pass.
  if (Opts.IterationLimitForRetreatingBlocks == 0) {
    auto Retreating = RPO.getRetreatingBlocks();
    ForceDrain.insert(Retreating.begin(),
                      Retreating.end()); // one RPO pass (A.4)
  }

  RPOWorklist WL(RPO);
  while (MachineBasicBlock *MBB = WL.pop()) {
    const bool IsRetreating = RPO.getRetreatingBlocks().contains(MBB);
    // The new state is built separately from the old out-state, which stays
    // in place until the end of the visit: MBB may be its own predecessor.
    State &Out = OutState(MBB);
    SmallVector<const State *, 4> Preds;
    for (const MachineBasicBlock *P : MBB->predecessors())
      Preds.push_back(&OutState(P));
    State New = State::join(ETCtx, *MBB, InstCounters, Preds);

    // The last visit always wins, so preemptively clear the solution.
    Solution::BasicBlockSolution &BS = Sol[*MBB];
    BS.clear();

    walkBlock(*MBB, New, ForceDrain, BS);

    // Only the sources of retreating edges are widened.
    NumCounterWidened += New.ET.finalize(IsRetreating ? &Out.ET : nullptr);
    const bool Changed = !(New == Out);
    Out = std::move(New);

    if (++Visits > TotalVisitBudget && !WillForceDrain) {
      // We exhausted our budget on this function, do the conservatively correct
      // thing. This should really not fire often and it may be worth emitting a
      // diagnostic when it happens.
      for (MachineBasicBlock *RetreatingMBB : RPO.getRetreatingBlocks()) {
        // Visit all retreating MBBs we haven't force-drained yet.
        if (!ForceDrain.contains(RetreatingMBB)) {
          ForceDrain.insert(RetreatingMBB);
          WL.push(RetreatingMBB);
        }
      }
      WillForceDrain = true;
    }

    // The out-state did not change: successors need no revisit.
    if (!Changed)
      continue;

    for (MachineBasicBlock *Succ : MBB->successors()) {
      WL.push(Succ);

      /// TODO: Check if this is worthwhile before implementing.
      // Nested reset (A.7): a forward edge into a loop header restarts the
      // counters of that loop's retreating sources.
      //
      // if (RPOIdx.at(MBB) < RPOIdx.at(Succ)) {
      //   for (MachineBasicBlock *Src : RetreatingInto.lookup(Succ)) {
      //     Changes[Src] = 0;
      //   }
      // }
    }

    // If this is a retreating block that isn't marked for force-draining, keep
    // track of how many times we passed over it. Once our budget runs out, mark
    // it for force draining and revisit it.
    if (IsRetreating && !ForceDrain.contains(MBB) &&
        ++RetreatingMBBChangeCount[MBB] >
            Opts.IterationLimitForRetreatingBlocks) {
      /// TODO: This should be rare as well, diagnose it.
      ForceDrain.insert(MBB);
      WL.push(MBB);
    }
  }

  /// TODO: Add correctness assertion for debug builds/EXPENSIVE_CHECKS.
}

struct PendingWaitAfter {
  Waitcnt W;
  bool AlwaysGDS = false; // came from an always-GDS instruction
};

AMDGPUNewInsertWaitcnts::PreheaderFlush
AMDGPUNewInsertWaitcnts::shouldFlushPreheader(const State &S,
                                              const MachineBasicBlock &MBB) {
  PreheaderFlush F;

  // Bail early if none of the flushable counters have any pending events.
  // NOTE: We could be a bit smarter here and check instead we have seen any
  //       records with at least one RU. Currently, hasPending returns true if
  //       the counter is indeterminate, but we only care about whether we can
  //       have any dependency on a RU. This is a fairly niche case so not
  //       worth worrying about so far.
  if (none_of(PreheaderFlush::FlushableCounters,
              [&](InstCounterType T) { return S.ET.hasPending(T); }))
    return F;

  const WaitcntLoopPreheaderInfo::Entry *L = LoopPreInfo.getPreheaderInfo(MBB);
  if (!L)
    return F;

  bool StoreOnlyLoop = !ST.hasVscnt() && L->HasVMemStore && !L->HasVMemLoad;
  bool LoadsUnused = L->HasVMemLoad && ST.hasVmemWriteVgprInOrder();
  bool VmCandidate =
      !L->LoadedValueUsedInLoop && (StoreOnlyLoop || LoadsUnused);
  if (!VmCandidate && !L->DSFlushCandidate)
    return F;

  // Look for vector units used in the loop with a VMEM load or a DS access
  // pending at the end of the preheader. A unit with both a VMEM load and a DS
  // access pending (e.g. FLAT, which records on both counters) counts as VMEM
  // only, as in SIW.
  const auto IsPending = [&](InstCounterType T, MCRegUnit RU) {
    /// FIXME: Add a `contains` or similar check so we can just check if any of
    /// these RUs are in use.
    return S.ET.getWaitValueForYoungest(T, RU).has_value();
  };
  bool HasVMemLoadedUnit = false;
  bool HasDSAccessedUnit = false;
  for (MCRegUnit RU : L->UsedVectorUnits) {
    if (IsPending(LOAD_CNT, RU) || IsPending(SAMPLE_CNT, RU) ||
        IsPending(BVH_CNT, RU))
      HasVMemLoadedUnit = true;
    else if (IsPending(DS_CNT, RU))
      HasDSAccessedUnit = true;
  }

  if (VmCandidate && HasVMemLoadedUnit)
    F.CountersToFlush.append({LOAD_CNT, SAMPLE_CNT, BVH_CNT});
  if (L->DSFlushCandidate && HasDSAccessedUnit)
    F.CountersToFlush.push_back(DS_CNT);
  return F;
}

Waitcnt AMDGPUNewInsertWaitcnts::getWaitsAtEnd(
    const State &S, const MachineBasicBlock &MBB,
    const DenseSet<const MachineBasicBlock *> &ForceDrain) {
  Waitcnt W;

  if (ForceDrain.contains(&MBB)) {
    // ForceDrain is one of the guards that ensure we reach a fixpoint: the
    // out-state of this block must not depend on its in-state.
    W = removeNoOpWaits(S, getAllZeroWaitcnt(ZW_ForceAll));
  }

  // FIXME?: Recomputed every visit; is that fine or can we do better?
  for (InstCounterType T : shouldFlushPreheader(S, MBB).CountersToFlush)
    waitForAll(W, S, T);

  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::getWaitsBefore(const State &S,
                                                const MachineInstr *MI,
                                                const PrecedingWaits &Preceding,
                                                Waitcnt ExtraWait,
                                                Waitcnt *ApplyOnly) {
  // The waits are kept in two parts until the end:
  //  - Kept: hard waits already in the code, and soft ones at -O0 (SIW:1677).
  //    Never simplified.
  //  - Rest: soft waits already in the code, ExtraWait, and the waits MI's
  //    dependencies require.
  Waitcnt Kept = Preceding.CombinedWaits;
  Waitcnt Rest = ExtraWait;

  Waitcnt LocalApplyOnly;
  if (!ApplyOnly)
    ApplyOnly = &LocalApplyOnly;

  Waitcnt Dep;
  if (MI) {
    Dep = getWaitsRequiredBy(S, *MI);
    removeWaitsResolvedByHardware(*MI, Dep, ApplyOnly);
  }

  // The waits in ApplyOnly are applied to the state even though they are not
  // emitted, so soft waits they cover are redundant. This matches the legacy
  // SIInsertWaitcnts, which applies them before simplifying the soft waits
  // already in the code. See the FIXME in removeWaitsResolvedByHardware.
  const unsigned ApplyOnlyXcnt = ApplyOnly->get(X_CNT);
  for (const Waitcnt &Soft : Preceding.SoftWaits) {
    if (OptNone) {
      Kept = Kept.combined(Soft);
      continue;
    }
    Waitcnt Simplified = simplifySoftWait(S, Soft);
    if (ApplyOnlyXcnt != ~0u && Simplified.get(X_CNT) != ~0u &&
        Simplified.get(X_CNT) >= ApplyOnlyXcnt)
      Simplified.clear(X_CNT);
    Rest = Rest.combined(Simplified);
  }

  if (Preceding.SeenLDSDirectWait) {
    // LDS DMA writes are persistent (see
    // WaitcntEventTrackerContext::recordNeedsIdentity).
    waitForMatchingRecords(Rest, S, LOAD_CNT, [&](const MachineInstr &P) {
      return TII.isNonAsyncLdsDmaWrite(P);
    });
  }

  // A partial wait on a counter that needs a wait for 0 would be skipped by
  // applyWait, leaving the dependency in flight. Waits already in the code
  // (Preceding) are exempt: they come from the input and are not relied upon.
  assert(!hasPartialWaitOnZeroOnlyCounter(S, Dep.combined(ExtraWait)) &&
         "partial wait on a counter that needs a wait for 0");

  Rest = Rest.combined(Dep);
  removeImpliedWaits(S, Kept.combined(Rest), Rest);
  return Kept.combined(Rest);
}

Waitcnt AMDGPUNewInsertWaitcnts::getAsyncMarkWait(const State &S, unsigned N,
                                                  unsigned &NumConsumed) const {
  // Marks are consumed from the front.
  const ArrayRef<AsyncMark> Marks = S.Async.getMarks().drop_front(NumConsumed);

  // Older marks may have been dropped at a join: make sure that a wait is
  // still generated (SIW:1382-1389).
  if (Marks.size() == AsyncMarkState::MaxMarks)
    N = std::min(N, AsyncMarkState::MaxMarks - 1);
  if (Marks.size() <= N)
    return {};

  Waitcnt W;
  const AsyncMark &Mark = Marks[Marks.size() - N - 1];
  for (InstCounterType T : AsyncMark::Counters) {
    if (std::optional<unsigned> WaitValue = Mark.getWaitValue(T, S.ET))
      W.add(T, waitFor(S, T, *WaitValue));
  }
  NumConsumed += Marks.size() - N;
  return W;
}

void AMDGPUNewInsertWaitcnts::removeWaitsResolvedByHardware(
    const MachineInstr &MI, Waitcnt &Dep, Waitcnt *ApplyOnly) const {
  // In expert scheduling mode, the hardware handles VALU->VGPR->VALU hazards:
  // a VALU doesn't need to wait on VA_VDST (SIW:2569-2576).
  if (SIInstrInfo::isVALU(MI, /*AllowLDSDMA=*/false)) {
    Dep.clear(VA_VDST_RD);
    Dep.clear(VA_VDST_WR);
  }

  // VMEM address translations happen in order, so a VMEM access doesn't need
  // to wait on X_CNT for its own dependencies: its translation, and thus its
  // register writes, come after those of every older VMEM. The wait is still
  // applied to the state, like in the legacy SIInsertWaitcnts.
  //
  // FIXME: Applying the wait to the state may be unsafe and must be
  // reevaluated. It covers MI's own WAR, but not a later def of an older
  // VMEM's address register: that translation may still be in flight. The
  // applied wait also makes soft X_CNT waits before MI (e.g. from the memory
  // legalizer) look redundant, so they are dropped (see getWaitsBefore). The
  // legacy SIInsertWaitcnts is potentially unsafe here as well, but we aim for
  // parity with it for now.
  if (Dep.get(X_CNT) != ~0u && isVmemAccess(TII, MI)) {
    if (ApplyOnly)
      ApplyOnly->set(X_CNT, Dep.get(X_CNT));
    Dep.clear(X_CNT);
  }
}

void AMDGPUNewInsertWaitcnts::removeImpliedWaits(const State &S,
                                                 const Waitcnt &Check,
                                                 Waitcnt &Update) const {
  unsigned XCnt = Update.get(X_CNT);
  if (XCnt != ~0u && XCnt >= getImpliedXcnt(S, Check))
    Update.clear(X_CNT);

  unsigned VmVsrc = Update.get(VM_VSRC);
  if (VmVsrc != ~0u && VmVsrc >= getImpliedVmVsrc(S, Check))
    Update.clear(VM_VSRC);
}

unsigned AMDGPUNewInsertWaitcnts::getImpliedVmVsrc(const State &S,
                                                   const Waitcnt &W) const {
  static constexpr InstCounterType VmemCounters[] = {
      LOAD_CNT, STORE_CNT, SAMPLE_CNT, BVH_CNT, DS_CNT, ASYNC_CNT};

  if (!IsExpertMode)
    return ~0u;

  SmallVector<InstCounterType, 16> Vmem, PendingVmem;
  for (const AMDGPUInstCounter &IC : InstCounters) {
    const InstCounterType T = IC.getType();
    if (!is_contained(VmemCounters, T))
      continue;
    Vmem.push_back(T);
    if (S.ET.hasPending(T))
      PendingVmem.push_back(T);
  }
  // Events pending on two counters can't both be implied by one of them.
  if (PendingVmem.size() > 1)
    return ~0u;

  unsigned Implied = ~0u;
  for (InstCounterType T : PendingVmem.empty() ? Vmem : PendingVmem) {
    const unsigned Val = W.get(T);
    if (Val == 0 || !isOutOfOrder(S, T))
      Implied = std::min(Implied, Val);
  }
  return Implied;
}

unsigned AMDGPUNewInsertWaitcnts::getImpliedXcnt(const State &S,
                                                 const Waitcnt &W) const {
  if (!ST.hasWaitXcnt())
    return ~0u;

  // X_CNT never has both groups pending (see walkBlock), so the group below is
  // the only one pending.
  const HWEvents XcntEvents = S.ET.getPendingEvents(X_CNT);

  // SMEM can complete out of order, so only a KM_CNT wait for 0 implies that
  // every SMEM translation has completed.
  if (W.get(KM_CNT) == 0 && XcntEvents.contains(HWEvents::SMEM_GROUP))
    return 0;

  // With only VMEM loads pending, X_CNT is decremented no later than LOAD_CNT.
  // Stores are not waited for, so they prevent this.
  if (XcntEvents.contains(HWEvents::VMEM_GROUP) && !S.ET.hasPending(STORE_CNT))
    return W.get(LOAD_CNT);

  return ~0u;
}

Waitcnt AMDGPUNewInsertWaitcnts::getWaitsRequiredBy(const State &S,
                                                    const MachineInstr &MI) {
  static constexpr HWEvents ExpCntDrainEvents =
      HWEvents::EXP_GPR_LOCK | HWEvents::EXP_PARAM_ACCESS |
      HWEvents::EXP_POS_ACCESS | HWEvents::GDS_GPR_LOCK;

  Waitcnt W;

  assert(SmemCounter && "no counter tracks SMEM");
  InstCounterType SmemT = SmemCounter->getType();

  // Calls: the callee's entry waits for everything for us, so we only need to
  // wait on a SMEM write if it touches the call addr or dst.
  if (MI.isCall()) {
    if (S.ET.getPendingEvents(SmemT).contains(HWEvents::SMEM_ACCESS)) {
      SmallVector<MCRegUnit, 8> CallUnits;
      getCallAddrRegUnits(TII, TRI, MI, CallUnits);
      // An empty set of register units would match every SMEM record.
      if (!CallUnits.empty())
        waitForYoungest(W, S, SmemT, CallUnits,
                        SingleHWEvent::encode(HWEvents::SMEM_ACCESS));
    }
    return W;
  }

  // Don't check the operands of S_ENDGPM, they only mark liveness and don't
  // require any waits.
  const bool CheckOperands = !isEndPgm(MI);

  // The operands of MI that may carry a dependency, collected once for every
  // counter, and only if a counter has pending events.
  std::optional<DependencyOperands> Ops;
  for (const AMDGPUInstCounter &IC : InstCounters) {
    const InstCounterType T = IC.getType();
    if (!CheckOperands || S.ET.getPendingEvents(T).none())
      continue;

    if (!Ops)
      Ops.emplace(MI, ST, IsExpertMode, IsTgSplit);
    addDependencyWaits(W, S, *Ops, IC);
  }

  // Counters that must be empty before MI, simplified like any other wait,
  // even at -O0. At a return, a LOAD_CNT wait that only drains cache
  // invalidates is dropped too (see removeVmemInvOnlyWait).
  //
  // Without vscnt, a LOAD_CNT that is indeterminate with no tracked events
  // only has the untracked stores of the caller or a callee in flight. A
  // return may leave stores in flight, so that wait is dropped too.
  Waitcnt Empty = removeNoOpWaits(S, getAlwaysRequiredWaitsBefore(MI));
  if (isFunctionReturn(MI)) {
    Empty = removeVmemInvOnlyWait(S, Empty);
    if (!ST.hasVscnt() && S.ET.getPendingEvents(LOAD_CNT).none())
      Empty.clear(LOAD_CNT);
  }
  W = W.combined(Empty);

  // On EXEC write, we must drain pending exports and resource locks.
  if (MI.modifiesRegister(AMDGPU::EXEC, &TRI)) {
    if (S.ET.getPendingEvents(EXP_CNT) & ExpCntDrainEvents)
      W.add(EXP_CNT, 0);
  }

  // Always-GDS: wait for a pending GDS operation. Instructions that are
  // isAlwaysGDS or have the gds modifier set are the only ones with
  // GDS_ACCESS (see getEventsFor), the only GDS event of DS_CNT (GDS_GPR_LOCK
  // is on EXP_CNT).
  if (TII.isAlwaysGDS(MI.getOpcode()) &&
      S.ET.getPendingEvents(DS_CNT).contains(HWEvents::GDS_ACCESS)) {
    waitForYoungest(W, S, DS_CNT, ArrayRef<MCRegUnit>(),
                    SingleHWEvent::encode(HWEvents::GDS_ACCESS));
  }

  // VCCZ bug: a VCCZ-reading branch needs to wait for pending SMEM.
  if (SIInstrInfo::isCBranchVCCZRead(MI) && ST.hasReadVCCZBug()) {
    // SMEM is always out of order, so just insert the right wait directly.
    if (S.ET.getPendingEvents(SmemT).contains(HWEvents::SMEM_ACCESS)) {
      assert(willNeedWaitZero(S, SmemT));
      W.add(SmemT, 0);
    }
  }

  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::getAlwaysRequiredWaitsBefore(
    const MachineInstr &MI) const {
  // Port of the forced waits in generateWaitcntInstBefore (SIW:2318-2366,
  // 2553-2556). Returns a 0 for every counter that must be drained before MI.
  // Everything but stores must be resolved at return: the caller assumes so
  // after the call (see recordEvents).
  if (isFunctionReturn(MI))
    return getAllZeroWaitcnt();

  Waitcnt W;
  switch (MI.getOpcode()) {
  case AMDGPU::BUFFER_WBINVL1:
  case AMDGPU::BUFFER_WBINVL1_SC:
  case AMDGPU::BUFFER_WBINVL1_VOL:
  case AMDGPU::BUFFER_GL0_INV:
  case AMDGPU::BUFFER_GL1_INV:
    // FIXME (from the old pass): should already be handled by the memory
    // legalizer.
    W.set(LOAD_CNT, 0);
    break;
  case AMDGPU::S_SENDMSG:
  case AMDGPU::S_SENDMSGHALT:
    // Resolve vm waits before gs-done.
    if (ST.hasLegacyGeometry() &&
        (MI.getOperand(0).getImm() & SendMsg::ID_MASK_PreGFX11_) ==
            SendMsg::ID_GS_DONE_PreGFX11)
      W.set(LOAD_CNT, 0);
    break;
  case AMDGPU::S_BARRIER:
    // Without auto-waitcnt or back-off, the barrier must not have any memory
    // operation outstanding.
    if (!ST.hasAutoWaitcntBeforeBarrier() && !ST.hasBackOffBarrier())
      W = getAllZeroWaitcnt(ZW_StoreCnt);
    break;
  default:
    break;
  }

  return W;
}

void AMDGPUNewInsertWaitcnts::addDependencyWaits(
    Waitcnt &W, const State &S, const DependencyOperands &Ops,
    const AMDGPUInstCounter &IC) const {
  const MachineInstr &MI = Ops.getInstr();
  const InstCounterType T = IC.getType();
  const HWEvents Pending = S.ET.getPendingEvents(T);

  // Each query below can only make W[T] stricter, so the order of the queries
  // does not matter. A query on several register units waits for the youngest
  // record that has any of them, so the units may come in any order and may
  // repeat: they are not sorted nor uniqued.

  // Units checked against every record, gathered to query the tracker once.
  SmallVector<MCRegUnit, 16> AlwaysUnits;
  for (const DependencyOperands::Operand &Op : Ops.operands()) {
    const OperandCheck Check = Ops.getCheck(Op, IC);
    if (Check == OperandCheck::None)
      continue;

    const MCRegister CheckReg = Ops.getRegToCheck(Op, IC);
    if (!CheckReg.isValid())
      continue;
    assert((CheckReg != AMDGPU::SCC || Check == OperandCheck::Always) &&
           "SCC is only checked against every record");

    switch (Check) {
    case OperandCheck::Always:
      append_range(AlwaysUnits, TRI.regunits(CheckReg));
      break;
    case OperandCheck::UnlessInOrderWrite: {
      // Whether the writes are in order depends on the kind of the record:
      // query each kind that is not in order with MI.
      const SmallVector<MCRegUnit, 8> Units(TRI.regunits(CheckReg));
      for (HWEvents Kind : Pending) {
        if (!isInOrderVGPRWrite(ST, MI, Kind))
          waitForYoungest(W, S, T, Units, SingleHWEvent::encode(Kind));
      }
      break;
    }
    case OperandCheck::LDSDirOnly:
      // Only EXP_LDS_ACCESS records conflict.
      if (Pending.contains(HWEvents::EXP_LDS_ACCESS)) {
        const SmallVector<MCRegUnit, 8> Units(TRI.regunits(CheckReg));
        waitForYoungest(W, S, T, Units,
                        SingleHWEvent::encode(HWEvents::EXP_LDS_ACCESS));
      }
      break;
    case OperandCheck::None:
      llvm_unreachable("handled above");
    }
  }
  // An empty set of register units would be a query on every record.
  if (!AlwaysUnits.empty())
    waitForYoungest(W, S, T, AlwaysUnits);

  addMemDependencyWaits(W, S, MI, IC);
}

void AMDGPUNewInsertWaitcnts::addMemDependencyWaits(
    Waitcnt &W, const State &S, const MachineInstr &MI,
    const AMDGPUInstCounter &IC) const {
  // Only LDS DMA writes and SMEM loads can be memory dependencies, and they are
  // persistent (see WaitcntEventTrackerContext::recordNeedsIdentity), so their
  // records can be iterated. The cheap checks on MI (mayDependOnLDSDMA,
  // mayDependOnSMEMLoad) avoid walking the records when they clearly can't
  // match.
  //
  // The checks are restricted to the counter of the dependency: LDS DMA writes
  // and SMEM loads may also be recorded on other counters (e.g. X_CNT), which
  // must not wait for them.
  const InstCounterType T = IC.getType();
  assert(!(T == LOAD_CNT && IC.getEvents().contains(HWEvents::SMEM_ACCESS)) &&
         "both memory dependencies on the same counter");

  // LDS DMA → LDS access (SIW:2437-2463). Back-to-back LDS DMAs don't wait
  // for each other.
  //
  // Deviations from the old pass:
  //  - The old pass only tracks LDS DMA stores that have alias scope info in
  //    LDSDMAStores. When MI has alias info, an unscoped LDS DMA is never
  //    checked, which looks like a missed wait [code, not reproduced]. Here
  //    every pending LDS DMA is checked with AA.
  //  - The old pass also waits on EXP_CNT for LDS DMA before an LDS store,
  //    but no LDS DMA slot ever gets an EXP_CNT score (the slot bookkeeping
  //    is only in the non-EXP branch of updateByEvent), so it is dead code
  //    and not ported.
  if (T == LOAD_CNT && mayDependOnLDSDMA(MI)) {
    waitForMatchingRecords(W, S, T, [&](const MachineInstr &P) {
      return TII.isNonAsyncLdsDmaWrite(P) &&
             mayAccessLDSWrittenByDMA(AA, MI, P);
    });
  }

  // SMEM load → store to the same address: WAR (SIW:2428-2435).
  //
  // Deviation from the old pass: it keeps a function-wide, visit-order
  // dependent map of loaded addresses (SLoadAddresses) and forces a wait
  // whenever the address matches, even if the load has completed. Here only
  // pending loads match. The wait still goes to 0, since SMEM is out of order.
  if (IC.getEvents().contains(HWEvents::SMEM_ACCESS) &&
      mayDependOnSMEMLoad(MI)) {
    waitForMatchingRecords(W, S, T, [&](const MachineInstr &P) {
      return TII.isSMRD(P) && mayStoreToLoadedAddress(MI, P);
    });
  }
}

bool AMDGPUNewInsertWaitcnts::isOutOfOrder(const State &S,
                                           InstCounterType T) const {
  static constexpr HWEvents ExtendedImageEvents =
      HWEvents::VMEM_SAMPLER_READ_ACCESS |
      HWEvents::VMEM_SAMPLER_PSA_READ_ACCESS | HWEvents::VMEM_BVH_READ_ACCESS;

  // Port of counterOutOfOrder (SIW:1568-1605). The pending events of T are the
  // kinds of the records in T's timeline.
  HWEvents Events = S.ET.getPendingEvents(T);

  // Scalar memory reads can always complete out of order. ET only records
  // SMEM_ACCESS on the SMEM counter (DS_CNT pre-gfx12, KM_CNT after), which
  // replaces the old `T == SmemAccessCounter` check.
  if (Events.contains(HWEvents::SMEM_ACCESS) ||
      (T == X_CNT && Events.contains(HWEvents::SMEM_GROUP)))
    return true;

  // Without vscnt, LOAD_CNT also counts stores, and all of these events
  // complete in order with respect to each other. We also assume that all
  // indeterminate events are older than every tracked events, so this
  // means we do not need to force waitcnt 0 in such cases.
  if (T == LOAD_CNT && !ST.hasVscnt())
    return false;

  if (S.ET.isIndeterminate(T))
    return true;

  if (T == LOAD_CNT) {
    // Reads through generic FLAT instructions are equivalent to
    // VMEM_READ_ACCESS.
    if (Events.contains(HWEvents::FLAT_VMEM_READ_ACCESS)) {
      Events -= HWEvents::FLAT_VMEM_READ_ACCESS;
      Events |= HWEvents::VMEM_READ_ACCESS;
    }

    // Without extended counters, sampler/BVH reads are equivalent to
    // VMEM_READ_ACCESS.
    if (!ST.hasExtendedWaitCounts() && (Events & ExtendedImageEvents).any()) {
      Events -= ExtendedImageEvents;
      Events |= HWEvents::VMEM_READ_ACCESS;
    }

    // GLOBAL_INV/BUFFER_INV complete in order with VMEM_READ_ACCESS.
    Events -= HWEvents::VMEM_INV_ACCESS;
  }

  // The LDS side of a FLAT that may access VMEM and LDS is equivalent to
  // LDS_ACCESS. Waits for such FLATs are forced to 0 separately (see
  // flatForcesZero).
  if (T == DS_CNT && Events.contains(HWEvents::FLAT_MIXED_LDS_ACCESS)) {
    Events -= HWEvents::FLAT_MIXED_LDS_ACCESS;
    Events |= HWEvents::LDS_ACCESS;
  }

  return Events.size() > 1;
}

Waitcnt AMDGPUNewInsertWaitcnts::removeNoOpWaits(const State &S,
                                                 Waitcnt W) const {
  // At most count(T) events are in flight on every path, so a wait for
  // N >= count(T) can never block.
  //
  // X_CNT and VM_VSRC have extra rules, see removeImpliedWaits.
  for (const AMDGPUInstCounter &IC : InstCounters) {
    InstCounterType T = IC.getType();
    unsigned Val = W.get(T);
    // An indeterminate counter has events we don't track, so its count is
    // not an upper bound (e.g. counters with an unknown limit can't be
    // widened).
    if (Val != ~0u && Val >= S.ET.count(T) && !S.ET.isIndeterminate(T))
      W.set(T, ~0u);
  }

  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::simplifySoftWait(const State &S,
                                                  Waitcnt W) const {
  assert(!OptNone && "soft waits are kept as-is at -O0");
  W = removeNoOpWaits(S, W);
  // On GFX12+, we must preserve the waits after cache inv/wbs for correctness.
  if (!ST.hasExtendedWaitCounts())
    W = removeVmemInvOnlyWait(S, W);
  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::removeVmemInvOnlyWait(const State &S,
                                                       Waitcnt W) const {
  static constexpr HWEvents VmemStoreEvents =
      HWEvents::VMEM_WRITE_ACCESS | HWEvents::SCRATCH_WRITE_ACCESS |
      HWEvents::FLAT_MIXED_VMEM_WRITE_ACCESS;

  // GLOBAL_INV/BUFFER_INV increment LOAD_CNT but write no VGPRs, so a wait
  // that only drains them can be dropped. On targets without vscnt, stores are
  // also counted on LOAD_CNT; they are ignored here, like in the old pass.
  //
  // At a return, ignoring stores is safe: callers already assume a callee may
  // leave stores in flight (see setStateOnFunctionEntryOrReturn).
  //
  // FIXME: Unproven theory, no repro yet: elsewhere, ignoring stores may drop
  // a wait they need, e.g.
  // `buffer_inv; global_store; <soft vmcnt(0) from a release fence>`. If this
  // turns out to be real, not ignoring stores would be the conservative fix.
  //
  // Deviation from the old pass: it only clears pending events on a wait for
  // 0, so after a partial wait the drained loads still count as pending and
  // keep the wait. Here, a partial wait drains loads precisely, so the wait is
  // dropped more often, e.g. a return after `vmcnt(1)` with only a
  // `buffer_inv` and a scratch store left in flight.
  if ((S.ET.getPendingEvents(LOAD_CNT) - VmemStoreEvents) ==
      HWEvents::VMEM_INV_ACCESS)
    W.set(LOAD_CNT, ~0u);

  return W;
}

void AMDGPUNewInsertWaitcnts::applyWait(State &S, const Waitcnt &WaitIn) {
  const Waitcnt W = IsExpertMode ? mergeVaVdst(WaitIn) : WaitIn;

  // The waits that were actually performed.
  Waitcnt Applied;
  for (const AMDGPUInstCounter &IC : InstCounters) {
    InstCounterType T = IC.getType();
    unsigned Val = W.get(T);
    if (Val == ~0u)
      continue;
    if (Val != 0 && isOutOfOrder(S, T))
      continue;
    S.ET.drain(T, Val);
    Applied.set(T, Val);
  }

  // Waits on other counters may also complete address translations. Checked
  // after the drains: completed stores have completed their translations too.
  if (unsigned Xcnt = getImpliedXcnt(S, Applied); Xcnt != ~0u)
    S.ET.drain(X_CNT, Xcnt);
}

void AMDGPUNewInsertWaitcnts::clearBarrierSCCWrites(State &S,
                                                    const MachineInstr &MI) {
  assert(MI.getOpcode() == AMDGPU::S_BARRIER_WAIT);
  if (!S.ET.getPendingEvents(KM_CNT).contains(HWEvents::SCC_WRITE))
    return;

  // Deviation from the old pass: it only tracks the last SCC write. Here, every
  // matching SCC write is removed.
  const int64_t BarrierId = MI.getOperand(0).getImm();
  // Barrier signals that write SCC are persistent (see
  // WaitcntEventTrackerContext::recordNeedsIdentity), so drainIf sees them.
  S.ET.drainIf(KM_CNT, [&](const EventTracker::EventInfo &R) {
    if (HWEvents(R.Kind) != HWEvents::SCC_WRITE)
      return false;
    const MachineInstr &P = *R.MI;
    return P.getOpcode() == AMDGPU::S_BARRIER_SIGNAL_ISFIRST_IMM &&
           P.getOperand(0).getImm() == BarrierId;
  });

  // drainIf leaves the count alone. If nothing is left, KM_CNT is empty, like
  // in the old pass when the SCC write was the only pending KM_CNT event. This
  // relies on no KM_CNT event being untracked: barrier signals that write SCC
  // are never compacted away (see
  // WaitcntEventTrackerContext::recordNeedsIdentity), and an older record of
  // any other kind is only compacted away while a younger non-persistent one
  // of the same kind remains (see EventTracker::finalize).
  if (!S.ET.hasPending(KM_CNT))
    S.ET.drain(KM_CNT, 0);
}

void AMDGPUNewInsertWaitcnts::recordEvents(State &S, MachineInstr &MI) {
  // Instructions that implicitly drain X_CNT, after MI's own events are
  // recorded (SIW:2749-2752).
  const bool DrainsXcnt =
      ST.hasWaitXcnt() && ST.isXNACKEnabled() && SIInstrInfo::isXcntDrain(MI);

  if (MI.isCall()) {
    // State-only drain, no wait emitted: the callee's entry S_WAITCNT 0 covers
    // every counter except STORE. The callee may leave stores in flight
    // (SIW:2758-2761).
    applyWait(S, getAllZeroWaitcnt());
    setStateOnFunctionEntryOrReturn(S); // T6
    if (DrainsXcnt)
      S.ET.drain(X_CNT, 0);
    return;
  }

  const HWEvents Events = getEventsFor(MI, ST, IsExpertMode, IsTgSplit);
  [[maybe_unused]] HWEvents RecordedEvents;
  for (const AMDGPUInstCounter &IC : InstCounters) {
    // FIXME: Can the condition below ever be false?
    const HWEvents CounterEvents = Events & IC.getEvents();
    if (!CounterEvents.any())
      continue;
    // The EventTracker merges records by MachineInstr only, so MI can have at
    // most one event per counter (see WaitcntEventTrackerContext::compute).
    assert(CounterEvents.size() == 1 &&
           "MI has several events on the same counter");
    RecordedEvents |= CounterEvents;

    const InstCounterType T = IC.getType();
    // The hardware inserts an implicit xcnt wait between interleaved SMEM and
    // VMEM groups, so address translations of both are never outstanding at
    // the same time (SIW:966-977).
    if (T == X_CNT && (S.ET.getPendingEvents(X_CNT) - CounterEvents).any())
      S.ET.drain(X_CNT, 0);

    const EventTrackerCheckpoint CP = S.ET.record(T, MI);
    if (shouldUpdateAsyncMark(TII, MI, T))
      S.Async.recordAsync(CP);
  }
  assert(RecordedEvents == Events && "event has no counter");

  // For in-order counters, drain any records above the cap.
  for (const AMDGPUInstCounter &IC : InstCounters) {
    InstCounterType T = IC.getType();
    // FIXME: Settle this.
    //        For now, to match the output of the old pass, only drain capped
    //        records for EXP_CNT. This is technically doable for every counter
    //        (except maybe X_CNT and expert scheduling counters which I have
    //        not verified yet), but adds a big delta which is noisy.
    if (T != EXP_CNT)
      continue;

    if (!isOutOfOrder(S, T))
      S.ET.drainCappedRecords(T);
    break;
  }

  // The waitexp operand of VINTERP is an implicit EXP_CNT wait (SIW:2744-2746).
  // WaitcntRewriter may lower it to fold the wait decided before MI, which
  // applyWait has already modelled.
  if (TII.isVINTERP(MI)) {
    Waitcnt WaitExp;
    WaitExp.set(EXP_CNT,
                TII.getNamedOperand(MI, AMDGPU::OpName::waitexp)->getImm());
    applyWait(S, WaitExp);
  }

  if (DrainsXcnt)
    S.ET.drain(X_CNT, 0);

  if (MI.getOpcode() == AMDGPU::ASYNCMARK)
    S.Async.pushMark();
}

void AMDGPUNewInsertWaitcnts::setStateOnFunctionEntryOrReturn(State &S) {
  // A caller (at function entry) or a callee (after a call) may leave stores in
  // flight that we don't track.
  // FIXME: I think we should have a system like SmemCounter for STORE_CNT here.
  S.ET.markIndeterminate(ST.hasVscnt() ? STORE_CNT : LOAD_CNT);
}

Waitcnt
AMDGPUNewInsertWaitcnts::getWaitsForcedAfter(const MachineInstr &MI) const {
  Waitcnt W;
  // When precise memory is used, do a waitcnt zero after every load/store.
  if (ST.isPreciseMemoryEnabled() && MI.mayLoadOrStore()) {
    bool IncludeStores = MI.mayStore() && !SIInstrInfo::isAtomicRet(MI);
    W = getAllZeroWaitcnt(IncludeStores ? ZW_StoreCnt : ZW_Default);
  } else if (TII.isAlwaysGDS(MI.getOpcode())) {
    W.set(DS_CNT, 0);
  }
  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::getEntryWait() const {
  // FIXME: Should we even use `getAllZeroWaitcnt` at this point if
  // we clear all of these? Maybe this should be its own function.
  Waitcnt W = getAllZeroWaitcnt();
  if (!ST.hasExtendedWaitCounts())
    return W;

  if (!ST.hasImageInsts()) {
    W.clear(EXP_CNT);
    W.clear(SAMPLE_CNT);
    W.clear(BVH_CNT);
  }

  if (!ST.hasAnyBVHInsts())
    W.clear(BVH_CNT);

  W.clear(VA_VDST_RD);
  W.clear(VA_VDST_WR);
  W.clear(VM_VSRC);
  return W;
}

Waitcnt AMDGPUNewInsertWaitcnts::getAllZeroWaitcnt(ZeroWaitFlags Flags) const {
  const auto ZeroIf = [&](ZeroWaitFlags Flag) -> unsigned {
    return (Flags & Flag) ? 0 : ~0u;
  };

  if (!ST.hasExtendedWaitCounts())
    return Waitcnt(0, 0, 0, ST.hasVscnt() ? ZeroIf(ZW_StoreCnt) : ~0u);

  const unsigned AsyncAndTensor = ZeroIf(ZW_AsyncAndTensorCnt);
  const unsigned Expert = IsExpertMode ? 0 : ~0u;
  return Waitcnt(0, 0, 0, ZeroIf(ZW_StoreCnt), 0, 0, 0, ZeroIf(ZW_XCnt),
                 AsyncAndTensor, AsyncAndTensor, Expert, Expert, Expert);
}

void AMDGPUNewInsertWaitcnts::waitForAll(Waitcnt &W, const State &S,
                                         InstCounterType T) {
  if (S.ET.count(T) > 0)
    W.set(T, 0);
}

void AMDGPUNewInsertWaitcnts::waitForMatchingRecords(
    Waitcnt &W, const State &S, InstCounterType T,
    function_ref<bool(const MachineInstr &)> Pred) const {
  const unsigned CurWait = W.get(T);
  if (CurWait == 0)
    return; // nothing we do here can tighten the wait.

  // Records are visited youngest first, so the first match has the minimum
  // wait value, i.e. the strongest wait any match would need: stop there.
  const bool WillNeedWaitZero = willNeedWaitZero(S, T);
  std::optional<uint32_t> Found;
  S.ET.findPersistentRecord(
      T, [&](const EventTracker::EventInfo &R, uint32_t WaitValue) {
        // Stop the visit if nothing we do here can tighten the wait.
        if (WaitValue >= CurWait && !WillNeedWaitZero)
          return true;
        if (!Pred(*R.MI))
          return false;
        Found = WaitValue;
        return true;
      });
  if (Found)
    W.add(T, waitFor(S, T, *Found));
}

bool AMDGPUNewInsertWaitcnts::flatForcesZero(const State &S,
                                             InstCounterType T) const {
  // A pending FLAT that may access both VMEM and LDS can decrement either
  // counter early, so waits on LOAD_CNT and DS_CNT must go to 0.
  if ((T != LOAD_CNT && T != DS_CNT) || ST.hasFlatLgkmVMemCountInOrder())
    return false;

  // FIXME?: We could gain some precision by not checking records that will be
  // drained by the current waitcnt (if we had access to that).
  static constexpr HWEvents MixedFlatEvents =
      HWEvents::FLAT_MIXED_VMEM_READ_ACCESS |
      HWEvents::FLAT_MIXED_VMEM_WRITE_ACCESS | HWEvents::FLAT_MIXED_LDS_ACCESS;
  return ((S.ET.getPendingEvents(LOAD_CNT) | S.ET.getPendingEvents(DS_CNT)) &
          MixedFlatEvents)
      .any();
}

bool AMDGPUNewInsertWaitcnts::willNeedWaitZero(const State &S,
                                               InstCounterType T) const {
  return isOutOfOrder(S, T) || flatForcesZero(S, T);
}

#ifndef NDEBUG
bool AMDGPUNewInsertWaitcnts::hasPartialWaitOnZeroOnlyCounter(
    const State &S, const Waitcnt &W) const {
  return any_of(InstCounters, [&](const AMDGPUInstCounter &IC) {
    const InstCounterType T = IC.getType();
    const unsigned V = W.get(T);
    return V != 0 && V != ~0u && willNeedWaitZero(S, T);
  });
}
#endif

#ifdef EXPENSIVE_CHECKS
void AMDGPUNewInsertWaitcnts::checkDependenciesResolved(const State &S,
                                                        const MachineInstr &MI,
                                                        const Waitcnt &W) {
  // The waits requested by getWaitsRequiredBy must be the ones applyWait
  // drains. X_CNT and VM_VSRC waits may have been dropped because other waits
  // of W imply them.
  Waitcnt Left = getWaitsRequiredBy(S, MI);
  removeWaitsResolvedByHardware(MI, Left, /*ApplyOnly=*/nullptr);
  removeImpliedWaits(S, W.combined(Left), Left);
  // Only the available counters matter: e.g. getAllZeroWaitcnt also sets the
  // ones the target doesn't have.
  if (any_of(InstCounters, [&](const AMDGPUInstCounter &IC) {
        return Left.get(IC.getType()) != ~0u;
      })) {
    dbgs() << "Unresolved " << Left << "before " << MI;
    llvm_unreachable("MI still has unresolved dependencies");
  }
}
#endif

unsigned AMDGPUNewInsertWaitcnts::waitFor(const State &S, InstCounterType T,
                                          unsigned WaitValue) const {
  if (willNeedWaitZero(S, T))
    return 0;

  // If the counter has been maxed out, avoid overflow by waiting for
  // Limit - 1 instead.
  const AMDGPUInstCounter &IC = getCounter(T, InstCounters);
  return std::min(WaitValue, IC.getLimit() - 1);
}

void AMDGPUNewInsertWaitcnts::walkBlock(
    MachineBasicBlock &MBB, State &S,
    const DenseSet<const MachineBasicBlock *> &ForceDrain,
    Solution::BasicBlockSolution &BS) {
  // X_CNT never has both SMEM and VMEM translations pending:
  //  - On a single path, the hardware waits for the translations of one group
  //    before issuing an operation of the other (see recordEvents).
  //  - X_CNT events only exist with XNACK enabled (see getEventsFor), and then
  //    every branch drains X_CNT (SIInstrInfo::isXcntDrain). So at a join, only
  //    the predecessor that falls through can have translations pending.
  // getImpliedXcnt and recordEvents rely on this to drain X_CNT entirely.
  assert((!ST.hasWaitXcnt() ||
          !(S.ET.getPendingEvents(X_CNT).contains(HWEvents::SMEM_GROUP) &&
            S.ET.getPendingEvents(X_CNT).contains(HWEvents::VMEM_GROUP))) &&
         "X_CNT has both SMEM and VMEM translations pending at a join");

  bool IsEntryWithWaits = MBB.isEntryBlock() && EntryBlocksNeedWaits;
  if (IsEntryWithWaits)
    setStateOnFunctionEntryOrReturn(S);

  VCCZRecomputeTracker VCCZ(ST, TII);

  PrecedingWaits Preceding;
  PendingWaitAfter PWA;

  // The wait of the WAIT_ASYNCMARKs preceding the current instruction, and the
  // number of async marks they consume. The marks are only erased once the
  // wait is applied, so that S.Async stays consistent with S.ET.
  Waitcnt AsyncMarkWait;
  unsigned NumAsyncMarksToErase = 0;

  // The entry wait is folded into the first decision point: the first
  // instruction that is neither a wait nor a meta instruction, or the end of
  // the block if there is none.
  bool NeedsEntryWait = IsEntryWithWaits;

  // The walk does not change the block, so this stays valid.
  const MachineBasicBlock::iterator FirstTerm = MBB.getFirstTerminator();

  // True if wait instructions precede the next wait point. Its wait point is
  // then needed to rewrite them, even if it has no wait.
  bool HasPrecedingWaits = false;

  for (MachineInstr &MI : MBB.instrs()) {
    if (MI.getOpcode() == AMDGPU::WAIT_ASYNCMARK) {
      AsyncMarkWait = AsyncMarkWait.combined(
          getAsyncMarkWait(S, MI.getOperand(0).getImm(), NumAsyncMarksToErase));
      HasPrecedingWaits = true;
      continue;
    }

    if (isWaitInstr(MI, IsExpertMode)) {
      Preceding.add(MI, IV);
      HasPrecedingWaits = true;
      continue;
    }

    if (isNonWaitcntMetaInst(MI))
      continue;

    // S_BARRIER_WAIT guarantees that the SCC writes of the barrier signals it
    // waits for have landed, so it does not need to wait for them
    // (SIW:2411-2412).
    if (MI.getOpcode() == AMDGPU::S_BARRIER_WAIT)
      clearBarrierSCCWrites(S, MI);

    Solution::WaitPoint WP;
    WP.MI = &MI;

    // PWA contains the waits carried from the previous MI we visited. Think of
    // it as a "wait-after", but instead of adding a new kind of wait point for
    // that, we just carry it and add it to the "wait-before" of the next
    // instruction (or the block end wait).
    Waitcnt Extra = PWA.W.combined(AsyncMarkWait);
    if (NeedsEntryWait) {
      Extra = Extra.combined(getEntryWait());
      WP.IsEntryWait = true;
      NeedsEntryWait = false;
    }

    // If we are reaching the MBB's terminator, check if any waits are necessary
    // at the end of this MBB (e.g. force drain).
    if (MI.getIterator() == FirstTerm)
      Extra = Extra.combined(getWaitsAtEnd(S, MBB, ForceDrain));

    // Handle VGPR deallocation before S_ENDPGM.
    if (isEndPgm(MI))
      WP.SafeToDeallocVGPRs = isSafeToDeallocVGPRs(S, PWA.W);

    // Check the instruction dependencies and add necessary waitcnts
    // before it.
    Waitcnt ApplyOnly;
    Waitcnt W = getWaitsBefore(S, &MI, Preceding, Extra, &ApplyOnly);

    applyWait(S, W.combined(ApplyOnly));
    S.Async.eraseOldestMarks(NumAsyncMarksToErase);
    WP.W = W;

#ifdef EXPENSIVE_CHECKS
    checkDependenciesResolved(S, MI, W);
#endif

    // A forced drain must leave nothing in flight, e.g. if getAllZeroWaitcnt
    // misses a counter. Checked before the terminator records its own events.
    if (MI.getIterator() == FirstTerm && ForceDrain.contains(&MBB)) {
      assert(S.ET.empty() && S.Async.isDead(S.ET) &&
             "forced drain left events in flight");
      S.Async.clear();
    }

    // Need S_NOP between the forced wait after an always-GDS instruction and
    // S_ENDPGM.
    if (PWA.AlwaysGDS && PWA.W.hasWait() &&
        isNextNonMetaEndpgm(MBB, MI.getIterator()))
      WP.NopAfterWait = true;

    // Once we are done checking what needs to be waited on before the
    // instruction, record the instruction itself.
    recordEvents(S, MI);

    // Checking for VCCZ-related workaround must be done at the very end.
    if (VCCZ.visit(MI, hasPendingSMEM(S)))
      WP.RecomputeVCCZ = true;

    if (WP.isNeeded(HasPrecedingWaits, isEndPgm(MI)))
      BS.push_back(WP);
    HasPrecedingWaits = false;

    Preceding = {};
    AsyncMarkWait = {};
    NumAsyncMarksToErase = 0;
    PWA = {removeNoOpWaits(S, getWaitsForcedAfter(MI)),
           TII.isAlwaysGDS(MI.getOpcode())};
  }

  // This handles MBBs without terminators (fall-through).
  if (FirstTerm == MBB.end()) { // fallthrough block
    Waitcnt Extra = PWA.W.combined(AsyncMarkWait)
                        .combined(getWaitsAtEnd(S, MBB, ForceDrain));

    if (NeedsEntryWait) // entry block with only waits and meta instructions
      Extra = Extra.combined(getEntryWait());

    Waitcnt W = getWaitsBefore(S, /*MI=*/nullptr, Preceding, Extra);
    applyWait(S, W);
    S.Async.eraseOldestMarks(NumAsyncMarksToErase);
    if (ForceDrain.contains(&MBB)) {
      assert(S.ET.empty() && S.Async.isDead(S.ET) &&
             "forced drain left events in flight");
      S.Async.clear();
    }

    Solution::WaitPoint WP;
    WP.W = W;
    WP.NopAfterWait = PWA.AlwaysGDS && PWA.W.hasWait() &&
                      isNextNonMetaEndpgm(MBB, MBB.instr_end());
    WP.IsEntryWait = NeedsEntryWait;
    NeedsEntryWait = false;
    if (WP.isNeeded(HasPrecedingWaits, /*IsEndPgm=*/false))
      BS.push_back(WP);
  } else {
    // The forced wait after the last instruction is only consumed by the next
    // decision point, or by the end-of-block wait of a fallthrough block.
    assert(!PWA.W.hasWait() &&
           "forced wait after the last instruction is lost");
  }
  assert(!NeedsEntryWait && "entry wait was never placed");
}

bool AMDGPUNewInsertWaitcnts::isSafeToDeallocVGPRs(
    const State &S, const Waitcnt &PendingForcedWait) {
  // Safe iff some store is in flight and none of them is a scratch store.
  //
  // S does not include PendingForcedWait yet. Forced waits are always
  // all-zero (see \ref getWaitsForcedAfter), so one on STORE_CNT leaves no
  // store in flight and there is nothing to overlap with.
  //
  // The message only exists on gfx11+, where STORE_CNT is always present.
  if (!ST.hasVscnt())
    return false;

  // NB: This avoids having to copy the state just to apply the waitcnt.
  // If we somehow add forced waits that don't waitcnt zero, this is no longer
  // valid (hence the assert).
  assert((!PendingForcedWait.hasWaitStoreCnt() ||
          PendingForcedWait.get(STORE_CNT) == 0) &&
         "forced waits are expected to be all-zero waits");
  if (PendingForcedWait.hasWaitStoreCnt())
    return false;

  // An indeterminate STORE_CNT (stores from the caller / a callee) stands for
  // the old pass's "unknown stores", which set SCRATCH_WRITE_ACCESS too.
  if (S.ET.isIndeterminate(STORE_CNT))
    return false;

  bool HasStores = S.ET.count(STORE_CNT) > 0;
  bool HasScratchStore =
      S.ET.getPendingEvents(STORE_CNT).contains(HWEvents::SCRATCH_WRITE_ACCESS);
  return HasStores && !HasScratchStore;
}

bool AMDGPUNewInsertWaitcnts::hasPendingSMEM(const State &S) const {
  assert(SmemCounter && "no counter tracks SMEM");
  return S.ET.getPendingEvents(SmemCounter->getType())
      .contains(HWEvents::SMEM_ACCESS);
}

bool AMDGPUNewInsertWaitcnts::apply(const Solution &Sol) {
  WaitcntRewriter Rewriter(ST, InstCounters, IsExpertMode);
  bool Modified = false;

  // Program order, for deterministic MIR mutation and debug output. Blocks
  // without a solution are unreachable and left alone.
  for (MachineBasicBlock &MBB : MF) {
    const Solution::BasicBlockSolution *BS = Sol.lookup(MBB);
    if (!BS)
      continue;

    const auto Rewrite = [&](MachineBasicBlock::instr_iterator It,
                             const Solution::WaitPoint &WP) {
      assert((WP.MI || !WP.RecomputeVCCZ) && "vccz recompute at block end");
      assert((!WP.IsEntryWait || (MBB.isEntryBlock() && &WP == &BS->front())) &&
             "entry wait not on the first point of the entry block");
      assert((!WP.SafeToDeallocVGPRs || (WP.MI && isEndPgm(*WP.MI))) &&
             "VGPR dealloc info on a non-S_ENDPGM point");
      assert((!WP.NopAfterWait || WP.W.hasWait()) && "S_NOP without a wait");

      const DebugLoc DL = WP.IsEntryWait ? DebugLoc() : MBB.findDebugLoc(It);
      Modified |= Rewriter.rewrite(MBB, It, WP.W, WP.NopAfterWait, DL);

      // After the rewrite, so the recompute lands between the waits and MI.
      if (WP.RecomputeVCCZ) {
        emitVCCZRecompute(MBB, It, ST, TII, TRI);
        Modified = true;
      }
    };

    // Rewriting only touches the preceding waits of MI and inserts before MI,
    // so the iteration is not invalidated. The instructions it inserts or
    // erases are never wait points, so matching by pointer skips them.
    ArrayRef<Solution::WaitPoint> Pending = *BS;
    for (MachineInstr &MI : make_early_inc_range(MBB.instrs())) {
      if (Pending.empty() || Pending.front().MI != &MI)
        continue;
      Rewrite(MI.getIterator(), Pending.consume_front());
    }
    if (!Pending.empty() && !Pending.front().MI)
      Rewrite(MBB.instr_end(), Pending.consume_front());
    assert(Pending.empty() && "wait points out of program order, or stale");
  }

  // Same order as the old pass (SIW:3640-3748): the cache flushes and the
  // scheduling mode changes before a return land between its waits and itself,
  // in that order. The entry prologue goes before everything, the scheduling
  // mode change at the entry included.
  Modified |= insertScalarStoreCacheFlushes(MF, ST, TII);
  if (IsExpertMode)
    Modified |= insertExpertSchedulingModeChanges(MF, TII, RPO);
  Modified |= insertVGPRDeallocs(Sol);
  if (MFI.isEntryFunction())
    Modified |= insertEntryFunctionPrologue(MF, ST, TII);

  return Modified;
}

bool AMDGPUNewInsertWaitcnts::insertVGPRDeallocs(const Solution &Sol) {
  VGPRDeallocMode Mode = getVGPRDeallocMode(MF, ST, TRI, OptNone);
  if (Mode == VGPRDeallocMode::None)
    return false;

  bool Modified = false;
  for (MachineBasicBlock &MBB : MF) {
    const Solution::BasicBlockSolution *BS = Sol.lookup(MBB);
    if (!BS)
      continue; // unreachable
    for (const Solution::WaitPoint &WP : *BS) {
      if (WP.MI && isEndPgm(*WP.MI))
        Modified |=
            emitVGPRDealloc(*WP.MI, Mode, WP.SafeToDeallocVGPRs, ST, TII);
    }
  }
  return Modified;
}

bool AMDGPUNewInsertWaitcnts::run() {
  bool Modified = false;

  // A MIR-only cleanup, done once before the analysis
  if (ST.hasWaitXcnt() && ST.isXNACKEnabled()) {
    for (MachineBasicBlock *MBB : RPO)
      Modified |= removeRedundantSoftXcnts(*MBB, TII, IsTgSplit);
  }

  Solution Sol;
  solve(Sol);
  Modified |= apply(Sol);

  return Modified;
}

class AMDGPUNewInsertWaitcntsLegacy : public MachineFunctionPass {
public:
  static char ID;

  AMDGPUNewInsertWaitcntsLegacy() : MachineFunctionPass(ID) {}

  bool runOnMachineFunction(MachineFunction &MF) override {
    auto &MLI = getAnalysis<MachineLoopInfoWrapperPass>().getLI();
    auto &PDT =
        getAnalysis<MachinePostDominatorTreeWrapperPass>().getPostDomTree();
    AAResults *AA = nullptr;
    if (auto *AAR = getAnalysisIfAvailable<AAResultsWrapperPass>())
      AA = &AAR->getAAResults();
    return AMDGPUNewInsertWaitcnts(MF, MLI, PDT, AA).run();
  }

  StringRef getPassName() const override {
    return "AMDGPU New Insert Waitcnts";
  }

  void getAnalysisUsage(AnalysisUsage &AU) const override {
    AU.setPreservesCFG();
    AU.addRequired<MachineLoopInfoWrapperPass>();
    AU.addRequired<MachinePostDominatorTreeWrapperPass>();
    AU.addUsedIfAvailable<AAResultsWrapperPass>();
    AU.addPreserved<AAResultsWrapperPass>();
    MachineFunctionPass::getAnalysisUsage(AU);
  }
};

} // end anonymous namespace

char AMDGPUNewInsertWaitcntsLegacy::ID = 0;

char &llvm::AMDGPUNewInsertWaitcntsLegacyID = AMDGPUNewInsertWaitcntsLegacy::ID;

INITIALIZE_PASS_BEGIN(AMDGPUNewInsertWaitcntsLegacy, DEBUG_TYPE, PASS_NAME,
                      false, false)
INITIALIZE_PASS_DEPENDENCY(MachineLoopInfoWrapperPass)
INITIALIZE_PASS_DEPENDENCY(MachinePostDominatorTreeWrapperPass)
INITIALIZE_PASS_END(AMDGPUNewInsertWaitcntsLegacy, DEBUG_TYPE, PASS_NAME, false,
                    false)

PreservedAnalyses
AMDGPUNewInsertWaitcntsPass::run(MachineFunction &MF,
                                 MachineFunctionAnalysisManager &MFAM) {
  auto &MLI = MFAM.getResult<MachineLoopAnalysis>(MF);
  auto &PDT = MFAM.getResult<MachinePostDominatorTreeAnalysis>(MF);
  auto *AA = MFAM.getResult<FunctionAnalysisManagerMachineFunctionProxy>(MF)
                 .getManager()
                 .getCachedResult<AAManager>(MF.getFunction());
  if (!AMDGPUNewInsertWaitcnts(MF, MLI, PDT, AA).run())
    return PreservedAnalyses::all();

  return getMachineFunctionPassPreservedAnalyses()
      .preserveSet<CFGAnalyses>()
      .preserve<AAManager>();
}
