//===- AMDGPUNewInsertWaitcntsUtils.h ---------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
/// \file Private utilities for the AMDGPUNewInsertWaitcnts pass.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_LIB_TARGET_AMDGPU_AMDGPUNEWINSERTWAITCNTSUTILS_H
#define LLVM_LIB_TARGET_AMDGPU_AMDGPUNEWINSERTWAITCNTSUTILS_H

#include "AMDGPUEventTracking.h"
#include "AMDGPUWaitcntUtils.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/MC/MCRegister.h"
#include <array>

namespace llvm {

class AAResults;
class GCNSubtarget;
class MachineFunction;
class MachineLoopInfo;
class MachineLoop;
class MachineOperand;
class MachineRegisterInfo;
class SIInstrInfo;
class SIRegisterInfo;

namespace AMDGPU {

//===----------------------------------------------------------------------===//
// Instruction Helpers
//===----------------------------------------------------------------------===//

/// \returns true if \p MI is S_ENDPGM or S_ENDPGM_SAVED.
bool isEndPgm(const MachineInstr &MI);

/// \returns true if \p MI returns from the function, i.e. everything but the
/// stores must be resolved before it (SIW:2331-2334).
bool isFunctionReturn(const MachineInstr &MI);

/// \returns true if \p MI accesses VMEM
bool isVmemAccess(const SIInstrInfo &TII, const MachineInstr &MI);

/// \returns true if the first non-meta instruction at or after \p It is
/// S_ENDPGM, continuing into the next blocks in layout order when the end of
/// \p MBB is reached.
bool isNextNonMetaEndpgm(MachineBasicBlock &MBB,
                         MachineBasicBlock::instr_iterator It);

//===----------------------------------------------------------------------===//
// Wait Instructions
//===----------------------------------------------------------------------===//

/// \returns true if \p MI is a wait instruction this pass reasons about and
/// may rewrite. S_WAITCNT_DEPCTR only qualifies if \p IsExpertMode: outside of
/// expert scheduling mode, its VA_VDST and VM_VSRC fields are not tracked by
/// this pass and must be left alone.
bool isWaitInstr(const MachineInstr &MI, bool IsExpertMode);

/// \returns true if \p MI is a meta instruction other than ASYNCMARK, which
/// records events (see AsyncMarkState). WAIT_ASYNCMARK is included: it emits
/// no hardware code, so it neither breaks up the preceding waits of an
/// instruction nor is rewritten. Its wait is handled by the pass itself.
/// Note: SIW:121-129 excludes both.
bool isNonWaitcntMetaInst(const MachineInstr &MI);

/// \returns the waits performed by the wait instruction \p MI (soft or hard)
/// on a target with ISA version \p IV.
/// \pre isWaitInstr(MI) and \p MI is not S_WAITCNT_lds_direct, whose wait
/// depends on the pending LDS DMAs.
/// Legacy S_WAITCNT on gfx12+ decodes to no wait. S_WAITCNT_DEPCTR decodes its
/// VA_VDST field into both VA_VDST_RD and VA_VDST_WR, and its VM_VSRC field
/// into VM_VSRC. Its other fields are ignored.
Waitcnt decode(const MachineInstr &MI, const IsaVersion &IV);

/// \returns the start of the preceding waits of \p It: the maximal sequence of
/// wait instructions (isWaitInstr with \p IsExpertMode) and non-wait meta
/// instructions (isNonWaitcntMetaInst) right before \p It, within \p MBB.
/// \returns \p It if there are none.
MachineBasicBlock::instr_iterator
getPrecedingWaitsBegin(MachineBasicBlock &MBB,
                       MachineBasicBlock::instr_iterator It, bool IsExpertMode);

/// The decoded preceding waits of an instruction (see getPrecedingWaitsBegin),
/// accumulated while walking a block.
struct PrecedingWaits {
  Waitcnt CombinedWaits;
  SmallVector<Waitcnt> SoftWaits;
  bool SeenLDSDirectWait = false;

  /// Add a wait instr \p MI, decoded for ISA version \p IV.
  void add(MachineInstr &MI, const IsaVersion &IV);
};

/// \returns \p W with both VA_VDST_RD and VA_VDST_WR set to the stricter of
/// the two.
Waitcnt mergeVaVdst(Waitcnt W);

//===----------------------------------------------------------------------===//
// Register and Memory Dependencies
//===----------------------------------------------------------------------===//

/// \returns true if registers \p A and \p B overlap and can carry a
/// dependency. Registers outside of allocatable classes (e.g. EXEC, M0) never
/// do. SCC is the only exception: it only overlaps with itself.
bool trackedRegsOverlap(const SIRegisterInfo &TRI, MCRegister A, MCRegister B);

/// Sets \p RegUnits to the sorted and unique register units of the records of
/// \p MI on counter \p T (see \ref EventTracker::record): the register units
/// of the operands that \p MI makes dependent on the completion of its event
/// on \p T, for registers that can carry a dependency (see
/// \ref trackedRegsOverlap). SCC is tracked with its register unit like any
/// other register, which is fine as it only overlaps itself.
///
/// The register units are a function of (\p MI, \p T) only, and match the
/// register units checked for the operands of later instructions (see
/// \ref DependencyOperands::getRegToCheck), so that a dependency on a register
/// is a cache lookup (see \ref EventTracker::getWaitValueForYoungest).
void getTrackedRegUnits(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                        const MachineRegisterInfo &MRI, const MachineInstr &MI,
                        InstCounterType T,
                        SmallVectorImpl<MCRegUnit> &RegUnits);

/// Sets \p RegUnits to the sorted and unique register units of the callee
/// address of \p Call and, if the callee is a register, its saved return
/// address: the registers whose pending SMEM writes \p Call must wait for
/// (WAW, SIW:2400-2410). Only explicit defs carry scores in the old pass
/// (SIW:1020-1027), like the register units of records. Empty if the callee is
/// not a register.
void getCallAddrRegUnits(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                         const MachineInstr &Call,
                         SmallVectorImpl<MCRegUnit> &RegUnits);

/// \ref EventTrackerContext of the AMDGPUNewInsertWaitcnts pass: computes the
/// event kind, persistence and register units of the records of a
/// MachineInstr on a counter.
///
/// The MachineInstrs must not be modified (or deleted) while the context is in
/// use.
class WaitcntEventTrackerContext final : public EventTrackerContext {
public:
  WaitcntEventTrackerContext(const GCNSubtarget &ST, const SIInstrInfo &TII,
                             const SIRegisterInfo &TRI,
                             const MachineRegisterInfo &MRI, bool IsExpertMode,
                             bool IsTgSplit)
      : ST(ST), TII(TII), TRI(TRI), MRI(MRI), IsExpertMode(IsExpertMode),
        IsTgSplit(IsTgSplit) {}

protected:
  /// The kind (\ref getEventsFor), persistence (\ref recordNeedsIdentity),
  /// register units (\ref getTrackedRegUnits) and increment of a record are
  /// pure functions of (\p MI, \p IC) and of the per-function constants held
  /// by this context. Computing them once per (\p MI, \p IC) instead of on
  /// every
  /// \ref EventTracker::record is therefore NFC.
  EventInfo compute(MachineInstr *MI, const AMDGPUInstCounter &IC) override;

private:
  /// \returns true if the identity of \p MI matters and must be preserved,
  /// even if another more recent instruction with the same observable
  /// properties (HWEvent kind, RUs touched) exists.
  bool recordNeedsIdentity(const MachineInstr &MI) const;

  const GCNSubtarget &ST;
  const SIInstrInfo &TII;
  const SIRegisterInfo &TRI;
  const MachineRegisterInfo &MRI;
  const bool IsExpertMode;
  const bool IsTgSplit;
};

/// \returns true if a pending VGPR write of kind \p PendingKind lands in order
/// with the VGPR write of \p MI, so that \p MI needs no WAW wait for it. If
/// \p PendingKind is a read through a generic FLAT instruction, its write is
/// assumed to be in order, like in the old pass. This is an unverified
/// assumption.
/// \pre \p MI writes VGPRs and only updates VM_CNT, and the target writes
/// VGPRs in order.
bool isInOrderVGPRWrite(const GCNSubtarget &ST, const MachineInstr &MI,
                        HWEvents PendingKind);

/// How a register operand of an instruction is checked against the records
/// of a counter.
enum class OperandCheck {
  /// Never conflicts with the counter.
  None,
  /// Against every record.
  Always,
  /// Against every record whose VGPR write is not in order with the
  /// instruction's write (see \ref isInOrderVGPRWrite). Used for VGPR defs on
  /// LOAD_CNT, SAMPLE_CNT and BVH_CNT, when the instruction only updates
  /// VM_CNT and the target writes VGPRs in order.
  UnlessInOrderWrite,
  /// Only against records of kind EXP_LDS_ACCESS, i.e. LDS direct and
  /// parameter loads (LDSDIR). Used for VGPR uses on EXP_CNT.
  /// This is more precise than the old pass, which waits on any EXP_CNT
  /// event of the register once an LDSDIR load is pending (SIW:2521-2525).
  /// Only LDSDIR loads write a register asynchronously: every other EXP_CNT
  /// event locks registers that it reads, which is RAR for a use.
  LDSDirOnly,
};

/// The register operands of an instruction that may carry a dependency on an
/// in-flight event, and the per-counter checks to run on them.
///
/// The operands are collected once per instruction, for every counter: those
/// that never conflict with any counter, or that can't overlap a tracked
/// register (see \ref getRegToCheck), are left out. Each counter then only
/// checks the few operands left.
class DependencyOperands {
public:
  /// A register operand, with the properties that don't depend on the
  /// counter.
  struct Operand {
    MCRegister Reg;
    bool IsDef;
    bool IsVector;
  };

  /// Collects the operands of \p MI.
  /// \param IsExpertMode, IsTgSplit See \ref getEventsFor.
  DependencyOperands(const MachineInstr &MI, const GCNSubtarget &ST,
                     bool IsExpertMode, bool IsTgSplit);

  const MachineInstr &getInstr() const { return MI; }

  ArrayRef<Operand> operands() const { return Ops; }

  /// \returns how \p Op is checked against the records of \p IC.
  OperandCheck getCheck(const Operand &Op, const AMDGPUInstCounter &IC) const;

  /// \returns the register whose units are checked on \p IC for \p Op, or an
  /// invalid register if it can't overlap any tracked register (see
  /// \ref getTrackedRegUnits). This is the enclosing 32-bit VGPR when a 16-bit
  /// write may clobber the other half (D16Writes32BitVgpr), and \p Op's
  /// register otherwise.
  MCRegister getRegToCheck(const Operand &Op,
                           const AMDGPUInstCounter &IC) const;

private:
  const MachineInstr &MI;
  const GCNSubtarget &ST;
  const bool IsExpertMode;
  const bool IsTgSplit;
  SmallVector<Operand, 8> Ops;
};

/// \returns true if \p MI may access LDS written by a pending LDS DMA, which
/// is tracked on LOAD_CNT. This is a conservative approximation, used to avoid
/// alias analysis checks (see \ref mayAccessLDSWrittenByDMA) when they are
/// clearly not needed.
bool mayDependOnLDSDMA(const MachineInstr &MI);

/// \returns true if \p MI may store to an address read by a pending SMEM load.
/// Conservative in the same way as \ref mayDependOnLDSDMA (see
/// \ref mayStoreToLoadedAddress).
bool mayDependOnSMEMLoad(const MachineInstr &MI);

/// \returns true if \p MI may access LDS memory written by the LDS DMA
/// instruction \p DMA. Only LDS and flat memory operands of \p MI are
/// considered. A memory operand without an IR value or alias info is assumed
/// to alias. Instructions without memory operands are assumed not to access
/// LDS.
bool mayAccessLDSWrittenByDMA(AAResults *AA, const MachineInstr &MI,
                              const MachineInstr &DMA);

/// \returns true if a store memory operand of \p MI refers to the same IR
/// value as a non-invariant load memory operand of \p Load. Two operands
/// without an IR value are considered the same.
bool mayStoreToLoadedAddress(const MachineInstr &MI, const MachineInstr &Load);

//===----------------------------------------------------------------------===//
// Async Marks
//===----------------------------------------------------------------------===//

/// \returns true if the event of \p MI on \p T is an asynchronous operation
/// that the next ASYNCMARK covers: tensor operations on TENSOR_CNT, and async
/// LDS DMA writes on ASYNC_CNT if they use it, else on LOAD_CNT.
bool shouldUpdateAsyncMark(const SIInstrInfo &TII, const MachineInstr &MI,
                           InstCounterType T);

/// A snapshot, taken at an ASYNCMARK, of the youngest async operation (see
/// \ref shouldUpdateAsyncMark) of each counter. Its checkpoints belong to the
/// EventTracker of the State that holds the mark.
class AsyncMark {
public:
  /// The counters async operations are recorded on.
  static constexpr InstCounterType Counters[] = {LOAD_CNT, ASYNC_CNT,
                                                 TENSOR_CNT};

  /// Records \p CP as the youngest async operation of its counter.
  void set(EventTrackerCheckpoint CP) { CPs[getSlot(CP.getCounter())] = CP; }

  /// \returns the wait on \p T that this mark requires in \p ET, or
  /// std::nullopt if there is nothing to wait for.
  std::optional<unsigned> getWaitValue(InstCounterType T,
                                       const EventTracker &ET) const;

  /// Merges \p Src, the matching mark of a predecessor, into this mark, so
  /// that waiting on the result also waits for everything \p Src waits for.
  /// \p PredET is the tracker of \p Src, and \p ET the tracker of this mark,
  /// just joined from \p PredET (see \ref EventTracker::rebase).
  void mergeFrom(const AsyncMark &Src, const EventTracker &PredET,
                 const EventTracker &ET);

  /// \returns true if this mark in \p ET and \p Other in \p OtherET require
  /// the same waits.
  bool hasSameWaitValues(const EventTracker &ET, const AsyncMark &Other,
                         const EventTracker &OtherET) const;

  /// \returns true if this mark requires no wait in \p ET.
  bool isDead(const EventTracker &ET) const;

private:
  /// \returns the index of \p T in \ref Counters (asserted).
  static unsigned getSlot(InstCounterType T);

  /// Indexed like \ref Counters. std::nullopt: nothing to wait for.
  std::array<std::optional<EventTrackerCheckpoint>, std::size(Counters)> CPs;
};

/// State of the async marks (ASYNCMARK / WAIT_ASYNCMARK). Port of the
/// AsyncMarks and AsyncScore of the old pass, on top of the checkpoints of an
/// EventTracker: every checkpoint belongs to the tracker of the same block.
///
/// WAIT_ASYNCMARK(N) waits until at most N marks are pending.
class AsyncMarkState {
public:
  /// Maximum number of marks kept at a join (see the old pass's
  /// MaxAsyncMarks). Straight-line code can push more.
  static constexpr unsigned MaxMarks = 16;

  /// Records \p CP as the youngest async operation of its counter. It is part
  /// of the next mark.
  void recordAsync(EventTrackerCheckpoint CP) { NextMark.set(CP); }

  /// Pushes the next mark (ASYNCMARK).
  void pushMark() { Marks.push_back(NextMark); }

  /// \returns the marks, oldest first. Marks whose operations all completed
  /// are kept: only their number matters.
  ArrayRef<AsyncMark> getMarks() const { return Marks; }

  /// Resets to the state of a block with no async operation.
  void clear();

  /// Removes the \p N oldest marks.
  void eraseOldestMarks(unsigned N);

  /// \returns the join of \p Preds, the states of the predecessors of a
  /// block, for \p ET, the tracker of that block just joined from \p PredETs
  /// (the trackers of \p Preds, in the same order). Port of mergeAsyncMarks:
  /// keeps at most \ref MaxMarks marks, aligned by recency.
  static AsyncMarkState join(const EventTracker &ET,
                             ArrayRef<const AsyncMarkState *> Preds,
                             ArrayRef<const EventTracker *> PredETs);

  /// \returns true if this, with \p ET, and \p Other, with \p OtherET, have
  /// the same number of marks and require the same waits.
  bool equals(const EventTracker &ET, const AsyncMarkState &Other,
              const EventTracker &OtherET) const;

  /// \returns true if no mark requires a wait in \p ET.
  bool isDead(const EventTracker &ET) const;

private:
  /// The youngest async operation of each counter (the old pass's AsyncScore),
  /// pushed by the next ASYNCMARK.
  AsyncMark NextMark;

  /// Oldest first. No inline storage: most functions have no async marks, and
  /// every block keeps a State.
  SmallVector<AsyncMark, 0> Marks;
};

//===----------------------------------------------------------------------===//
// Solver Utils
//===----------------------------------------------------------------------===//

/// The result of the solver: the wait points of every block it visited. The
/// solver does not modify the code, it fills this object, which is then
/// applied.
class Solution {
public:
  /// A point of a block where waits are emitted: before an instruction that is
  /// neither a wait nor a meta instruction, or at the end of a block without
  /// terminator. Points where applying the solution would do nothing are
  /// omitted (see \ref isNeeded).
  struct WaitPoint {
    /// The instruction the waits go before, or nullptr for the end of the
    /// block.
    MachineInstr *MI = nullptr;

    /// The wait to emit. The wait instructions already preceding the point are
    /// rewritten to match it exactly, so an empty W removes them.
    Waitcnt W;

    /// Emit an `S_NOP 0` after the waits. Required between the forced wait
    /// that follows an always-GDS instruction and S_ENDPGM.
    bool NopAfterWait = false;

    /// W includes the function entry wait. The emitted waits get no DebugLoc,
    /// so that they remain part of the prologue.
    /// Only on the first point of the entry block.
    bool IsEntryWait = false;

    /// Recompute vccz between the waits and MI (see VCCZRecomputeTracker).
    /// Only on S_CBRANCH_VCCZ/VCCNZ.
    bool RecomputeVCCZ = false;

    /// Sending the "dealloc VGPRs" message before MI is safe: stores are in
    /// flight, and none is a scratch store.
    /// Only on S_ENDPGM(_SAVED).
    bool SafeToDeallocVGPRs = false;

    /// \returns true if applying this point can change the code.
    /// \p HasPrecedingWaits is true if wait instructions precede the point:
    /// they are rewritten to match \ref W, even an empty one.
    /// \p IsEndPgm is true if \ref MI is a S_ENDPGM, which gets its VGPR
    /// deallocation from its point.
    bool isNeeded(bool HasPrecedingWaits, bool IsEndPgm) const {
      return HasPrecedingWaits || IsEndPgm || W.hasWait() || NopAfterWait ||
             IsEntryWait || RecomputeVCCZ || SafeToDeallocVGPRs;
    }
  };

  /// The needed wait points of a block, in program order.
  using BasicBlockSolution = SmallVector<WaitPoint, 0>;

  /// \returns the wait points of \p MBB, or nullptr if \p MBB was never
  /// visited (unreachable).
  const BasicBlockSolution *lookup(const MachineBasicBlock &MBB) const {
    auto It = Blocks.find(&MBB);
    return It == Blocks.end() ? nullptr : &It->second;
  }

  BasicBlockSolution &operator[](const MachineBasicBlock &MBB) {
    return Blocks[&MBB];
  }

private:
  DenseMap<const MachineBasicBlock *, BasicBlockSolution> Blocks;
};

//===----------------------------------------------------------------------===//
// Reverse Post-Order Utilities
//
// FIXME: Could this go into its own separate file ? e.g. AMDGPURPOUtils.h
//===----------------------------------------------------------------------===//

/// Utility to visit a MachineFunction in reverse post order, with some extras.
class WaitcntRPOInfo {
public:
  WaitcntRPOInfo(MachineFunction &MF);

  auto begin() { return RPO.begin(); }
  auto begin() const { return RPO.begin(); }

  auto end() { return RPO.end(); }
  auto end() const { return RPO.end(); }

  /// \returns blocks where at least one successor is lower in the RPO order.
  const DenseSet<MachineBasicBlock *> &getRetreatingBlocks() const {
    return RetreatingBlocks;
  }

  unsigned getRPOIndex(const MachineBasicBlock &MBB) const {
    unsigned Res = RPOIndexes.at(&MBB);
    assert(getFromRPOIndex(Res) == &MBB);
    return Res;
  }

  unsigned getNumBlocks() const { return RPO.size(); }

  MachineBasicBlock *getFromRPOIndex(unsigned K) const { return RPO[K]; }

private:
  /// MBBs in RPO order, mapped to their RPO index.
  SmallVector<MachineBasicBlock *> RPO;
  DenseMap<const MachineBasicBlock *, unsigned> RPOIndexes;
  DenseSet<MachineBasicBlock *> RetreatingBlocks;
};

/// Using the information provided by WaitcntRPOInfo, this class implements a
/// smart reverse post order worklist.
///
/// The worklist works using an underlying BitVector so the next item in the
/// worklist is always the one with the lowest RPO index.
/// This is an efficiency improvement over classic worklists that just append
/// new elements at the back, and can help save some iterations.
class RPOWorklist {
public:
  RPOWorklist(const WaitcntRPOInfo &RPO);

  MachineBasicBlock *pop();
  void push(const MachineBasicBlock *MBB);

private:
  const WaitcntRPOInfo &RPO;
  BitVector Worklist;
};

//===----------------------------------------------------------------------===//
// Loop Utils
//===----------------------------------------------------------------------===//

/// This class wraps around MachineLoopInfo and exposes all the information that
/// may be needed by the solver when dealing with loop pre-headers.
class WaitcntLoopPreheaderInfo {
public:
  WaitcntLoopPreheaderInfo(const MachineFunction &MF,
                           const MachineLoopInfo &MLI)
      : MF(MF), MLI(MLI) {}

  struct Entry {
    bool HasVMemLoad;
    bool HasVMemStore;
    bool LoadedValueUsedInLoop = false;
    bool DSFlushCandidate = false;
    DenseSet<MCRegUnit> UsedVectorUnits;
  };

  /// \returns Iff \p MBB is a loop pre-header, return information about that
  /// pre-header. The information is computed on the first query for a given
  /// pre-header. The returned pointer is only valid until the next call.
  const WaitcntLoopPreheaderInfo::Entry *
  getPreheaderInfo(const MachineBasicBlock &MBB);

private:
  /// Scans the blocks of \p ML to fill \p E.
  void computeEntry(const MachineLoop &ML, Entry &E);

  const MachineFunction &MF;
  const MachineLoopInfo &MLI;

  /// Filled lazily by \ref getPreheaderInfo.
  DenseMap<const MachineLoop *, Entry> Entries;
};

//===----------------------------------------------------------------------===//
// VCCZ Utils
//===----------------------------------------------------------------------===//

/// Decides where the "vccz recompute" workaround is needed.
///
/// There are two reasons why vccz (the hardware "vcc == 0" bit read by
/// S_CBRANCH_VCCZ/VCCNZ) might be stale; see
/// \ref GCNSubtarget::hasReadVCCZBug() and
/// \ref GCNSubtarget::partialVCCWritesUpdateVCCZ():
///  i.  CI/SI hardware bug: an SMEM load may complete and corrupt vccz at any
///      time. Before a vccz read, all pending SMEM must be waited for (handled
///      by the solver) and vccz recomputed.
///  ii. On targets before GFX10, a partial write to vcc (VCC_LO or VCC_HI) does
///      not update vccz. No wait is needed, only the recompute.
/// Recomputing is done by writing vcc back to itself (see \ref
/// emitVCCZRecompute).
///
/// Usage: create one tracker per basic block walk and call visit() on every
/// instruction of the block, in order, that is neither a wait nor a meta
/// instruction. The tracker only carries intra-block state.
/// It starts every block assuming vccz may be stale (a predecessor may have
/// written vcc and then issued an SMEM load), so there is nothing to join
/// across blocks and no fixpoint concern: the result is a pure function of the
/// block's instructions plus, for the bug (i) half, "is an SMEM pending".
class VCCZRecomputeTracker {
public:
  VCCZRecomputeTracker(const GCNSubtarget &ST, const SIInstrInfo &TII);

  /// Updates the tracked state for \p MI.
  /// \param MI the MachineInstr
  /// \param HasPendingSMEM True if there is an outstanding SMEM_ACCESS event.
  /// \pre this assumes \p MI has already been analyzed, so if \p MI is the one
  /// to cause the SMEM_ACCESS event, it should set \p HasPendingSMEM.
  /// \returns true if a vccz recompute must be emitted right before \p MI,
  bool visit(const MachineInstr &MI, bool HasPendingSMEM);

private:
  const SIInstrInfo &TII;
  bool VCCZCorruptionBug;
  bool VCCZNotUpdatedByPartialWrites;
  bool MustRecomputeVCCZ = true;
};

/// Emits the vccz recompute (`vcc = S_MOV vcc`, with the wave-size appropriate
/// opcode) right before \p InsertBefore. Any write to vcc updates vccz, so
/// writing back the value just read restores it.
void emitVCCZRecompute(MachineBasicBlock &MBB,
                       MachineBasicBlock::instr_iterator InsertBefore,
                       const GCNSubtarget &ST, const SIInstrInfo &TII,
                       const SIRegisterInfo &TRI);

//===----------------------------------------------------------------------===//
// Function-Level Transforms
//===----------------------------------------------------------------------===//

/// Erases the soft S_WAIT_XCNT right before an atomic RMW in \p MBB if an
/// earlier atomic RMW of the same sequence already has one.
/// \param IsTgSplit whether threadgroup split mode is enabled.
/// \returns true if \p MBB changed.
bool removeRedundantSoftXcnts(MachineBasicBlock &MBB, const SIInstrInfo &TII,
                              bool IsTgSplit);

/// Inserts S_DCACHE_WB before every S_ENDPGM / SI_RETURN_TO_EPILOG of \p MF
/// that is not already preceded (in its block) by one, if \p MF contains
/// scalar stores. Scalar stores are written to the scalar cache, which must be
/// flushed before the wave terminates, or the next wave reusing the same
/// scratch memory can be clobbered.
/// \returns true if the MIR was modified.
bool insertScalarStoreCacheFlushes(MachineFunction &MF, const GCNSubtarget &ST,
                                   const SIInstrInfo &TII);

/// How VGPRs are released before the wave ends (see \ref getVGPRDeallocMode).
enum class VGPRDeallocMode {
  /// Nothing is emitted.
  None,
  /// Dynamic VGPR mode: `S_ALLOC_VGPR 0` before every S_ENDPGM(_SAVED).
  Dynamic,
  /// `S_SENDMSG dealloc_vgprs` (preceded by `S_NOP 0` if the target requires
  /// it) before the S_ENDPGM(_SAVED) that are safe.
  Message,
};

/// \returns How \p MF releases its VGPRs before S_ENDPGM.
VGPRDeallocMode getVGPRDeallocMode(const MachineFunction &MF,
                                   const GCNSubtarget &ST,
                                   const SIRegisterInfo &TRI, bool OptNone);

/// Emits the VGPR release for the S_ENDPGM(_SAVED) \p EndPgm, right before it.
/// \param EndPgm The S_ENDPGM instruction.
/// \param Mode The dealloc mode provided by \ref getVGPRDeallocMode
/// \param SafeToMessage Whether sending the dealloc message is safe at \p
///                      EndPgm (no scratch stores outstanding, but some stores
///                      in flight). Only consulted in message mode.
/// \returns true if something was emitted.
bool emitVGPRDealloc(MachineInstr &EndPgm, VGPRDeallocMode Mode,
                     bool SafeToMessage, const GCNSubtarget &ST,
                     const SIInstrInfo &TII);

/// Emits the required prologue of the entry function \p MF, at the very start
/// of its entry block, in this order (SIW:3715-3748):
///  - With XNACK and X_CNT: set REPLAY_MODE (MODE[25]) to 1, enabling
///    multi-group XNACK replay. The X_CNT waits assume this mode.
///  - If \ref GCNSubtarget::hasRequiresInitialUnclausedVmem: the
///    `S_MOV_B64 s[64:65], 0` / `V_NOP` / `GLOBAL_PREFETCH_B8` sequence that
///    hardware entry points must begin with.
/// \p MF must be an entry function.
/// \returns true if the MIR was modified.
bool insertEntryFunctionPrologue(MachineFunction &MF, const GCNSubtarget &ST,
                                 const SIInstrInfo &TII);

/// Emits the scheduling mode changes of expert scheduling mode (SIW:3661-3680):
/// SCHED_MODE is set to 2 (expert) at the entry of \p MF, after the leading
/// meta instructions, and to 0 around every call and before every return (see
/// \ref isFunctionReturn), so that calls between functions with different
/// expert scheduling settings are possible.
///
/// This runs after the waits are emitted, so that the changes before a call or
/// return land between its waits and itself, and the change at the entry lands
/// before the entry waits. Only the blocks of \p RPO (the reachable ones) are
/// visited.
/// \returns true if the MIR was modified.
bool insertExpertSchedulingModeChanges(MachineFunction &MF,
                                       const SIInstrInfo &TII,
                                       const WaitcntRPOInfo &RPO);

} // namespace AMDGPU
} // namespace llvm

#endif // LLVM_LIB_TARGET_AMDGPU_AMDGPUNEWINSERTWAITCNTS_H
