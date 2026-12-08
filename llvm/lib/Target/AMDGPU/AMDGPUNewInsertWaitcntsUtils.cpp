//===- AMDGPUNewInsertWaitcntsUtils.cpp -------------------------*- C++ -*-===//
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

#include "AMDGPUNewInsertWaitcntsUtils.h"
#include "GCNSubtarget.h"
#include "SIInstrInfo.h"
#include "SIMachineFunctionInfo.h"
#include "SIRegisterInfo.h"
#include "Utils/AMDGPUBaseInfo.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/CodeGen/MachineLoopInfo.h"

namespace llvm {
namespace AMDGPU {

//===----------------------------------------------------------------------===//
// Instruction Helpers
//===----------------------------------------------------------------------===//

bool isEndPgm(const MachineInstr &MI) {
  return MI.getOpcode() == AMDGPU::S_ENDPGM ||
         MI.getOpcode() == AMDGPU::S_ENDPGM_SAVED;
}

bool isFunctionReturn(const MachineInstr &MI) {
  switch (MI.getOpcode()) {
  case AMDGPU::SI_RETURN_TO_EPILOG:
  case AMDGPU::SI_RETURN:
  case AMDGPU::SI_WHOLE_WAVE_FUNC_RETURN:
  case AMDGPU::S_SETPC_B64_return:
    return true;
  default:
    return false;
  }
}

bool isVmemAccess(const SIInstrInfo &TII, const MachineInstr &MI) {
  return (TII.isFLAT(MI) && TII.mayAccessVMEMThroughFlat(MI)) ||
         (TII.isVMEM(MI) && !getMUBUFIsBufferInv(MI.getOpcode()));
}

bool mayUsePointSampleAccel(const GCNSubtarget &ST, const MachineInstr &MI) {
  if (!ST.hasPointSampleAccel() || !SIInstrInfo::isMIMG(MI))
    return false;

  const MIMGInfo *Info = getMIMGInfo(MI.getOpcode());
  const MIMGBaseOpcodeInfo *BaseInfo = getMIMGBaseOpcodeInfo(Info->BaseOpcode);
  return BaseInfo->PointSampleAccel;
}

bool isNextNonMetaEndpgm(MachineBasicBlock &MBB,
                         MachineBasicBlock::instr_iterator It) {
  MachineFunction::iterator BlockIt = MBB.getIterator();
  MachineFunction::iterator BlockEnd = MBB.getParent()->end();
  while (true) {
    if (It == BlockIt->instr_end()) {
      if (++BlockIt == BlockEnd)
        return false;
      It = BlockIt->instr_begin();
      continue;
    }
    if (!It->isMetaInstruction())
      return It->getOpcode() == AMDGPU::S_ENDPGM;
    ++It;
  }
}

//===----------------------------------------------------------------------===//
// Wait Instructions
//===----------------------------------------------------------------------===//

bool isWaitInstr(const MachineInstr &MI, bool IsExpertMode) {
  unsigned Opcode = SIInstrInfo::getNonSoftWaitcntOpcode(MI.getOpcode());
  switch (Opcode) {
  case AMDGPU::S_WAITCNT:
  case AMDGPU::S_WAIT_LOADCNT_DSCNT:
  case AMDGPU::S_WAIT_STORECNT_DSCNT:
  case AMDGPU::S_WAITCNT_lds_direct:
    return true;
  case AMDGPU::S_WAITCNT_DEPCTR:
    // SIW:3084
    return IsExpertMode;
  case AMDGPU::S_WAITCNT_VSCNT:
    return MI.getOperand(0).isReg() &&
           MI.getOperand(0).getReg() == AMDGPU::SGPR_NULL;
  default:
    return AMDGPU::counterTypeForInstr(Opcode).has_value();
  }
}

bool isNonWaitcntMetaInst(const MachineInstr &MI) {
  return MI.isMetaInstruction() && MI.getOpcode() != AMDGPU::ASYNCMARK;
}

Waitcnt decode(const MachineInstr &MI, const IsaVersion &IV) {
  const unsigned Opcode = SIInstrInfo::getNonSoftWaitcntOpcode(MI.getOpcode());
  const auto GetImm = [&]() {
    int Idx = getNamedOperandIdx(MI.getOpcode(), AMDGPU::OpName::simm16);
    assert(Idx >= 0 && "wait instruction without simm16");
    return static_cast<unsigned>(MI.getOperand(Idx).getImm());
  };

  Waitcnt W;
  switch (Opcode) {
  case AMDGPU::S_WAITCNT:
    // Ignore S_WAITCNT on targets with extended counters.
    if (IV.Major >= 12)
      return W;
    return decodeWaitcnt(IV, GetImm());
  case AMDGPU::S_WAITCNT_VSCNT:
    assert(MI.getOperand(0).getReg() == AMDGPU::SGPR_NULL);
    W.set(STORE_CNT, GetImm());
    return W;
  case AMDGPU::S_WAIT_LOADCNT_DSCNT:
    return decodeLoadcntDscnt(IV, GetImm());
  case AMDGPU::S_WAIT_STORECNT_DSCNT:
    return decodeStorecntDscnt(IV, GetImm());
  case AMDGPU::S_WAITCNT_DEPCTR: {
    // SIW:1955-1963. VA_VDST_RD and VA_VDST_WR share one hardware field.
    assert(IV.Major >= 12 && "S_WAITCNT_DEPCTR is only a wait on gfx12+");
    const unsigned Enc = GetImm();
    const unsigned VaVdst = DepCtr::decodeFieldVaVdst(Enc);
    W.set(VA_VDST_RD, VaVdst);
    W.set(VA_VDST_WR, VaVdst);
    W.set(VM_VSRC, DepCtr::decodeFieldVmVsrc(Enc));
    return W;
  }
  case AMDGPU::S_WAITCNT_lds_direct:
    llvm_unreachable("S_WAITCNT_lds_direct does not fit here");
  default:
    break;
  }

  // gfx12+ single-counter waits (S_WAIT_LOADCNT, S_WAIT_KMCNT, ...).
  std::optional<InstCounterType> T = counterTypeForInstr(Opcode);
  assert(T && "not a wait instruction");
  W.set(*T, GetImm());
  return W;
}

MachineBasicBlock::instr_iterator
getPrecedingWaitsBegin(MachineBasicBlock &MBB,
                       MachineBasicBlock::instr_iterator It,
                       bool IsExpertMode) {
  MachineBasicBlock::instr_iterator Begin = It;
  while (Begin != MBB.instr_begin()) {
    MachineBasicBlock::instr_iterator Prev = std::prev(Begin);
    if (!isWaitInstr(*Prev, IsExpertMode) && !isNonWaitcntMetaInst(*Prev))
      break;
    Begin = Prev;
  }
  return Begin;
}

void PrecedingWaits::add(MachineInstr &MI, const IsaVersion &IV) {
  // Expert mode is the most permissive: the caller has already filtered.
  assert(isWaitInstr(MI, /*IsExpertMode=*/true));

  unsigned Opcode = SIInstrInfo::getNonSoftWaitcntOpcode(MI.getOpcode());
  bool IsSoft = (Opcode != MI.getOpcode());

  if (Opcode == AMDGPU::S_WAITCNT_lds_direct) {
    SeenLDSDirectWait = true;
    return;
  }

  Waitcnt W = decode(MI, IV);
  // S_WAITCNT_DEPCTR has no soft variant but is simplified like a soft inst.
  if (IsSoft || Opcode == AMDGPU::S_WAITCNT_DEPCTR)
    SoftWaits.push_back(W);
  else
    CombinedWaits = CombinedWaits.combined(W);
}

Waitcnt mergeVaVdst(Waitcnt W) {
  const unsigned VaVdst = std::min(W.get(VA_VDST_RD), W.get(VA_VDST_WR));
  W.set(VA_VDST_RD, VaVdst);
  W.set(VA_VDST_WR, VaVdst);
  return W;
}

//===----------------------------------------------------------------------===//
// Register and Memory Dependencies
//===----------------------------------------------------------------------===//

bool trackedRegsOverlap(const SIRegisterInfo &TRI, MCRegister A, MCRegister B) {
  if (!A.isValid() || !B.isValid())
    return false;
  if (A == AMDGPU::SCC || B == AMDGPU::SCC)
    return A == B;
  if (!TRI.isInAllocatableClass(A) || !TRI.isInAllocatableClass(B))
    return false;
  return TRI.regsOverlap(A, B);
}

/// Sorts \p RegUnits and removes duplicates.
static void sortUniqueRegUnits(SmallVectorImpl<MCRegUnit> &RegUnits) {
  sort(RegUnits);
  RegUnits.erase(unique(RegUnits), RegUnits.end());
}

/// Collects in \p Ops the operands of \p MI whose registers stay in use by
/// the hardware after \p MI issues, until EXP_CNT is decremented for \p MI:
/// the sources of stores, exports and GDS operations, and the destination of
/// LDS direct loads. Writing one of those registers before the counter
/// decrements is a write-after-read hazard.
static void
getEXPCntLockedOperands(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                        const MachineRegisterInfo &MRI, const MachineInstr &MI,
                        SmallVectorImpl<const MachineOperand *> &Ops) {
  const auto AddNamed = [&](AMDGPU::OpName Name) {
    if (const MachineOperand *Op = TII.getNamedOperand(MI, Name))
      Ops.push_back(Op);
  };
  const auto AddVectorUses = [&]() {
    for (const MachineOperand &Op : MI.all_uses())
      if (TRI.isVectorRegister(MRI, Op.getReg()))
        Ops.push_back(&Op);
  };

  if (SIInstrInfo::isDS(MI) && MI.mayLoadOrStore()) {
    // GDS operations protect their address, like exports.
    AddNamed(AMDGPU::OpName::addr);
    if (MI.mayStore()) {
      AddNamed(AMDGPU::OpName::data0);
      AddNamed(AMDGPU::OpName::data1);
    } else if (SIInstrInfo::isAtomicRet(MI) && !SIInstrInfo::isGWS(MI) &&
               MI.getOpcode() != AMDGPU::DS_APPEND &&
               MI.getOpcode() != AMDGPU::DS_CONSUME &&
               MI.getOpcode() != AMDGPU::DS_ORDERED_COUNT) {
      AddVectorUses();
    }
    return;
  }

  if (SIInstrInfo::isFLAT(MI)) {
    if (MI.mayStore() || SIInstrInfo::isAtomicRet(MI))
      AddNamed(AMDGPU::OpName::data);
    return;
  }

  if (SIInstrInfo::isMIMG(MI) || SIInstrInfo::isMUBUF(MI)) {
    if (MI.mayStore())
      Ops.push_back(&MI.getOperand(0));
    else if (SIInstrInfo::isAtomicRet(MI))
      AddNamed(AMDGPU::OpName::data);
    return;
  }

  if (SIInstrInfo::isMTBUF(MI)) {
    if (MI.mayStore())
      Ops.push_back(&MI.getOperand(0));
    return;
  }

  if (SIInstrInfo::isLDSDIR(MI)) {
    AddNamed(AMDGPU::OpName::vdst);
    return;
  }

  // Exports: the destination registers are temporaries that may be used as
  // sources after export patching, so they are locked too.
  if (SIInstrInfo::isEXP(MI)) {
    for (const MachineOperand &Def : MI.all_defs())
      if (TRI.isVGPR(MRI, Def.getReg()))
        Ops.push_back(&Def);
  }
  AddVectorUses();
}

/// \returns true if registers read by a pending address translation (X_CNT)
/// must not be overwritten: XNACK replay may re-read them (SIW:2534-2535).
static bool hasXCntRegDependencies(const GCNSubtarget &ST) {
  return ST.hasWaitXcnt() && ST.isXNACKEnabled();
}

/// Collects in \p Ops the operands of \p MI whose registers depend on the
/// completion of \p MI on counter \p T, i.e. the registers a later
/// instruction must wait on \p T for before accessing them:
///  - EXP_CNT: see \ref getEXPCntLockedOperands.
///  - LOAD_CNT, SAMPLE_CNT, BVH_CNT: the explicit vector register defs.
///  - X_CNT: all uses, implicit included: the address translation reads them.
///    None if \ref hasXCntRegDependencies is false.
///  - VA_VDST_RD, VM_VSRC: the vector register uses, implicit included.
///  - VA_VDST_WR: the vector register defs, implicit included.
///  - Other counters: all explicit defs.
/// For the other counters, implicit operands are excluded because on memory
/// instructions they only model super-register liveness. X_CNT and the expert
/// counters include them, like the old pass (SIW:972-1000).
static void
getOperandsTrackedByCounter(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                            const MachineRegisterInfo &MRI,
                            const MachineInstr &MI, InstCounterType T,
                            SmallVectorImpl<const MachineOperand *> &Ops) {
  if (T == EXP_CNT) {
    getEXPCntLockedOperands(TII, TRI, MRI, MI, Ops);
    return;
  }

  // Track implicit SCC operand from S_BARRIER instructions.
  if (T == KM_CNT && SIInstrInfo::isSBarrierSCCWrite(MI.getOpcode())) {
    if (const MachineOperand *SCCDef =
            MI.findRegisterDefOperand(AMDGPU::SCC, /*TRI=*/nullptr))
      Ops.push_back(SCCDef);
    return;
  }

  if (T == X_CNT) {
    // Without XNACK replay, nothing depends on the registers of a pending
    // address translation (see getOperandCheck).
    if (!hasXCntRegDependencies(TII.getSubtarget()))
      return;
    for (const MachineOperand &Use : MI.all_uses())
      Ops.push_back(&Use);
    return;
  }

  if (T == VA_VDST_RD || T == VA_VDST_WR || T == VM_VSRC) {
    const bool Defs = T == VA_VDST_WR;
    for (const MachineOperand &Op : MI.operands()) {
      if (Op.isReg() && Op.isDef() == Defs &&
          TRI.isVectorRegister(MRI, Op.getReg()))
        Ops.push_back(&Op);
    }
    return;
  }

  const bool VectorOnly = T == LOAD_CNT || T == SAMPLE_CNT || T == BVH_CNT;
  for (const MachineOperand &Def : MI.defs()) {
    if (!VectorOnly || TRI.isVectorRegister(MRI, Def.getReg()))
      Ops.push_back(&Def);
  }
}

void getTrackedRegUnits(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                        const MachineRegisterInfo &MRI, const MachineInstr &MI,
                        InstCounterType T,
                        SmallVectorImpl<MCRegUnit> &RegUnits) {
  RegUnits.clear();
  SmallVector<const MachineOperand *, 4> Tracked;
  getOperandsTrackedByCounter(TII, TRI, MRI, MI, T, Tracked);
  for (const MachineOperand *Op : Tracked) {
    // Same filter as trackedRegsOverlap: only SCC and registers of an
    // allocatable class can carry a dependency.
    const MCRegister Reg = Op->getReg().asMCReg();
    if (!Reg.isValid() ||
        (Reg != AMDGPU::SCC && !TRI.isInAllocatableClass(Reg)))
      continue;
    append_range(RegUnits, TRI.regunits(Reg));
  }
  sortUniqueRegUnits(RegUnits);
}

void getCallAddrRegUnits(const SIInstrInfo &TII, const SIRegisterInfo &TRI,
                         const MachineInstr &Call,
                         SmallVectorImpl<MCRegUnit> &RegUnits) {
  RegUnits.clear();
  const MachineOperand &CallAddrOp = TII.getCalleeOperand(Call);
  if (!CallAddrOp.isReg())
    return;

  // The callee and return address are SGPRs of allocatable classes, so any
  // record writing them has one of their register units.
  append_range(RegUnits, TRI.regunits(CallAddrOp.getReg()));
  if (const MachineOperand *RtnAddrOp =
          TII.getNamedOperand(Call, AMDGPU::OpName::dst))
    append_range(RegUnits, TRI.regunits(RtnAddrOp->getReg()));
  sortUniqueRegUnits(RegUnits);
}

bool WaitcntEventTrackerContext::recordNeedsIdentity(
    const MachineInstr &MI) const {
  // FIXME:
  // On targets where !hasFlatLgkmVMemCountInOrder, we must keep the
  // FLAT instructions that can access both LDS and GLOBAL because
  // they can force us to emit a vmcnt(0) wait.
  // This is not ideal, all we really need to know is whether one
  // is pending or not - we don't need full identity.
  // Can we update the HWEvents set to remove this need ? Same for
  // PointSampleAccel. Another option is to make the tracker a bit more generic;
  // allow us to set additional, opaque flags on top of the HWEvent kind? Then
  // we can mark instructions with interesting properties and leverage that
  // instead.
  return TII.isNonAsyncLdsDmaWrite(MI) || TII.isSMRD(MI) ||
         (!ST.hasFlatLgkmVMemCountInOrder() &&
          TII.mayAccessVMEMAndLDSThroughFlat(MI, IsTgSplit)) ||
         mayUsePointSampleAccel(ST, MI) ||
         SIInstrInfo::isSBarrierSCCWrite(MI.getOpcode());
}

EventTrackerContext::RecordData
WaitcntEventTrackerContext::compute(MachineInstr *MI,
                                    const AMDGPUInstCounter &IC) {
  const HWEvents Events =
      getEventsFor(*MI, ST, IsExpertMode, IsTgSplit) & IC.getEvents();
  // The EventTracker merges records by MachineInstr only, so MI can have at
  // most one event per counter.
  assert(Events.size() == 1 && "MI must have exactly one event on IC");

  const InstCounterType T = IC.getType();
  SmallVector<MCRegUnit, 16> RegUnits;
  getTrackedRegUnits(TII, TRI, MRI, *MI, T, RegUnits);

  // V_WMMA_SCALE instructions use the VOP3PX2 encoding, which the hardware
  // treats as two VOP3P instructions: VA_VDST is incremented twice.
  uint8_t Increment = 1;
  if ((T == VA_VDST_RD || T == VA_VDST_WR) &&
      AMDGPU::getHasMatrixScale(MI->getOpcode()) &&
      ST.hasVOP3PX2IncrementsVaVdstTwice())
    Increment = 2;

  return RecordData(*this, MI, SingleHWEvent::encode(Events),
                    recordNeedsIdentity(*MI), RegUnits, Increment);
}

bool regUnitsOverlap(ArrayRef<MCRegUnit> A, ArrayRef<MCRegUnit> B) {
  assert(is_sorted(A) && is_sorted(B));
  const auto *I = A.begin(), *J = B.begin();
  while (I != A.end() && J != B.end()) {
    if (*I < *J)
      ++I;
    else if (*J < *I)
      ++J;
    else
      return true;
  }
  return false;
}

/// \returns true if \p MI is a memory access that only increments the vector
/// memory counter. Generic FLAT instructions may also access LDS and are
/// excluded.
static bool updatesVMCntOnly(const MachineInstr &MI) {
  return (SIInstrInfo::isVMEM(MI) && !SIInstrInfo::isFLAT(MI)) ||
         SIInstrInfo::isFLATGlobal(MI) || SIInstrInfo::isFLATScratch(MI);
}

/// \returns the events that a VGPR written by the VMEM instruction \p MI is
/// pending on.
static HWEvents getVGPRWriteEvents(const GCNSubtarget &ST,
                                   const SIInstrInfo &TII,
                                   const MachineInstr &MI) {
  HWEvents Events = getSimplifiedVMEMEventsFor(MI, TII);
  if (mayUsePointSampleAccel(ST, MI))
    Events |= HWEvents::VMEM_READ_ACCESS;
  return Events;
}

bool isInOrderVGPRWrite(const GCNSubtarget &ST, const MachineInstr &MI,
                        const MachineInstr &P) {
  assert(updatesVMCntOnly(MI) && ST.hasVmemWriteVgprInOrder());
  // The negation of SIW:2507-2511, per pending write instead of for the union
  // of all pending writes to the register: the old pass waits for every
  // pending write as soon as one of them is not in order.
  //
  // Writes that don't only update VM_CNT (i.e. FLAT) are assumed to be in
  // order, like in the old pass, which does not track their events
  // (SIW:1014-1027). This is an unverified assumption.
  if (!updatesVMCntOnly(P))
    return true;

  // Pending writes of the same VMEM kind as MI land in order with it. Point
  // sample acceleration may turn MI into a plain read, which is only in order
  // with plain reads.
  const SIInstrInfo &TII = *ST.getInstrInfo();
  HWEvents InOrderEvents = getSimplifiedVMEMEventsFor(MI, TII);
  if (mayUsePointSampleAccel(ST, MI))
    InOrderEvents &= HWEvents::VMEM_READ_ACCESS;
  return !(getVGPRWriteEvents(ST, TII, P) - InOrderEvents).any();
}

/// \returns the other 16-bit half of \p Reg if \p Reg is a 16-bit register,
/// or an invalid register otherwise.
static MCRegister getOther16BitHalf(const SIRegisterInfo &TRI, MCRegister Reg) {
  const TargetRegisterClass *RC = TRI.getPhysRegBaseClass(Reg);
  if (!RC || TRI.getRegSizeInBits(*RC) != 16)
    return MCRegister();

  MCRegister Reg32 = TRI.get32BitRegister(Reg);
  return TRI.getSubReg(Reg32,
                       isHi16Reg(Reg, TRI) ? AMDGPU::lo16 : AMDGPU::hi16);
}

namespace {
/// How an operand of MI is checked against the records of a counter.
enum class OperandCheck {
  /// Never conflicts with the counter.
  None,
  /// Against every record.
  Always,
  /// Against every record whose write is not in order with MI's write (see
  /// \ref DependencyQuery::UnlessInOrderWriteUnits).
  UnlessInOrderWrite,
  /// Only against EXP_LDS_ACCESS records (see
  /// \ref DependencyQuery::LDSDirOnlyUnits).
  LDSDirOnly,
};
} // namespace

/// \returns how operand \p Op of \p MI is checked on counter \p IC, based on
/// its register class and use/def role.
static OperandCheck getOperandCheck(const MachineInstr &MI,
                                    const MachineOperand &Op,
                                    const AMDGPUInstCounter &IC,
                                    const GCNSubtarget &ST) {
  const SIInstrInfo &TII = *ST.getInstrInfo();
  const SIRegisterInfo &TRI = *ST.getRegisterInfo();
  const MachineRegisterInfo &MRI = MI.getMF()->getRegInfo();

  // MI does not read its tied source.
  if (Op.isTied() && Op.isUse() && TII.doesNotReadTiedSource(MI))
    return OperandCheck::None;

  const Register Reg = Op.getReg();
  const bool IsVector = TRI.isVectorRegister(MRI, Reg);

  // Implicit VGPR operands of memory instructions only model super-register
  // liveness. Like the old pass, this applies to every counter, X_CNT
  // included (SIW:2489-2490).
  if (IsVector && Op.isImplicit() && MI.mayLoadOrStore())
    return OperandCheck::None;

  // WAR on the registers read by a pending address translation, for any
  // register class (SIW:2534-2535). The translation only needs to complete
  // before its registers are overwritten when XNACK replay may re-read them.
  if (IC.getType() == X_CNT) {
    return Op.isDef() && hasXCntRegDependencies(ST) ? OperandCheck::Always
                                                    : OperandCheck::None;
  }

  if (IsVector) {
    switch (IC.getType()) {
    case VA_VDST_WR:
      // RAW and WAW on a pending VALU write (SIW:2492-2493).
      return OperandCheck::Always;
    case VA_VDST_RD:
    case VM_VSRC:
      // WAR on a pending VALU or VMEM read (SIW:2494-2499).
      return Op.isDef() ? OperandCheck::Always : OperandCheck::None;
    case LOAD_CNT:
    case SAMPLE_CNT:
    case BVH_CNT:
      // RAW always waits. WAW waits unless both writes are guaranteed to land
      // in order (SIW:2507-2519).
      if (Op.isDef() && updatesVMCntOnly(MI) && ST.hasVmemWriteVgprInOrder())
        return OperandCheck::UnlessInOrderWrite;
      return OperandCheck::Always;
    case EXP_CNT:
      // WAR on a locked register. Uses only conflict with LDSDIR loads, whose
      // destination is written asynchronously. This is more precise than the
      // old pass (see DependencyQuery::LDSDirOnlyUnits).
      return Op.isDef() ? OperandCheck::Always : OperandCheck::LDSDirOnly;
    case DS_CNT:
      return OperandCheck::Always;
    default:
      return OperandCheck::None;
    }
  }

  if (Reg == AMDGPU::SCC)
    return IC.getType() == KM_CNT ? OperandCheck::Always : OperandCheck::None;

  // Other (scalar) registers are only written asynchronously by SMEM.
  return IC.getEvents().contains(HWEvents::SMEM_ACCESS) ? OperandCheck::Always
                                                        : OperandCheck::None;
}

/// \returns the register to check on \p IC for operand register \p Reg of
/// \p MI: the enclosing 32-bit VGPR if a 16-bit write may clobber the other
/// half (D16Writes32BitVgpr), else \p Reg.
static MCRegister getRegToCheck(const MachineInstr &MI, MCRegister Reg,
                                const AMDGPUInstCounter &IC,
                                const GCNSubtarget &ST, bool IsExpertMode,
                                bool IsTgSplit) {
  // Port of determineVGPR16Dependency (SIW:1418-1457). With
  // D16Writes32BitVgpr, a 16-bit write may clobber the whole 32-bit VGPR, so
  // the other half is checked too if it has a pending write on IC and either
  // MI is a VALU or MI's events on IC may complete out of order.
  //
  // The "other half has a pending write" condition is not checked: checking
  // the 32-bit register only adds matches against records that write the
  // other half, i.e. exactly when the condition holds.
  const SIInstrInfo &TII = *ST.getInstrInfo();
  const SIRegisterInfo &TRI = *ST.getRegisterInfo();
  const MachineRegisterInfo &MRI = MI.getMF()->getRegInfo();
  if (!ST.hasD16Writes32BitVgpr() || !TRI.isVectorRegister(MRI, Reg))
    return Reg;

  // A register outside of an allocatable class never has a pending write
  // (see trackedRegsOverlap).
  MCRegister OtherHalf = getOther16BitHalf(TRI, Reg);
  if (!OtherHalf || !TRI.isInAllocatableClass(OtherHalf))
    return Reg;

  MCRegister Reg32 = TRI.get32BitRegister(Reg);
  if (TII.isVALU(MI, /*AllowLDSDMA=*/false))
    return Reg32;

  HWEvents Events = getEventsFor(MI, ST, IsExpertMode, IsTgSplit);
  Events &= IC.getEvents();
  return Events.size() > 1 ? Reg32 : Reg;
}

static bool isLDSOrFlatMemOperand(const MachineMemOperand *MMO) {
  unsigned AS = MMO->getAddrSpace();
  return AS == AMDGPUAS::LOCAL_ADDRESS || AS == AMDGPUAS::FLAT_ADDRESS;
}

/// \returns true if \p MI has an LDS or flat memory operand, i.e. may access
/// LDS according to its memory operands. Necessary for
/// \ref mayAccessLDSWrittenByDMA to return true.
static bool hasLDSOrFlatMemOperand(const MachineInstr &MI) {
  return any_of(MI.memoperands(), isLDSOrFlatMemOperand);
}

DependencyQuery DependencyQuery::computeFor(const MachineInstr &MI,
                                            const AMDGPUInstCounter &IC,
                                            const GCNSubtarget &ST,
                                            bool IsExpertMode, bool IsTgSplit) {
  // FIXME: Written by Claude; looks good but needs thorough verif.
  const SIRegisterInfo &TRI = *ST.getRegisterInfo();
  DependencyQuery Q;

  // RAW, WAW and WAR (EXP_CNT) via MI's operands (SIW:2468-2537).
  for (const MachineOperand &Op : MI.operands()) {
    if (!Op.isReg() || !Op.getReg())
      continue;

    const OperandCheck Check = getOperandCheck(MI, Op, IC, ST);
    if (Check == OperandCheck::None)
      continue;

    MCRegister CheckReg = getRegToCheck(MI, Op.getReg().asMCReg(), IC, ST,
                                        IsExpertMode, IsTgSplit);
    // Skip registers that can't overlap anything in trackedRegsOverlap. SCC
    // only overlaps itself, which its register unit handles.
    if (!CheckReg.isValid() ||
        (CheckReg != AMDGPU::SCC && !TRI.isInAllocatableClass(CheckReg)))
      continue;
    assert((CheckReg != AMDGPU::SCC || Check == OperandCheck::Always) &&
           "SCC is only checked against every record");

    switch (Check) {
    case OperandCheck::Always:
      append_range(Q.AlwaysUnits, TRI.regunits(CheckReg));
      break;
    case OperandCheck::UnlessInOrderWrite:
      append_range(Q.UnlessInOrderWriteUnits, TRI.regunits(CheckReg));
      break;
    case OperandCheck::LDSDirOnly:
      append_range(Q.LDSDirOnlyUnits, TRI.regunits(CheckReg));
      break;
    case OperandCheck::None:
      llvm_unreachable("handled above");
    }
  }
  sortUniqueRegUnits(Q.AlwaysUnits);
  sortUniqueRegUnits(Q.UnlessInOrderWriteUnits);
  sortUniqueRegUnits(Q.LDSDirOnlyUnits);

  // We only insert LOAD_CNT waits automatically for instructions that can
  // depend on a previous LDS DMA. We'll precisely check it later, this is just
  // a conservative approximation to avoid doing AA checks if they are not
  // necessary.
  Q.MayDependOnLDSDMA = IC.getType() == LOAD_CNT &&
                        !SIInstrInfo::mayWriteLDSThroughDMA(MI) &&
                        hasLDSOrFlatMemOperand(MI);

  // Same as above but for instructions that can depend on previous SMEM loads.
  if (IC.getEvents().contains(HWEvents::SMEM_ACCESS)) {
    Q.MayDependOnSMEMLoad = any_of(
        MI.memoperands(), [](const auto *MMO) { return MMO->isStore(); });
  }

  return Q;
}

bool mayAccessLDSWrittenByDMA(AAResults *AA, const MachineInstr &MI,
                              const MachineInstr &DMA) {
  bool AccessesLDS = false;
  for (const MachineMemOperand *MMO : MI.memoperands()) {
    if (!isLDSOrFlatMemOperand(MMO))
      continue;
    if (!MMO->getValue() || !MMO->getAAInfo())
      return true;
    AccessesLDS = true;
  }

  return AccessesLDS && MI.mayAlias(AA, DMA, /*UseTBAA=*/true);
}

bool mayStoreToLoadedAddress(const MachineInstr &MI, const MachineInstr &Load) {
  for (const MachineMemOperand *StoreMMO : MI.memoperands()) {
    if (!StoreMMO->isStore())
      continue;
    for (const MachineMemOperand *LoadMMO : Load.memoperands()) {
      if (LoadMMO->isLoad() && !LoadMMO->isInvariant() &&
          LoadMMO->getValue() == StoreMMO->getValue())
        return true;
    }
  }
  return false;
}

//===----------------------------------------------------------------------===//
// Async Marks
//===----------------------------------------------------------------------===//

bool shouldUpdateAsyncMark(const SIInstrInfo &TII, const MachineInstr &MI,
                           InstCounterType T) {
  // Port of SIInsertWaitcnts::shouldUpdateAsyncMark.
  if (SIInstrInfo::usesTENSOR_CNT(MI))
    return T == TENSOR_CNT;
  if (!TII.isAsyncLdsDmaWrite(MI))
    return false;
  if (SIInstrInfo::usesASYNC_CNT(MI))
    return T == ASYNC_CNT;
  return T == LOAD_CNT;
}

unsigned AsyncMark::getSlot(InstCounterType T) {
  switch (T) {
  case LOAD_CNT:
    return 0;
  case ASYNC_CNT:
    return 1;
  case TENSOR_CNT:
    return 2;
  default:
    llvm_unreachable("not an async counter");
  }
}

std::optional<unsigned> AsyncMark::getWaitValue(InstCounterType T,
                                                const EventTracker &ET) const {
  const std::optional<EventTrackerCheckpoint> &CP = CPs[getSlot(T)];
  if (!CP)
    return std::nullopt;
  return ET.getWaitValue(*CP);
}

void AsyncMark::mergeFrom(const AsyncMark &Src, const EventTrackerRebaser &RB,
                          const MachineBasicBlock &Pred) {
  // Keep the youngest checkpoint: max() of the old pass's scores, absent being
  // the identity.
  for (const std::optional<EventTrackerCheckpoint> &SrcCP : Src.CPs) {
    if (!SrcCP)
      continue;
    std::optional<EventTrackerCheckpoint> CP = RB.translate(Pred, *SrcCP);
    if (!CP)
      continue;
    std::optional<EventTrackerCheckpoint> &DstCP =
        CPs[getSlot(CP->getCounter())];
    if (!DstCP || *DstCP < *CP)
      DstCP = CP;
  }
}

bool AsyncMark::hasSameWaitValues(const EventTracker &ET,
                                  const AsyncMark &Other,
                                  const EventTracker &OtherET) const {
  for (InstCounterType T : Counters) {
    if (getWaitValue(T, ET) != Other.getWaitValue(T, OtherET))
      return false;
  }
  return true;
}

bool AsyncMark::isDead(const EventTracker &ET) const {
  for (InstCounterType T : Counters) {
    if (getWaitValue(T, ET))
      return false;
  }
  return true;
}

void AsyncMarkState::clear() {
  NextMark = {};
  Marks.clear();
}

void AsyncMarkState::eraseOldestMarks(unsigned N) {
  Marks.erase(Marks.begin(), Marks.begin() + N);
}

void AsyncMarkState::join(const EventTrackerRebaser &RB,
                          ArrayRef<const AsyncMarkState *> Preds) {
  assert(!is_contained(Preds, this) && "joining into a predecessor");
  clear();

  size_t Size = 0;
  for (const AsyncMarkState *P : Preds)
    Size = std::max(Size, P->Marks.size());
  Size = std::min<size_t>(Size, MaxMarks);
  Marks.resize(Size);

  for (const AsyncMarkState *P : Preds) {
    NextMark.mergeFrom(P->NextMark, RB, *P->MBB);
    // Align by recency, from the back. Marks older than the MaxMarks youngest
    // are dropped.
    ArrayRef<AsyncMark> PredMarks = ArrayRef(P->Marks).take_back(Size);
    const size_t Offset = Size - PredMarks.size();
    for (size_t I = 0; I != PredMarks.size(); ++I)
      Marks[Offset + I].mergeFrom(PredMarks[I], RB, *P->MBB);
  }
}

bool AsyncMarkState::equals(const EventTracker &ET, const AsyncMarkState &Other,
                            const EventTracker &OtherET) const {
  if (Marks.size() != Other.Marks.size() ||
      !NextMark.hasSameWaitValues(ET, Other.NextMark, OtherET))
    return false;
  for (size_t I = 0; I != Marks.size(); ++I) {
    if (!Marks[I].hasSameWaitValues(ET, Other.Marks[I], OtherET))
      return false;
  }
  return true;
}

bool AsyncMarkState::isDead(const EventTracker &ET) const {
  if (!NextMark.isDead(ET))
    return false;
  for (const AsyncMark &Mark : Marks) {
    if (!Mark.isDead(ET))
      return false;
  }
  return true;
}

//===----------------------------------------------------------------------===//
// Reverse Post-Order Utilities
//
// FIXME: Could this go into its own separate file ? e.g. AMDGPURPOUtils.h
//===----------------------------------------------------------------------===//

WaitcntRPOInfo::WaitcntRPOInfo(MachineFunction &MF) {
  DenseSet<MachineBasicBlock *> Seen;
  unsigned RPOIdx = 0;
  for (MachineBasicBlock *MBB :
       ReversePostOrderTraversal<MachineFunction *>(&MF)) {
    Seen.insert(MBB);
    for (MachineBasicBlock *Succ : MBB->successors()) {
      if (Seen.contains(Succ)) {
        RetreatingBlocks.insert(MBB);
        break;
      }
    }
    RPOIndexes[MBB] = RPOIdx++;
    RPO.push_back(MBB);
  }

  assert(RPOIndexes.size() == RPO.size());
}

RPOWorklist::RPOWorklist(const WaitcntRPOInfo &RPO) : RPO(RPO) {
  Worklist.resize(RPO.getNumBlocks(), 1);
}

MachineBasicBlock *RPOWorklist::pop() {
  int Next = Worklist.find_first();
  if (Next == -1)
    return nullptr;

  Worklist[Next] = false;
  return RPO.getFromRPOIndex(Next);
}

void RPOWorklist::push(const MachineBasicBlock *MBB) {
  Worklist[RPO.getRPOIndex(*MBB)] = true;
}

//===----------------------------------------------------------------------===//
// Loop Utils
//===----------------------------------------------------------------------===//

static bool isVMEMOrFlatVMEM(const SIInstrInfo &TII, const MachineInstr &MI) {
  if (SIInstrInfo::isFLAT(MI))
    return TII.mayAccessVMEMThroughFlat(MI);
  return SIInstrInfo::isVMEM(MI);
}

const WaitcntLoopPreheaderInfo::Entry *
WaitcntLoopPreheaderInfo::getPreheaderInfo(const MachineBasicBlock &MBB) const {
  // MBB is outside the loop it preheads: look the loop up via its successor.
  // MBB may itself be inside an outer loop (preheader of an inner loop).
  const MachineBasicBlock *Succ = MBB.getSingleSuccessor();
  if (!Succ)
    return nullptr;

  const MachineLoop *ML = MLI.getLoopFor(Succ);
  if (!ML || ML->getLoopPreheader() != &MBB)
    return nullptr;

  auto It = Entries.find(ML);
  if (It == Entries.end())
    return nullptr;
  return &It->second;
}

void WaitcntLoopPreheaderInfo::init() {
  const GCNSubtarget &ST = MF.getSubtarget<GCNSubtarget>();
  const SIInstrInfo &TII = *ST.getInstrInfo();
  const SIRegisterInfo &TRI = *ST.getRegisterInfo();
  const MachineRegisterInfo &MRI = MF.getRegInfo();

  for (const MachineLoop *ML : MLI.getLoopsInPreorder()) {
    Entry &E = Entries[ML];
    E.HasVMemLoad = false;
    E.HasVMemStore = false;

    // Units written by VMEM loads in the loop. Kept local: only needed to
    // derive LoadedValueUsedInLoop.
    DenseSet<MCRegUnit> VMemLoadDefUnits;

    // DS_CNT flush tracking, only on GFX12+, where
    // DS_CNT is a separate counter. Unlike the VMEM tracking, this depends on
    // the program order.
    //  - TrackSimpleDSOpt: no DS store, and no DS read result used after the
    //    read in the loop body. A use before the read is the prefetch pattern
    //    (value from the previous iteration) and is allowed.
    //  - TrackDSFlushPoint: single-block loop with no DS store. Tracks the
    //    position of the youngest DS read that must complete within an
    //    iteration (the "flush point").
    bool TrackSimpleDSOpt = ST.hasExtendedWaitCounts();
    bool TrackDSFlushPoint = TrackSimpleDSOpt && ML->getNumBlocks() == 1;

    DenseSet<MCRegUnit> DSReadDefUnits;

    // Position of the last DS read writing each unit, counted from the top of
    // the loop.
    DenseMap<MCRegUnit, unsigned> LastDSReadPosition;
    unsigned DSReadPosition = 0;
    unsigned LastDSFlushPosition = 0;

    // RU is used or overwritten: the last DS read writing it, and all older
    // DS reads (FIFO order), must complete within the iteration.
    auto UpdateDSFlushPoint = [&](MCRegUnit RU) {
      if (!TrackDSFlushPoint)
        return;
      if (auto It = LastDSReadPosition.find(RU); It != LastDSReadPosition.end())
        LastDSFlushPosition = std::max(LastDSFlushPosition, It->second);
    };

    for (const MachineBasicBlock *MBB : ML->blocks()) {
      for (const MachineInstr &MI : *MBB) {
        if (MI.isMetaInstruction())
          continue;

        if (isVMEMOrFlatVMEM(TII, MI)) {
          E.HasVMemLoad |= MI.mayLoad();
          E.HasVMemStore |= MI.mayStore();
        }

        // TODO: SIW notes that this could be relaxed when the DS stores are
        // drained before the end of the loop.
        if (SIInstrInfo::isDS(MI) && MI.mayStore()) {
          TrackSimpleDSOpt = false;
          TrackDSFlushPoint = false;
        }

        const bool IsDSRead =
            SIInstrInfo::isDS(MI) && MI.mayLoad() && !MI.mayStore();
        if (IsDSRead)
          ++DSReadPosition;

        // Every vector register use (VGPRs and AGPRs).
        for (const MachineOperand &Op : MI.all_uses()) {
          if (!TRI.isVectorRegister(MRI, Op.getReg()))
            continue;
          for (MCRegUnit RU : TRI.regunits(Op.getReg().asMCReg())) {
            // A DS read result is used in the same iteration.
            if (DSReadDefUnits.contains(RU))
              TrackSimpleDSOpt = false;
            UpdateDSFlushPoint(RU);
            E.UsedVectorUnits.insert(RU);
          }
        }

        // Units defined by VMEM loads.
        if (isVMEMOrFlatVMEM(TII, MI) && MI.mayLoad()) {
          for (const MachineOperand &Op : MI.all_defs()) {
            for (MCRegUnit RU : TRI.regunits(Op.getReg().asMCReg()))
              VMemLoadDefUnits.insert(RU);
          }
        }

        // Units defined by DS reads, and overwrites of pending DS read results
        // by any instruction (flush points).
        if (IsDSRead || TrackDSFlushPoint) {
          for (const MachineOperand &Op : MI.all_defs()) {
            if (!TRI.isVectorRegister(MRI, Op.getReg()))
              continue;
            for (MCRegUnit RU : TRI.regunits(Op.getReg().asMCReg())) {
              UpdateDSFlushPoint(RU);
              if (IsDSRead) {
                DSReadDefUnits.insert(RU);
                if (TrackDSFlushPoint)
                  LastDSReadPosition[RU] = DSReadPosition;
              }
            }
          }
        }
      }
    }

    E.LoadedValueUsedInLoop = any_of(VMemLoadDefUnits, [&](MCRegUnit RU) {
      return E.UsedVectorUnits.contains(RU);
    });

    const bool HasUnflushedDSReads = DSReadPosition > LastDSFlushPosition;
    E.DSFlushCandidate =
        TrackSimpleDSOpt || (TrackDSFlushPoint && HasUnflushedDSReads);
  }
}

//===----------------------------------------------------------------------===//
// VCCZ Utils
//===----------------------------------------------------------------------===//

VCCZRecomputeTracker::VCCZRecomputeTracker(const GCNSubtarget &ST,
                                           const SIInstrInfo &TII)
    : TII(TII), VCCZCorruptionBug(ST.hasReadVCCZBug()),
      VCCZNotUpdatedByPartialWrites(!ST.partialVCCWritesUpdateVCCZ()) {}

bool VCCZRecomputeTracker::visit(const MachineInstr &MI, bool HasPendingSMEM) {
  if (!VCCZCorruptionBug && !VCCZNotUpdatedByPartialWrites)
    return false; // nothing to do

  // An SMEM load may complete at any time and corrupt vccz.
  MustRecomputeVCCZ |= VCCZCorruptionBug && TII.isSMRD(MI);

  // A partial write to vcc does not update vccz on this target.
  // PartialWrite is computed lazily: definesRegister() is not cheap and this
  // runs on every instruction of the function.
  std::optional<bool> PartialWrite;
  auto PartiallyWritesVCC = [&MI] {
    return MI.definesRegister(AMDGPU::VCC_LO, /*TRI=*/nullptr) ||
           MI.definesRegister(AMDGPU::VCC_HI, /*TRI=*/nullptr);
  };

  if (VCCZNotUpdatedByPartialWrites) {
    PartialWrite = PartiallyWritesVCC();
    MustRecomputeVCCZ |= *PartialWrite;
  }

  // A write to vcc clears the flag, unless it may still be corrupted by a
  // pending SMEM load (only possible on targets with the corruption bug).
  if (!HasPendingSMEM || !VCCZCorruptionBug) {
    if (!PartialWrite)
      PartialWrite = PartiallyWritesVCC();
    bool FullWrite =
        !*PartialWrite && MI.definesRegister(AMDGPU::VCC, /*TRI=*/nullptr);
    // vccz is correct after a full write, or after a partial one if the target
    // updates vccz on partial writes.
    if (FullWrite || (!VCCZNotUpdatedByPartialWrites && *PartialWrite))
      MustRecomputeVCCZ = false;
  }

  if (SIInstrInfo::isCBranchVCCZRead(MI) && MustRecomputeVCCZ) {
    MustRecomputeVCCZ = false;
    return true;
  }

  return false;
}

void emitVCCZRecompute(MachineBasicBlock &MBB,
                       MachineBasicBlock::instr_iterator InsertBefore,
                       const GCNSubtarget &ST, const SIInstrInfo &TII,
                       const SIRegisterInfo &TRI) {
  // Any write to vcc updates vccz, so reading vcc and writing it back restores
  // the bit.
  DebugLoc DL = InsertBefore != MBB.instr_end() ? InsertBefore->getDebugLoc()
                                                : DebugLoc();
  BuildMI(MBB, InsertBefore, DL,
          TII.get(ST.isWave32() ? AMDGPU::S_MOV_B32 : AMDGPU::S_MOV_B64),
          TRI.getVCC())
      .addReg(TRI.getVCC());
}

//===----------------------------------------------------------------------===//
// Function-Level Transforms
//===----------------------------------------------------------------------===//

bool removeRedundantSoftXcnts(MachineBasicBlock &MBB, const SIInstrInfo &TII,
                              bool IsTgSplit) {
  if (MBB.size() <= 1)
    return false;

  bool Modified = false;
  // The last atomic RMW with a soft xcnt right before it, in the current
  // sequence.
  MachineInstr *LastAtomicWithSoftXcnt = nullptr;

  for (MachineInstr &MI : drop_begin(MBB)) {
    // A non-LDS access that only loads or only stores ends the sequence.
    bool IsLDS = TII.isDS(MI) ||
                 (TII.isFLAT(MI) && TII.mayAccessLDSThroughFlat(MI, IsTgSplit));
    if (!IsLDS && (MI.mayLoad() ^ MI.mayStore()))
      LastAtomicWithSoftXcnt = nullptr;

    bool IsAtomicRMW =
        SIInstrFlags::isMaybeAtomic(MI) && MI.mayLoad() && MI.mayStore();
    MachineInstr &PrevMI = *MI.getPrevNode();
    if (PrevMI.getOpcode() != AMDGPU::S_WAIT_XCNT_soft || !IsAtomicRMW)
      continue;

    if (LastAtomicWithSoftXcnt) {
      PrevMI.eraseFromParent();
      Modified = true;
    }
    LastAtomicWithSoftXcnt = &MI;
  }
  return Modified;
}

bool insertScalarStoreCacheFlushes(MachineFunction &MF, const GCNSubtarget &ST,
                                   const SIInstrInfo &TII) {
  if (!ST.hasScalarStores())
    return false;

  // Single scan: remember the terminating blocks and whether any scalar store
  // exists.
  SmallVector<MachineBasicBlock *, 4> EndBlocks;
  bool HaveScalarStores = false;
  for (MachineBasicBlock &MBB : MF) {
    for (MachineInstr &MI : MBB) {
      HaveScalarStores |= TII.isScalarStore(MI);
      // A block with two terminators is pushed twice which is harmless because
      // the second visit sees the flush inserted by the first.
      if (MI.getOpcode() == AMDGPU::S_ENDPGM ||
          MI.getOpcode() == AMDGPU::SI_RETURN_TO_EPILOG)
        EndBlocks.push_back(&MBB);
    }
  }
  if (!HaveScalarStores)
    return false;

  bool Modified = false;
  for (MachineBasicBlock *MBB : EndBlocks) {
    // An explicit flush makes later terminators safe until the next scalar
    // store.
    bool SeenDCacheWB = false;
    for (MachineInstr &MI : make_early_inc_range(*MBB)) {
      if (MI.getOpcode() == AMDGPU::S_DCACHE_WB)
        SeenDCacheWB = true;
      else if (TII.isScalarStore(MI))
        SeenDCacheWB = false;

      if ((MI.getOpcode() == AMDGPU::S_ENDPGM ||
           MI.getOpcode() == AMDGPU::SI_RETURN_TO_EPILOG) &&
          !SeenDCacheWB) {
        BuildMI(*MBB, MI, MI.getDebugLoc(), TII.get(AMDGPU::S_DCACHE_WB));
        SeenDCacheWB = true;
        Modified = true;
      }
    }
  }
  return Modified;
}

VGPRDeallocMode getVGPRDeallocMode(const MachineFunction &MF,
                                   const GCNSubtarget &ST,
                                   const SIRegisterInfo &TRI, bool OptNone) {
  if (OptNone)
    return VGPRDeallocMode::None;

  if (MF.getInfo<SIMachineFunctionInfo>()->isDynamicVGPREnabled())
    return VGPRDeallocMode::Dynamic;

  if (ST.getGeneration() < AMDGPUSubtarget::GFX11)
    return VGPRDeallocMode::None;

  // Skip if waveslot limited: only deallocate if calls make
  // the VGPR count unknown, or occupancy is VGPR limited. A short waveslot
  // limited kernel runs slower with the deallocation.
  const MachineRegisterInfo &MRI = MF.getRegInfo();
  if (MF.getFrameInfo().hasCalls() ||
      ST.getOccupancyWithNumVGPRs(
          TRI.getNumUsedPhysRegs(MRI, AMDGPU::VGPR_32RegClass),
          /*IsDynamicVGPR=*/false) < ST.getMaxWavesPerEU())
    return VGPRDeallocMode::Message;
  return VGPRDeallocMode::None;
}

bool emitVGPRDealloc(MachineInstr &EndPgm, VGPRDeallocMode Mode,
                     bool SafeToMessage, const GCNSubtarget &ST,
                     const SIInstrInfo &TII) {
  MachineBasicBlock &MBB = *EndPgm.getParent();
  const DebugLoc &DL = EndPgm.getDebugLoc();
  switch (Mode) {
  case VGPRDeallocMode::None:
    return false;
  case VGPRDeallocMode::Dynamic:
    BuildMI(MBB, EndPgm, DL, TII.get(AMDGPU::S_ALLOC_VGPR)).addImm(0);
    return true;
  case VGPRDeallocMode::Message:
    if (!SafeToMessage)
      return false;
    if (ST.requiresNopBeforeDeallocVGPRs())
      BuildMI(MBB, EndPgm, DL, TII.get(AMDGPU::S_NOP)).addImm(0);
    BuildMI(MBB, EndPgm, DL, TII.get(AMDGPU::S_SENDMSG))
        .addImm(AMDGPU::SendMsg::ID_DEALLOC_VGPRS_GFX11Plus);
    return true;
  }
  llvm_unreachable("covered switch");
}

bool insertEntryFunctionPrologue(MachineFunction &MF, const GCNSubtarget &ST,
                                 const SIInstrInfo &TII) {
  assert(MF.getInfo<SIMachineFunctionInfo>()->isEntryFunction());
  bool Modified = false;
  MachineBasicBlock &EntryBB = MF.front();
  // Everything is inserted before the original first instruction, so the
  // insertions keep their order.
  MachineBasicBlock::instr_iterator InsertPt = EntryBB.instr_begin();

  if (ST.hasWaitXcnt() && ST.isXNACKEnabled()) {
    // Set REPLAY_MODE (bit 25) in MODE register to enable multi-group XNACK
    // replay. This aligns hardware behavior with the X_CNT wait insertion,
    // which assumes multi-group mode.
    const uint64_t RegEncoding =
        Hwreg::HwregEncoding::encode(Hwreg::ID_MODE, 25, 1);
    BuildMI(EntryBB, InsertPt, DebugLoc(), TII.get(AMDGPU::S_SETREG_IMM32_B32))
        .addImm(1)
        .addImm(RegEncoding);
    Modified = true;
  }

  if (ST.hasRequiresInitialUnclausedVmem()) {
    // Hardware entry points must begin with a specific sequence:
    //   S_MOV_B64 S[64:65], 0
    //   V_NOP
    //   GLOBAL_PREFETCH_B8 V0, S[64:65] SCOPE:SCOPE_SE TH:TH_LOAD_RT
    BuildMI(EntryBB, InsertPt, DebugLoc(), TII.get(AMDGPU::S_MOV_B64),
            AMDGPU::SGPR64_SGPR65)
        .addImm(0);
    BuildMI(EntryBB, InsertPt, DebugLoc(), TII.get(AMDGPU::V_NOP_e32));
    BuildMI(EntryBB, InsertPt, DebugLoc(),
            TII.get(AMDGPU::GLOBAL_PREFETCH_B8_SADDR))
        .addReg(AMDGPU::SGPR64_SGPR65)
        .addReg(AMDGPU::VGPR0, RegState::Undef)
        .addImm(0)
        .addImm(CPol::SCOPE_SE | CPol::TH_RT);
    Modified = true;
  }

  return Modified;
}

/// Inserts `S_SETREG_IMM32_B32 SCHED_MODE` before \p I, setting the scheduling
/// mode to expert (2) if \p ExpertMode, else to the default (0).
static void setSchedulingMode(MachineBasicBlock &MBB,
                              MachineBasicBlock::instr_iterator I,
                              bool ExpertMode, const SIInstrInfo &TII) {
  const uint64_t EncodedReg = Hwreg::HwregEncoding::encode(
      Hwreg::ID_SCHED_MODE, Hwreg::HwregOffset::Default, 2);
  BuildMI(MBB, I, DebugLoc(), TII.get(AMDGPU::S_SETREG_IMM32_B32))
      .addImm(ExpertMode ? 2 : 0)
      .addImm(EncodedReg);
}

bool insertExpertSchedulingModeChanges(MachineFunction &MF,
                                       const SIInstrInfo &TII,
                                       const WaitcntRPOInfo &RPO) {
  // Collect first: the insertions after calls would otherwise be visited.
  SmallVector<MachineInstr *, 8> Calls;
  SmallVector<MachineInstr *, 4> Returns;
  for (MachineBasicBlock *MBB : RPO) {
    for (MachineInstr &MI : MBB->instrs()) {
      // Same order of checks as the old pass: calls first (SIW:2393-2397).
      if (MI.isCall())
        Calls.push_back(&MI);
      else if (isFunctionReturn(MI))
        Returns.push_back(&MI);
    }
  }

  MachineBasicBlock &EntryBB = MF.front();
  MachineBasicBlock::instr_iterator I = EntryBB.instr_begin();
  while (I != EntryBB.instr_end() && I->isMetaInstruction())
    ++I;
  setSchedulingMode(EntryBB, I, /*ExpertMode=*/true, TII);

  for (MachineInstr *MI : Calls) {
    MachineBasicBlock &MBB = *MI->getParent();
    setSchedulingMode(MBB, MI->getIterator(), /*ExpertMode=*/false, TII);
    setSchedulingMode(MBB, std::next(MI->getIterator()), /*ExpertMode=*/true,
                      TII);
  }

  for (MachineInstr *MI : Returns)
    setSchedulingMode(*MI->getParent(), MI->getIterator(),
                      /*ExpertMode=*/false, TII);

  return true;
}

} // namespace AMDGPU
} // namespace llvm
