//===- AMDGPUWaitcntRewriter.h ----------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTREWRITER_H
#define LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTREWRITER_H

#include "AMDGPUWaitcntUtils.h"
#include "llvm/CodeGen/MachineBasicBlock.h"

namespace llvm {

class GCNSubtarget;
class SIInstrInfo;

namespace AMDGPU {

/// Utility that rewrites the waits before an instruction, taking into account
/// pre-existing waitcnts.
class WaitcntRewriter {
public:
  /// \param ST Subtarget
  /// \param Counters the counters available to the target
  /// \param IsExpertMode whether the function runs in expert scheduling mode.
  /// If set, S_WAITCNT_DEPCTR is a wait instruction (see isWaitInstr), and its
  /// VA_VDST and VM_VSRC fields are rewritten. Its other fields are preserved.
  WaitcntRewriter(const GCNSubtarget &ST, ArrayRef<AMDGPUInstCounter> Counters,
                  bool IsExpertMode);

  /// Rewrites the wait instructions that precede \p It in \p MBB so that they
  /// wait for exactly \p W. Existing wait instructions are reused (if any), and
  /// new ones are inserted right before \p It. If \p It is a VINTERP
  /// instruction, its `waitexp` operand may absorb the EXP_CNT wait instead. If
  /// \p NopAfter, an `S_NOP 0` is also inserted right before \p It. The new
  /// wait instructions get \p DL as their DebugLoc.
  /// \returns true if the MIR changed.
  bool rewrite(MachineBasicBlock &MBB, MachineBasicBlock::instr_iterator It,
               Waitcnt W, bool NopAfter, const DebugLoc &DL);

  /// \returns the wait performed by the wait instructions that precede \p It in
  /// \p MBB, restricted to the available counters.
  /// If \p It is a VINTERP instruction, this also includes the wait from the
  /// `waitexp` operand.
  Waitcnt decodePrecedingWaits(MachineBasicBlock &MBB,
                               MachineBasicBlock::instr_iterator It) const;

private:
  /// \returns \p W without the waits on counters that are not available.
  Waitcnt restrictToCounters(Waitcnt W) const;

  /// Reuses the existing wait instructions in [\p Begin, \p It) for the
  /// counters they can encode, clearing those counters from \p W.
  bool reusePreGFX12(MachineBasicBlock::instr_iterator Begin,
                     MachineBasicBlock::instr_iterator It, Waitcnt &W);
  bool reuseGFX12Plus(MachineBasicBlock::instr_iterator Begin,
                      MachineBasicBlock::instr_iterator It, Waitcnt &W);

  /// Folds the EXP_CNT wait of \p W into the VINTERP at \p It, if any.
  bool foldIntoVINTERP(MachineBasicBlock &MBB,
                       MachineBasicBlock::instr_iterator It, Waitcnt &W);

#ifndef NDEBUG
  /// \returns true if the wait instructions preceding \p It wait for at least
  /// \p Want on every counter.
  bool emitsAtLeast(MachineBasicBlock &MBB,
                    MachineBasicBlock::instr_iterator It,
                    const Waitcnt &Want) const;
#endif

  /// Creates new wait instructions before \p It for all of \p W.
  bool emitPreGFX12(MachineBasicBlock &MBB,
                    MachineBasicBlock::instr_iterator It, const Waitcnt &W,
                    const DebugLoc &DL);
  bool emitGFX12Plus(MachineBasicBlock &MBB,
                     MachineBasicBlock::instr_iterator It, Waitcnt W,
                     const DebugLoc &DL);

  const GCNSubtarget &ST;
  const SIInstrInfo &TII;
  const IsaVersion IV;
  ArrayRef<AMDGPUInstCounter> Counters;
  bool IsExpertMode;
};

} // namespace AMDGPU
} // namespace llvm

#endif // LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTREWRITER_H
