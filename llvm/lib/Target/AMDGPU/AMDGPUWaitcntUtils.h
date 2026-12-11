//===- AMDGPUWaitcntUtils.h -------------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTUTILS_H
#define LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTUTILS_H

#include "AMDGPUHWEvents.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/Sequence.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Debug.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/TargetParser/AMDGPUTargetParser.h"

namespace llvm {

class Function;
class GCNSubtarget;
class MachineFunction;

namespace AMDGPU {

/// Return whether expert scheduling mode is available and enabled for \p F.
bool isExpertSchedulingMode(const GCNSubtarget &ST, const Function &F);

enum InstCounterType {
  LOAD_CNT = 0, // VMcnt prior to gfx12.
  DS_CNT,       // LKGMcnt prior to gfx12.
  EXP_CNT,      //
  STORE_CNT,    // VScnt in gfx10/gfx11.
  NUM_NORMAL_INST_CNTS,
  SAMPLE_CNT = NUM_NORMAL_INST_CNTS, // gfx12+ only.
  BVH_CNT,                           // gfx12+ only.
  KM_CNT,                            // gfx12+ only.
  X_CNT,                             // gfx1250.
  ASYNC_CNT,                         // gfx1250.
  TENSOR_CNT,                        // gfx1250.
  NUM_EXTENDED_INST_CNTS,
  VA_VDST_RD = NUM_EXTENDED_INST_CNTS, // gfx12+ expert mode only.
  VA_VDST_WR,                          // gfx12+ expert mode only.
  VM_VSRC,                             // gfx12+ expert mode only.
  NUM_EXPERT_INST_CNTS,
  NUM_INST_CNTS = NUM_EXPERT_INST_CNTS
};

StringLiteral getInstCounterName(InstCounterType T);

/// Represents the hardware counter limits for different wait count types.
struct HardwareLimits {
  unsigned LoadcntMax; // Corresponds to Vmcnt prior to gfx12.
  unsigned ExpcntMax;
  unsigned DscntMax;     // Corresponds to LGKMcnt prior to gfx12.
  unsigned StorecntMax;  // Corresponds to VScnt in gfx10/gfx11.
  unsigned SamplecntMax; // gfx12+ only.
  unsigned BvhcntMax;    // gfx12+ only.
  unsigned KmcntMax;     // gfx12+ only.
  unsigned XcntMax;      // gfx1250.
  unsigned AsyncMax;     // gfx1250.
  unsigned TensorcntMax; // gfx1250.
  unsigned VaVdstMax;    // gfx12+ expert mode only.
  unsigned VmVsrcMax;    // gfx12+ expert mode only.

  HardwareLimits() = default;

  /// Initializes hardware limits from ISA version.
  HardwareLimits(const IsaVersion &IV);

  unsigned get(InstCounterType T) const;
};

} // namespace AMDGPU

template <> struct enum_iteration_traits<AMDGPU::InstCounterType> {
  static constexpr bool is_iterable = true;
};

namespace AMDGPU {

// Return an iterator over all counters between LOAD_CNT (the first counter)
// and \c MaxCounter (exclusive, default value yields an enumeration over
// all counters). Defined here so that loops over it can be unrolled and
// vectorized.
inline iota_range<InstCounterType>
inst_counter_types(InstCounterType MaxCounter = NUM_INST_CNTS) {
  return enum_seq(LOAD_CNT, MaxCounter);
}

/// Represents the counter values to wait for in an s_waitcnt instruction.
///
/// Large values (including the maximum possible integer) can be used to
/// represent "don't care" waits.
class Waitcnt {
  std::array<unsigned, NUM_INST_CNTS> Cnt;

public:
  unsigned get(InstCounterType T) const { return Cnt[T]; }
  void set(InstCounterType T, unsigned Val) { Cnt[T] = Val; }

  Waitcnt() { fill(Cnt, ~0u); }
  // Pre-gfx12 constructor.
  Waitcnt(unsigned VmCnt, unsigned ExpCnt, unsigned LgkmCnt, unsigned VsCnt)
      : Waitcnt() {
    Cnt[LOAD_CNT] = VmCnt;
    Cnt[EXP_CNT] = ExpCnt;
    Cnt[DS_CNT] = LgkmCnt;
    Cnt[STORE_CNT] = VsCnt;
  }

  // gfx12+ constructor.
  Waitcnt(unsigned LoadCnt, unsigned ExpCnt, unsigned DsCnt, unsigned StoreCnt,
          unsigned SampleCnt, unsigned BvhCnt, unsigned KmCnt, unsigned XCnt,
          unsigned AsyncCnt, unsigned TensorCnt, unsigned VaVdstRd,
          unsigned VaVdstWr, unsigned VmVsrc)
      : Waitcnt() {
    Cnt[LOAD_CNT] = LoadCnt;
    Cnt[DS_CNT] = DsCnt;
    Cnt[EXP_CNT] = ExpCnt;
    Cnt[STORE_CNT] = StoreCnt;
    Cnt[SAMPLE_CNT] = SampleCnt;
    Cnt[BVH_CNT] = BvhCnt;
    Cnt[KM_CNT] = KmCnt;
    Cnt[X_CNT] = XCnt;
    Cnt[ASYNC_CNT] = AsyncCnt;
    Cnt[TENSOR_CNT] = TensorCnt;
    Cnt[VA_VDST_RD] = VaVdstRd;
    Cnt[VA_VDST_WR] = VaVdstWr;
    Cnt[VM_VSRC] = VmVsrc;
  }

  bool hasWait() const {
    return any_of(Cnt, [](unsigned Val) { return Val != ~0u; });
  }

  bool hasWaitExceptStoreCnt() const {
    for (InstCounterType T : inst_counter_types()) {
      if (T == STORE_CNT)
        continue;
      if (Cnt[T] != ~0u)
        return true;
    }
    return false;
  }

  void add(AMDGPU::InstCounterType T, unsigned Count) {
    set(T, std::min(get(T), Count));
  }

  void clear(AMDGPU::InstCounterType T) { set(T, ~0u); }

  bool hasWaitStoreCnt() const { return Cnt[STORE_CNT] != ~0u; }

  bool hasWaitDepctr() const {
    return Cnt[VA_VDST_RD] != ~0u || Cnt[VA_VDST_WR] != ~0u ||
           Cnt[VM_VSRC] != ~0u;
  }

  Waitcnt combined(const Waitcnt &Other) const {
    // Does the right thing provided self and Other are either both pre-gfx12
    // or both gfx12+.
    Waitcnt Wait;
    for (InstCounterType T : inst_counter_types())
      Wait.Cnt[T] = std::min(Cnt[T], Other.Cnt[T]);
    return Wait;
  }

  void print(raw_ostream &OS) const {
    ListSeparator LS;
    for (InstCounterType T : inst_counter_types())
      OS << LS << getInstCounterName(T) << ": " << Cnt[T];
    if (LS.unused())
      OS << "none";
    OS << '\n';
  }

#if !defined(NDEBUG) || defined(LLVM_ENABLE_DUMP)
  LLVM_DUMP_METHOD void dump() const;
#endif

  bool operator==(const Waitcnt& Other) const {
    for (InstCounterType T : inst_counter_types()) {
      if (Cnt[T] != Other.Cnt[T])
        return false;
    }
    return true;
  }

  bool operator!=(const Waitcnt& Other) const {
    return !(*this == Other);
  }

  friend raw_ostream &operator<<(raw_ostream &OS, const AMDGPU::Waitcnt &Wait) {
    Wait.print(OS);
    return OS;
  }
};

Waitcnt decodeWaitcnt(const IsaVersion &Version, unsigned Encoded);

unsigned encodeWaitcnt(const IsaVersion &Version, const Waitcnt &Decoded);

// The following are only meaningful on targets that support
// S_WAIT_LOADCNT_DSCNT and S_WAIT_STORECNT_DSCNT.

/// \returns Decoded Waitcnt structure from given \p LoadcntDscnt for given
/// isa \p Version.
Waitcnt decodeLoadcntDscnt(const IsaVersion &Version, unsigned LoadcntDscnt);

/// \returns Decoded Waitcnt structure from given \p StorecntDscnt for given
/// isa \p Version.
Waitcnt decodeStorecntDscnt(const IsaVersion &Version, unsigned StorecntDscnt);

/// \returns \p Loadcnt and \p Dscnt components of \p Decoded  encoded as an
/// immediate that can be used with S_WAIT_LOADCNT_DSCNT for given isa
/// \p Version.
unsigned encodeLoadcntDscnt(const IsaVersion &Version, const Waitcnt &Decoded);

/// \returns \p Storecnt and \p Dscnt components of \p Decoded  encoded as an
/// immediate that can be used with S_WAIT_STORECNT_DSCNT for given isa
/// \p Version.
unsigned encodeStorecntDscnt(const IsaVersion &Version, const Waitcnt &Decoded);

/// Determine if \p MI is a gfx12+ single-counter S_WAIT_*CNT instruction,
/// and if so, which counter it is waiting on.
std::optional<AMDGPU::InstCounterType> counterTypeForInstr(unsigned Opcode);

/// TODO: Integrate this further into the compiler to eliminate redundancy.
class AMDGPUInstCounter {
public:
  AMDGPUInstCounter(unsigned Index, InstCounterType Type, unsigned Limit,
                    StringRef Name, HWEvents Events)
      : Index(Index), Type(Type), Limit(Limit), Name(Name), Events(Events) {}

  /// \return the zero-based position of this counter in the result of
  /// getCounters(). This is not the same as getType().
  unsigned getIndex() const { return Index; }

  /// \return the InstCounterType this counter corresponds to.
  /// TODO: InstCounterType should be removed entirely.
  InstCounterType getType() const { return Type; }

  /// \return the hardware limit for this counter, or 0 if it is unknown (e.g.
  /// unknown CPU). This is the maximum number of events in flight: hardware
  /// stalls new instruction issues for this counter while the limit is reached,
  /// to prevent overflow.
  unsigned getLimit() const { return Limit; }

  /// \return the canonical name for this counter on the target.
  StringRef getName() const { return Name; }

  /// \return the set of hardware events tracked by this counter.
  HWEvents getEvents() const { return Events; }

  friend bool operator==(const AMDGPUInstCounter &LHS,
                         const AMDGPUInstCounter &RHS) {
    return LHS.Index == RHS.Index && LHS.Type == RHS.Type &&
           LHS.Limit == RHS.Limit && LHS.Name == RHS.Name &&
           LHS.Events == RHS.Events;
  }

  friend bool operator!=(const AMDGPUInstCounter &LHS,
                         const AMDGPUInstCounter &RHS) {
    return !(LHS == RHS);
  }

private:
  unsigned Index;
  InstCounterType Type;
  unsigned Limit;
  StringRef Name;
  HWEvents Events;
};

/// \return the counters available on \p ST, ordered by index. Counters that
/// do not exist on \p ST are omitted. Expert scheduling mode counters are
/// only included if \p IsExpertMode is set (this is ignored on subtargets
/// without extended wait counts).
SmallVector<AMDGPUInstCounter, NUM_INST_CNTS>
getCounters(const GCNSubtarget &ST, bool IsExpertMode);

/// Same as above, but derives the subtarget and expert scheduling mode from
/// \p MF.
SmallVector<AMDGPUInstCounter, NUM_INST_CNTS>
getCounters(const MachineFunction &MF);

/// \returns the counter of type \p T in \p Counters (typically the result of
/// getCounters()).
/// \pre \p T is available, i.e. present in \p Counters.
const AMDGPUInstCounter &getCounter(InstCounterType T,
                                    ArrayRef<AMDGPUInstCounter> Counters);

/// \returns the type of the counter in \p Counters that tracks \p Event, or
/// nullptr no counter tracks it.
const AMDGPUInstCounter*
getCounterForEvent(HWEvents Event, ArrayRef<AMDGPUInstCounter> Counters);

/// Map from the InstCounterTypes of a target to values of type \p ValueT.
/// Storage is dense: counters that the target does not have take no space.
/// Iteration visits the values in the order of the counters given to the
/// constructor.
template <typename ValueT> class InstCounterMap {
public:
  /// Creates a default-constructed value for each counter of \p Counters.
  explicit InstCounterMap(ArrayRef<AMDGPUInstCounter> Counters) {
    IndexOf.fill(NoIndex);
    Values.reserve(Counters.size());
    for (const AMDGPUInstCounter &IC : Counters) {
      assert(!contains(IC.getType()) && "counter listed twice");
      IndexOf[IC.getType()] = Values.size();
      Values.emplace_back();
    }
  }

  bool contains(InstCounterType T) const { return IndexOf[T] != NoIndex; }

  /// \pre \p T is in the map (asserted).
  ValueT &operator[](InstCounterType T) {
    assert(contains(T) && "counter is not in the map");
    return Values[IndexOf[T]];
  }
  const ValueT &operator[](InstCounterType T) const {
    return const_cast<InstCounterMap &>(*this)[T];
  }

  /// \returns the value of \p T, or nullptr if \p T is not in the map.
  ValueT *getOrNull(InstCounterType T) {
    return contains(T) ? &Values[IndexOf[T]] : nullptr;
  }
  const ValueT *getOrNull(InstCounterType T) const {
    return const_cast<InstCounterMap &>(*this).getOrNull(T);
  }

  unsigned size() const { return Values.size(); }
  auto begin() { return Values.begin(); }
  auto end() { return Values.end(); }
  auto begin() const { return Values.begin(); }
  auto end() const { return Values.end(); }

private:
  static constexpr uint8_t NoIndex = ~uint8_t(0);
  static_assert(NUM_INST_CNTS < NoIndex, "index does not fit in uint8_t");

  /// Index in \ref Values of each InstCounterType, or \ref NoIndex.
  std::array<uint8_t, NUM_INST_CNTS> IndexOf;
  SmallVector<ValueT, 0> Values;
};

} // namespace AMDGPU

} // namespace llvm

#endif // LLVM_LIB_TARGET_AMDGPU_AMDGPUWAITCNTUTILS_H
