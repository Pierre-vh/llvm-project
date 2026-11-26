; Checks that the pass doesn't crash with an unknown CPU.
; RUN: llc -mtriple=amdgpu12.50-amd-amdhsa -mcpu=invalid -enable-new-insertwaitcnts -filetype=null %s

define amdgpu_kernel void @foo() {
  ret void
}
