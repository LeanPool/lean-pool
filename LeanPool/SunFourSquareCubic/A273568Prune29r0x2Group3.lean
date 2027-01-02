/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group3 : List Cut :=
  r0x2Chunk15 ++ r0x2Chunk16 ++ r0x2Chunk17 ++ r0x2Chunk18 ++ r0x2Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group3Mask : Nat :=
  sunMask% [
    "44z42/80028z10/2z41/800400000000020000082z14/2z16/8024002z44/24000100084z15/6200",
    "8744z10/44z11/482z10/800a204150008z31/200008z10/1000004z51/800002z38/2z16/84z68/",
    "80c54z21/211z34/1150048z10/7000101z231/8000000040002z14/80004000008z59/8000022z1",
    "9/1020000800400000010000000082z33/8z23/8200008002z20/1z20/1z29/2001z32/148004000",
    "200010000208z17/4000022z12/8z22/11020002080000000b000082z3588/"]

theorem r0x2Group3_checked : removed layer0 (1,0,3) r0x2Group3 = r0x2Group3Mask := by
  simp only [r0x2Group3, removed_append,
    r0x2Chunk15_checked, r0x2Chunk16_checked, r0x2Chunk17_checked, r0x2Chunk18_checked,
    r0x2Chunk19_checked]
  unfold r0x2Group3Mask
  decide +kernel

end Sun273568.Prune29
