/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group3 : List Cut :=
  r0x8Chunk15 ++ r0x8Chunk16 ++ r0x8Chunk17 ++ r0x8Chunk18 ++ r0x8Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group3Mask : Nat :=
  sunMask% [
    "2000408z14/8z74/2z31/8z19/2z12/400104008z15/60000800008002z10/400000000324z27/40",
    "0000000018000000904z13/8z30/20008z14/4z14/4z35/24z15/1z45/c0040000100000021z11/8",
    "00002000004z29/440004z23/10000000420001z34/2z14/18z116/2z34/4z21/104z11/442z10/1",
    "000001z12/484z34/4000002000000010004200801000000001z30/c00004100004002204418z12/",
    "3z13/5z22/44z44/41z12/2z11/1z10/3z18/8z33/8z34/82208z30/5040000008000011z35/111z",
    "11/14z16/10200001z35/8z22/3z2713/"]

theorem r0x8Group3_checked : removed layer0 (4,0,4) r0x8Group3 = r0x8Group3Mask := by
  simp only [r0x8Group3, removed_append,
    r0x8Chunk15_checked, r0x8Chunk16_checked, r0x8Chunk17_checked, r0x8Chunk18_checked,
    r0x8Chunk19_checked]
  unfold r0x8Group3Mask
  decide +kernel

end Sun273568.Prune23
