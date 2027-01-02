/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group9 : List Cut :=
  r0x9Chunk45 ++ r0x9Chunk46 ++ r0x9Chunk47 ++ r0x9Chunk48 ++ r0x9Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group9Mask : Nat :=
  sunMask% [
    "800000010252z29/29z16/2z17/8000000002000004z34/208z21/4z18/14z22/2z22/4002000020",
    "22008004z29/4401z32/401z11/4z11/a00000004040004z32/8z23/21z20/8z14/1400800009012",
    "00801z12/20000000004840002124z12/124z18/2z111/2004000008z19/8z17/204z20/101z13/8",
    "5z14/2140010000008050000000003080000100818z19/cz31/84z44/40800003000010012001000",
    "4z22/210000440000000002z15/4z11/2000004z147/ez36/400000000030001z90/8z8534/"]

theorem r0x9Group9_checked : removed layer0 (4,1,2) r0x9Group9 = r0x9Group9Mask := by
  simp only [r0x9Group9, removed_append,
    r0x9Chunk45_checked, r0x9Chunk46_checked, r0x9Chunk47_checked, r0x9Chunk48_checked,
    r0x9Chunk49_checked]
  unfold r0x9Group9Mask
  decide +kernel

end Sun273568.Prune29
