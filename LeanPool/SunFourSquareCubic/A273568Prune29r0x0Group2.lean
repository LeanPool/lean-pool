/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group2 : List Cut :=
  r0x0Chunk10 ++ r0x0Chunk11 ++ r0x0Chunk12 ++ r0x0Chunk13 ++ r0x0Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group2Mask : Nat :=
  sunMask% [
    "4z23/8z26/1z11/181z50/204208z22/14048z21/72100964241080900400800100210904z10/208",
    "00000002000001000000008z93/4z30/400048z19/180010a100200000023004a0404a0000000001",
    "00000120004z23/a01004000280400808z42/80c2z11/1z26/200000001z50/4z116/4z109/41000",
    "0020100008000000044z16/40000908z37/8z59/2z74/22400000004z14/2z30/1049z45/4000668",
    "0000000c00090000001001z1980/"]

theorem r0x0Group2_checked : removed layer0 (0,1,3) r0x0Group2 = r0x0Group2Mask := by
  simp only [r0x0Group2, removed_append,
    r0x0Chunk10_checked, r0x0Chunk11_checked, r0x0Chunk12_checked, r0x0Chunk13_checked,
    r0x0Chunk14_checked]
  unfold r0x0Group2Mask
  decide +kernel

end Sun273568.Prune29
