/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group2 : List Cut :=
  r0x7Chunk10 ++ r0x7Chunk11 ++ r0x7Chunk12 ++ r0x7Chunk13 ++ r0x7Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group2Mask : Nat :=
  sunMask% [
    "1z26/403808006z37/3001z20/4100401414048800000020202c4000000174122z11/52200130000",
    "00003020500004162108009000000002000000220110800000000020080020000000004011z24/70",
    "00000000600008z10/88z29/100021000002101z24/8z47/101z12/404z12/80600c000000000301",
    "60101z21/84z17/8000002z22/1000000000840049140889d8z11/8z1822/"]

theorem r0x7Group2_checked : removed layer0 (3,3,5) r0x7Group2 = r0x7Group2Mask := by
  simp only [r0x7Group2, removed_append,
    r0x7Chunk10_checked, r0x7Chunk11_checked, r0x7Chunk12_checked, r0x7Chunk13_checked,
    r0x7Chunk14_checked]
  unfold r0x7Group2Mask
  decide +kernel

end Sun273568.Prune29
