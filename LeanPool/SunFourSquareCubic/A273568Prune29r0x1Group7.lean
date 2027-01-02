/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group7 : List Cut :=
  r0x1Chunk35 ++ r0x1Chunk36

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group7Mask : Nat :=
  sunMask% [
    "820380000000004029z30/1z11/1500000000014000008012z52/10002z20/8z75/2z13/4z65/200",
    "4z20/11042z14/821z18/84z19/408z24/1z9345/"]

theorem r0x1Group7_checked : removed layer0 (0,4,4) r0x1Group7 = r0x1Group7Mask := by
  simp only [r0x1Group7, removed_append,
    r0x1Chunk35_checked, r0x1Chunk36_checked]
  unfold r0x1Group7Mask
  decide +kernel

end Sun273568.Prune29
