/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group2 : List Cut :=
  r0x0Chunk10 ++ r0x0Chunk11 ++ r0x0Chunk12 ++ r0x0Chunk13 ++ r0x0Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group2Mask : Nat :=
  sunMask% [
    "400000c0800008102102001z95/401az17/34z18/8f600013800008000040000800060001z38/800",
    "0011184408z13/6210010805200000090000202z18/10409800000101a180a000140004d4cz11/14",
    "002080000000100200040102z82/102cz28/58z16/20000000108z36/8z29/100810200001008z28",
    "/1z41/4z86/12z13/8z44/44008200010020000000001z20/414801z2271/"]

theorem r0x0Group2_checked : removed layer0 (0,1,3) r0x0Group2 = r0x0Group2Mask := by
  simp only [r0x0Group2, removed_append,
    r0x0Chunk10_checked, r0x0Chunk11_checked, r0x0Chunk12_checked, r0x0Chunk13_checked,
    r0x0Chunk14_checked]
  unfold r0x0Group2Mask
  decide +kernel

end Sun273568.Prune23
