/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group3 : List Cut :=
  r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group3Mask : Nat :=
  sunMask% [
    "8z24/2z34/80000080400000008220008800080000000024000062000000000808802z11/2000000",
    "220142z11/80420003000022z61/20000000001z87/24110000000004000000102z29/1z19/20408",
    "8000081z19/8z16/2z21/4z10/2z38/100140000000008z32/1z24/c2400000000200009z40/1z11",
    "/8z105/8000000009002z22/2z11/8208z26/24z12/4z39/8cz2522/"]

theorem r0x4Group3_checked : removed layer0 (2,1,4) r0x4Group3 = r0x4Group3Mask := by
  simp only [r0x4Group3, removed_append,
    r0x4Chunk15_checked, r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked]
  unfold r0x4Group3Mask
  decide +kernel

end Sun273568.Prune17
