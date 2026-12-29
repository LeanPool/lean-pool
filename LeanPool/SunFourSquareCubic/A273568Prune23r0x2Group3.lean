/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group3 : List Cut :=
  r0x2Chunk15 ++ r0x2Chunk16 ++ r0x2Chunk17 ++ r0x2Chunk18 ++ r0x2Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group3Mask : Nat :=
  sunMask% [
    "100080004c0091100210000000424000000000101z12/42z26/80020210000001925942180412108",
    "z12/59010040240000000008048z39/24z15/8000000040108z28/252z18/100024081084z17/121",
    "0000000424000000000128z12/4z36/301000000008z44/101z10/402000100018z19/8008z22/60",
    "c8z67/181200000040800248z12/1000000001z39/40500028z24/8z12/2008z31/8z13/10000000",
    "08000000400008z65/4z2621/"]

theorem r0x2Group3_checked : removed layer0 (1,0,3) r0x2Group3 = r0x2Group3Mask := by
  simp only [r0x2Group3, removed_append,
    r0x2Chunk15_checked, r0x2Chunk16_checked, r0x2Chunk17_checked, r0x2Chunk18_checked,
    r0x2Chunk19_checked]
  unfold r0x2Group3Mask
  decide +kernel

end Sun273568.Prune23
