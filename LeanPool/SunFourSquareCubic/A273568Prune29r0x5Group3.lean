/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group3 : List Cut :=
  r0x5Chunk15 ++ r0x5Chunk16 ++ r0x5Chunk17 ++ r0x5Chunk18 ++ r0x5Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group3Mask : Nat :=
  sunMask% [
    "2060008c0000001000018z12/200000001z25/4180a90160204z19/9001000000005481081z12/2z",
    "14/29000020004z20/820060008018z15/808z12/802100002z11/4z45/106002801840b00000004",
    "011800023z12/108160102cz19/406z10/80003z20/2080000080005z10/2z73/122z24/1z41/88z",
    "10/4z32/c4000088000000000184z22/1z47/8202z21/100000800001200000000011z24/1001000",
    "002z2321/"]

theorem r0x5Group3_checked : removed layer0 (2,5,5) r0x5Group3 = r0x5Group3Mask := by
  simp only [r0x5Group3, removed_append,
    r0x5Chunk15_checked, r0x5Chunk16_checked, r0x5Chunk17_checked, r0x5Chunk18_checked,
    r0x5Chunk19_checked]
  unfold r0x5Group3Mask
  decide +kernel

end Sun273568.Prune29
