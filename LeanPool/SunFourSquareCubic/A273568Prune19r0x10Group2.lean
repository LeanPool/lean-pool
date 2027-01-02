/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group2 : List Cut :=
  r0x10Chunk10 ++ r0x10Chunk11 ++ r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group2Mask : Nat :=
  sunMask% [
    "10000002141400000e0a000140120080020700002000000014z11/10423000000800000000100800",
    "0000002000081050000008806a900001400a0040014d8000a000000041z69/26z37/194000004a00",
    "4000000008z59/1z31/88822000000080000808z11/cz18/2z13/248z10/2a051400800080100002",
    "az11/508z47/2180400000000030ba0008002000000cdz1487/"]

theorem r0x10Group2_checked : removed layer0 (5,2,5) r0x10Group2 = r0x10Group2Mask := by
  simp only [r0x10Group2, removed_append,
    r0x10Chunk10_checked, r0x10Chunk11_checked, r0x10Chunk12_checked, r0x10Chunk13_checked,
    r0x10Chunk14_checked]
  unfold r0x10Group2Mask
  decide +kernel

end Sun273568.Prune19
