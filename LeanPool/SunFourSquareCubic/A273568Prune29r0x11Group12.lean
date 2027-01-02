/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch12
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group12 : List Cut :=
  r0x11Chunk60 ++ r0x11Chunk61 ++ r0x11Chunk62 ++ r0x11Chunk63 ++ r0x11Chunk64

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group12Mask : Nat :=
  sunMask% [
    "6z17/1862084z17/2z24/84044060a0001828200000018010110020200c808z15/a282014001011z",
    "13/2080001z18/a020100400020000000280904000000119aa80000003b55z11/120064040404080",
    "80000510410000080004002000000402802025226z26/20041200000062c025034z7987/"]

theorem r0x11Group12_checked : removed layer0 (5,3,3) r0x11Group12 = r0x11Group12Mask := by
  simp only [r0x11Group12, removed_append,
    r0x11Chunk60_checked, r0x11Chunk61_checked, r0x11Chunk62_checked, r0x11Chunk63_checked,
    r0x11Chunk64_checked]
  unfold r0x11Group12Mask
  decide +kernel

end Sun273568.Prune29
