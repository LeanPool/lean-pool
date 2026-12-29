/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group7 : List Cut :=
  r0x4Chunk35 ++ r0x4Chunk36 ++ r0x4Chunk37 ++ r0x4Chunk38

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group7Mask : Nat :=
  sunMask% [
    "280000000108000000000ac080016040012000800az18/58z22/1000000001041800584601000600",
    "4z25/1a6001z18/71013034018000008z18/248201z10/1z10/2z10/8200014008006004z26/6z19",
    "/8c000016140012z5877/"]

theorem r0x4Group7_checked : removed layer0 (2,1,4) r0x4Group7 = r0x4Group7Mask := by
  simp only [r0x4Group7, removed_append,
    r0x4Chunk35_checked, r0x4Chunk36_checked, r0x4Chunk37_checked, r0x4Chunk38_checked]
  unfold r0x4Group7Mask
  decide +kernel

end Sun273568.Prune23
