/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group6 : List Cut :=
  r0x4Chunk30 ++ r0x4Chunk31 ++ r0x4Chunk32 ++ r0x4Chunk33 ++ r0x4Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group6Mask : Nat :=
  sunMask% [
    "10008022z36/141z17/4000024000000000803008z18/2bz19/800000002z68/8z60/8c000006z12",
    "/2z18/192z20/440180000000030022009z25/48z24/2d600000001a400004090006004z42/10600",
    "000001008180040000240408z19/50800000105z11/44z13/14z14/21z18/8e00000001000080000",
    "0000040032z26/80cz28/846000000004200000030000004z29/401100188z27/10000000068z42/",
    "5001z25/401z5028/"]

theorem r0x4Group6_checked : removed layer0 (2,1,4) r0x4Group6 = r0x4Group6Mask := by
  simp only [r0x4Group6, removed_append,
    r0x4Chunk30_checked, r0x4Chunk31_checked, r0x4Chunk32_checked, r0x4Chunk33_checked,
    r0x4Chunk34_checked]
  unfold r0x4Group6Mask
  decide +kernel

end Sun273568.Prune23
