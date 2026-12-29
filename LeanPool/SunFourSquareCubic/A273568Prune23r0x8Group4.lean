/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group4 : List Cut :=
  r0x8Chunk20 ++ r0x8Chunk21 ++ r0x8Chunk22 ++ r0x8Chunk23 ++ r0x8Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group4Mask : Nat :=
  sunMask% [
    "9c0081021z16/200001102z18/88108z21/2000022288z30/8z12/2000000004005000000200208z",
    "16/11020000002z11/10101z10/40000010000884022214088z15/40220000a000d0204002044z17",
    "/4000000009z28/2z18/8z12/8002080010c2000000218a00040120400400000040420000a004800",
    "025048800000000081a420008z11/2028000a4z12/6z10/102020023000040001z4069/"]

theorem r0x8Group4_checked : removed layer0 (4,0,4) r0x8Group4 = r0x8Group4Mask := by
  simp only [r0x8Group4, removed_append,
    r0x8Chunk20_checked, r0x8Chunk21_checked, r0x8Chunk22_checked, r0x8Chunk23_checked,
    r0x8Chunk24_checked]
  unfold r0x8Group4Mask
  decide +kernel

end Sun273568.Prune23
