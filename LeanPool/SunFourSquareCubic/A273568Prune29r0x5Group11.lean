/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch11
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group11 : List Cut :=
  r0x5Chunk55 ++ r0x5Chunk56 ++ r0x5Chunk57 ++ r0x5Chunk58 ++ r0x5Chunk59

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group11Mask : Nat :=
  sunMask% [
    "48z28/10009z12/24z31/1z26/1z47/8z35/2c000000cz12/20000004008e00020200011dz45/100",
    "000000068004z11/120005000030az20/40e6800000001402z27/8040d0092000001404z15/24000",
    "0008211042z18/1a451z21/80000000800004z10/a00000000088z25/11000014420090000000030",
    "120000400002z33/4z10/220004z11/104001000000080200088800044420100040648z8003/"]

theorem r0x5Group11_checked : removed layer0 (2,5,5) r0x5Group11 = r0x5Group11Mask := by
  simp only [r0x5Group11, removed_append,
    r0x5Chunk55_checked, r0x5Chunk56_checked, r0x5Chunk57_checked, r0x5Chunk58_checked,
    r0x5Chunk59_checked]
  unfold r0x5Group11Mask
  decide +kernel

end Sun273568.Prune29
