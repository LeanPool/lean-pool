/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group1 : List Cut :=
  r0x5Chunk5 ++ r0x5Chunk6 ++ r0x5Chunk7 ++ r0x5Chunk8 ++ r0x5Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group1Mask : Nat :=
  sunMask% [
    "8c000000100400000000c200010e01085000000000c002000000000c024004az22/1402404z10/90",
    "84020040000008000004z15/1000084000000020002z16/2028204404z13/4z19/8z20/244000000",
    "00880080000000408z11/12z14/200020144z10/440000000002z10/1104c0800008000000006400",
    "5100040cz15/4cz12/808000009z16/8002000100004000000300804080000000204000018000018",
    "44z15/110238000080002008z622/"]

theorem r0x5Group1_checked : removed layer0 (2,5,5) r0x5Group1 = r0x5Group1Mask := by
  simp only [r0x5Group1, removed_append,
    r0x5Chunk5_checked, r0x5Chunk6_checked, r0x5Chunk7_checked, r0x5Chunk8_checked,
    r0x5Chunk9_checked]
  unfold r0x5Group1Mask
  decide +kernel

end Sun273568.Prune23
