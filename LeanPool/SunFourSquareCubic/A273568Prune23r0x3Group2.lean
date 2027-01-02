/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group2 : List Cut :=
  r0x3Chunk10 ++ r0x3Chunk11 ++ r0x3Chunk12 ++ r0x3Chunk13 ++ r0x3Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group2Mask : Nat :=
  sunMask% [
    "1000005000002800880011z11/84100008z14/a0004z21/1z20/24c04z19/1z10/20100001800804",
    "0080000501z15/8090000000014c000az12/2000000900000080000001z11/120002z16/86z12/c0",
    "1z16/802z17/48ez13/8ez11/1z13/3002z22/4098100000240800878z11/fz13/40100401020200",
    "00000001000009z41/8080000002z26/4z18/6z34/4000008z29/200000004z13/2z26/842z24/44",
    "0204029024z1806/"]

theorem r0x3Group2_checked : removed layer0 (1,2,4) r0x3Group2 = r0x3Group2Mask := by
  simp only [r0x3Group2, removed_append,
    r0x3Chunk10_checked, r0x3Chunk11_checked, r0x3Chunk12_checked, r0x3Chunk13_checked,
    r0x3Chunk14_checked]
  unfold r0x3Group2Mask
  decide +kernel

end Sun273568.Prune23
