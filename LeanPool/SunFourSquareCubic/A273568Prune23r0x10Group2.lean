/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group2 : List Cut :=
  r0x10Chunk10 ++ r0x10Chunk11 ++ r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group2Mask : Nat :=
  sunMask% [
    "8140302406140002z11/401c010000090c080000002410000480808000002000080c080000000001",
    "z24/102z96/40108z12/10424z22/4z23/2482141z11/20040000000008z10/2z10/1400402z10/4",
    "058z15/2z18/110000040000001008400040000000358184000048000000406240020c4z16/44z98",
    "/2z14/844800062400000000112z25/1z18/211000000002200000000201z38/101z26/1z29/4002",
    "z16/8z32/4z1373/"]

theorem r0x10Group2_checked : removed layer0 (5,2,5) r0x10Group2 = r0x10Group2Mask := by
  simp only [r0x10Group2, removed_append,
    r0x10Chunk10_checked, r0x10Chunk11_checked, r0x10Chunk12_checked, r0x10Chunk13_checked,
    r0x10Chunk14_checked]
  unfold r0x10Group2Mask
  decide +kernel

end Sun273568.Prune23
