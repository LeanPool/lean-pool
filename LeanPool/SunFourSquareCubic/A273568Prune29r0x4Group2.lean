/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group2 : List Cut :=
  r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++ r0x4Chunk13 ++ r0x4Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group2Mask : Nat :=
  sunMask% [
    "2000044000010000000001422040000200080002z16/5z27/8z58/801z19/a00021z19/800004000",
    "00000108z46/8008z25/40az54/az18/1z48/2z39/404z14/4z12/80014100000000310004z10/10",
    "4z11/11000408002z18/800000808z12/2080004z19/4z54/1z21/20000020000004000000010040",
    "4z21/401a34z14/8020000008z21/202z15/8000088001z22/1820028000200410014020028z27/1",
    "400000006z22/10000002001z15/2z57/808z14/8z25/4210000084z21/20000208001z69/98az16",
    "12/"]

theorem r0x4Group2_checked : removed layer0 (2,1,4) r0x4Group2 = r0x4Group2Mask := by
  simp only [r0x4Group2, removed_append,
    r0x4Chunk10_checked, r0x4Chunk11_checked, r0x4Chunk12_checked, r0x4Chunk13_checked,
    r0x4Chunk14_checked]
  unfold r0x4Group2Mask
  decide +kernel

end Sun273568.Prune29
