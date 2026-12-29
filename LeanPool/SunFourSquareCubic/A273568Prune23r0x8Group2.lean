/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group2 : List Cut :=
  r0x8Chunk10 ++ r0x8Chunk11 ++ r0x8Chunk12 ++ r0x8Chunk13 ++ r0x8Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group2Mask : Nat :=
  sunMask% [
    "2z38/9812z10/a44024004098020033z15/4002002z35/400004000000100001z20/401z12/10101",
    "z23/200001004z58/3100000018z50/2z99/88002020408z18/204010404z37/111z20/124z13/80",
    "800000008z12/8000000021z12/1000000881420040000000100000100001005z24/48z35/9z11/2",
    "0001z13/5848010400000004240012z17/82z37/2000001004z20/8000001z51/804001z104/2048",
    "400000001z16/20000010008500000010000000100000401000002z1644/"]

theorem r0x8Group2_checked : removed layer0 (4,0,4) r0x8Group2 = r0x8Group2Mask := by
  simp only [r0x8Group2, removed_append,
    r0x8Chunk10_checked, r0x8Chunk11_checked, r0x8Chunk12_checked, r0x8Chunk13_checked,
    r0x8Chunk14_checked]
  unfold r0x8Group2Mask
  decide +kernel

end Sun273568.Prune23
