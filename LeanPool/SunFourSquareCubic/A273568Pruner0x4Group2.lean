/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group2 : List Cut :=
  r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++ r0x4Chunk13 ++ r0x4Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group2Mask : Nat :=
  sunMask% [
    "11200000000681000000000205000020080001088z15/230000000006580100412z12/c2c7004000",
    "0000d85002212c8022z15/200000002000040000014e2000004800000080100000000102z27/8800",
    "00002z14/20201248z17/2000210002000400008008000000001z11/200004z10/201z46/2200a00",
    "00000800080000000001080000000128000000004140008z49/2z11/181000010204z36/8z11/943",
    "z11/4040000001z11/21z1947/"]

theorem r0x4Group2_checked : removed layer0 (2,1,4) r0x4Group2 = r0x4Group2Mask := by
  simp only [r0x4Group2, removed_append,
    r0x4Chunk10_checked, r0x4Chunk11_checked, r0x4Chunk12_checked, r0x4Chunk13_checked,
    r0x4Chunk14_checked]
  unfold r0x4Group2Mask
  decide +kernel

end Sun273568.Prune17
