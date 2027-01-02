/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group5 : List Cut :=
  r0x8Chunk25 ++ r0x8Chunk26 ++ r0x8Chunk27 ++ r0x8Chunk28 ++ r0x8Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group5Mask : Nat :=
  sunMask% [
    "4000000020020400ca904000010984z11/1131011082998002004000090d06340010002340100005",
    "0022002000001040008z23/800018c2z27/308081304z12/42001080060808400348904000000130",
    "061000040800020000800404408000000000213201z12/e09ca000001000c0cz4567/"]

theorem r0x8Group5_checked : removed layer0 (4,0,4) r0x8Group5 = r0x8Group5Mask := by
  simp only [r0x8Group5, removed_append,
    r0x8Chunk25_checked, r0x8Chunk26_checked, r0x8Chunk27_checked, r0x8Chunk28_checked,
    r0x8Chunk29_checked]
  unfold r0x8Group5Mask
  decide +kernel

end Sun273568.Prune23
