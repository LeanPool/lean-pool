/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group1 : List Cut :=
  r0x2Chunk5 ++ r0x2Chunk6 ++ r0x2Chunk7 ++ r0x2Chunk8 ++ r0x2Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group1Mask : Nat :=
  sunMask% [
    "601a00002z44/1z49/c000001800002z11/10404000000002028080002180000004z132/20802000",
    "1z14/1300680000000821802000a08410049201z15/84z12/2z20/10000000009z25/40501408000",
    "402000000001z21/1000004002000001z17/200800001088000000008000000004z27/az15/42001",
    "001000508z31/21000200000280600018001000000004z11/220000020892000014084000008z15/",
    "42z45/4z60/8000000000135000008z14/231z1160/"]

theorem r0x2Group1_checked : removed layer0 (1,0,3) r0x2Group1 = r0x2Group1Mask := by
  simp only [r0x2Group1, removed_append,
    r0x2Chunk5_checked, r0x2Chunk6_checked, r0x2Chunk7_checked, r0x2Chunk8_checked,
    r0x2Chunk9_checked]
  unfold r0x2Group1Mask
  decide +kernel

end Sun273568.Prune19
