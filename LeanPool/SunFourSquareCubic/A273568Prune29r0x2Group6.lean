/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group6 : List Cut :=
  r0x2Chunk30 ++ r0x2Chunk31 ++ r0x2Chunk32 ++ r0x2Chunk33 ++ r0x2Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group6Mask : Nat :=
  sunMask% [
    "804z52/5002110000000020008z18/2z23/8z28/4400000010000000008a0002000000005z23/4z2",
    "9/10840801a4042z10/800100000045c000017dc3410fa00821a8z10/f50504ea0a09b8682541411",
    "c3410000020a0808z119/4z47/201z83/20a000018a0000000008204z7590/"]

theorem r0x2Group6_checked : removed layer0 (1,0,3) r0x2Group6 = r0x2Group6Mask := by
  simp only [r0x2Group6, removed_append,
    r0x2Chunk30_checked, r0x2Chunk31_checked, r0x2Chunk32_checked, r0x2Chunk33_checked,
    r0x2Chunk34_checked]
  unfold r0x2Group6Mask
  decide +kernel

end Sun273568.Prune29
