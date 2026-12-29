/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x6Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group2 : List Cut :=
  r0x6Chunk10 ++ r0x6Chunk11 ++ r0x6Chunk12 ++ r0x6Chunk13 ++ r0x6Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group2Mask : Nat :=
  sunMask% [
    "2a00500000008dz17/10401a0000520302az13/c8841060400000d14120004z39/20022000000000",
    "1z14/802z11/8000000001z25/900051302000000008z20/6810681050208000045066z12/e401z1",
    "3/8z25/a00900004002000001400000008z48/2480018100000408004002z10/1z25/2z19/3z14/2",
    "010002z21/202z18/4z31/8z17/1c01000018022008z1897/"]

theorem r0x6Group2_checked : removed layer0 (3,0,1) r0x6Group2 = r0x6Group2Mask := by
  simp only [r0x6Group2, removed_append,
    r0x6Chunk10_checked, r0x6Chunk11_checked, r0x6Chunk12_checked, r0x6Chunk13_checked,
    r0x6Chunk14_checked]
  unfold r0x6Group2Mask
  decide +kernel

end Sun273568.Prune17
