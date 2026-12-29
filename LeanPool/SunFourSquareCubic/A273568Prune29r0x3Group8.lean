/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group8 : List Cut :=
  r0x3Chunk40 ++ r0x3Chunk41 ++ r0x3Chunk42 ++ r0x3Chunk43 ++ r0x3Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group8Mask : Nat :=
  sunMask% [
    "4z14/80000000001303840e6020014z12/40e10380800540001z10/8z14/90640050004000410000",
    "0006000000003z31/4000000001010800000021010000000242z18/20000000002z11/8z24/40002",
    "040000000001002208z36/8z16/2080004z26/4002202a21402a2130140620000000804400000011",
    "az15/3ez12/81c04z72/118z18/18z10/2z76/8z56/2003000008000000200001z8667/"]

theorem r0x3Group8_checked : removed layer0 (1,2,4) r0x3Group8 = r0x3Group8Mask := by
  simp only [r0x3Group8, removed_append,
    r0x3Chunk40_checked, r0x3Chunk41_checked, r0x3Chunk42_checked, r0x3Chunk43_checked,
    r0x3Chunk44_checked]
  unfold r0x3Group8Mask
  decide +kernel

end Sun273568.Prune29
