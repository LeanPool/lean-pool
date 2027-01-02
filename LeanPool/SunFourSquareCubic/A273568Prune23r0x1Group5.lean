/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group5 : List Cut :=
  r0x1Chunk25 ++ r0x1Chunk26 ++ r0x1Chunk27 ++ r0x1Chunk28 ++ r0x1Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group5Mask : Nat :=
  sunMask% [
    "20200000018044000000180800000000681a000100d0060000040010101000021080004000000008",
    "az20/1z10/3000001401008z18/10008003z17/2cz10/108z21/40404000000008z33/8z111/1000",
    "0620491024102z13/9z13/100000000080040000000002z65/15000000000a0000204080004z18/4",
    "z30/1041008008082z13/4000001z37/40028z15/2z20/800000000a1z32/48z16/21z10/1z32/90",
    "04z16/1z43/2z46/1z24/1z12/2z18/8000000202002z14/80002z13/1cz4515/"]

theorem r0x1Group5_checked : removed layer0 (0,4,4) r0x1Group5 = r0x1Group5Mask := by
  simp only [r0x1Group5, removed_append,
    r0x1Chunk25_checked, r0x1Chunk26_checked, r0x1Chunk27_checked, r0x1Chunk28_checked,
    r0x1Chunk29_checked]
  unfold r0x1Group5Mask
  decide +kernel

end Sun273568.Prune23
