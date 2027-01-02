/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group5 : List Cut :=
  r0x11Chunk25 ++ r0x11Chunk26 ++ r0x11Chunk27 ++ r0x11Chunk28 ++ r0x11Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group5Mask : Nat :=
  sunMask% [
    "40000140900404z13/4000000040000004008z35/1ee000000002a04402008100040100000818z18",
    "/2z13/707000000600000040008001080d000000404z11/40004z57/208z14/2z11/200000104z33",
    "/400000000102z58/3z13/105z13/14000004002004z47/2800020080188080002008000000001z1",
    "0/41z10/az18/1000200001z13/2004f80510888600001024z11/900008003c0039c2z3514/"]

theorem r0x11Group5_checked : removed layer0 (5,3,3) r0x11Group5 = r0x11Group5Mask := by
  simp only [r0x11Group5, removed_append,
    r0x11Chunk25_checked, r0x11Chunk26_checked, r0x11Chunk27_checked, r0x11Chunk28_checked,
    r0x11Chunk29_checked]
  unfold r0x11Group5Mask
  decide +kernel

end Sun273568.Prune19
