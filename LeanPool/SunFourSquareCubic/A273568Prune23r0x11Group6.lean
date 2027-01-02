/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group6 : List Cut :=
  r0x11Chunk30 ++ r0x11Chunk31 ++ r0x11Chunk32 ++ r0x11Chunk33 ++ r0x11Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group6Mask : Nat :=
  sunMask% [
    "4z11/8z13/c0000040100000000108c042z11/1800002z10/41z12/24000000040000000100100az",
    "14/2z20/400200100102000000004000088z17/600000400004z19/1400c00800000000081808c30",
    "08400000000066010684z10/1z17/8008z11/1z29/4z29/8z40/80002200618840000419z16/2420",
    "0000700000002009e20000851004058042360008b0000c00002000080006z27/1100000004z5452/"]

theorem r0x11Group6_checked : removed layer0 (5,3,3) r0x11Group6 = r0x11Group6Mask := by
  simp only [r0x11Group6, removed_append,
    r0x11Chunk30_checked, r0x11Chunk31_checked, r0x11Chunk32_checked, r0x11Chunk33_checked,
    r0x11Chunk34_checked]
  unfold r0x11Group6Mask
  decide +kernel

end Sun273568.Prune23
