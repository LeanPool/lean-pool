/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group5 : List Cut :=
  r0x7Chunk25 ++ r0x7Chunk26 ++ r0x7Chunk27 ++ r0x7Chunk28 ++ r0x7Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group5Mask : Nat :=
  sunMask% [
    "2z10/40000000008274480000001022z26/4400000000c025022040004z33/90b10000000010dz37",
    "/858800002c036200000000589880442z31/1202z28/191102440022200000000011z56/4z112/40",
    "cz48/3z15/2z14/100140020128z55/25z24/80004z37/194z11/8z39/400800005z10/140000844",
    "0000040000002z16/21001z46/2z16/4z20/8z52/1z52/404z34/2z37/8z19/8z4565/"]

theorem r0x7Group5_checked : removed layer0 (3,3,5) r0x7Group5 = r0x7Group5Mask := by
  simp only [r0x7Group5, removed_append,
    r0x7Chunk25_checked, r0x7Chunk26_checked, r0x7Chunk27_checked, r0x7Chunk28_checked,
    r0x7Chunk29_checked]
  unfold r0x7Group5Mask
  decide +kernel

end Sun273568.Prune29
