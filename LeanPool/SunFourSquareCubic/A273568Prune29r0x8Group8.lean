/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group8 : List Cut :=
  r0x8Chunk40 ++ r0x8Chunk41 ++ r0x8Chunk42 ++ r0x8Chunk43 ++ r0x8Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group8Mask : Nat :=
  sunMask% [
    "4000001120002000b0000000c0000004040000001z51/88z22/5000400000100008z53/200000000",
    "142800000100100008z18/4400008z26/4z20/1z21/4000002z27/802z22/2ca2z38/2002z23/241",
    "0000000082z10/1z61/6z42/1z26/2z35/4z17/104a00000000025000010080000000az18/81z86/",
    "4z46/842z43/4210000000250000000005001z14/4z52/8z19/4z34/1z14/206824000000004018z",
    "32/40000000008z62/1z10/808z20/8081000010000002z35/1040000000040210080248z24/2400",
    "43z28/4z7840/"]

theorem r0x8Group8_checked : removed layer0 (4,0,4) r0x8Group8 = r0x8Group8Mask := by
  simp only [r0x8Group8, removed_append,
    r0x8Chunk40_checked, r0x8Chunk41_checked, r0x8Chunk42_checked, r0x8Chunk43_checked,
    r0x8Chunk44_checked]
  unfold r0x8Group8Mask
  decide +kernel

end Sun273568.Prune29
