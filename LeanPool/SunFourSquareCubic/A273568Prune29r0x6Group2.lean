/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group2 : List Cut :=
  r0x6Chunk10 ++ r0x6Chunk11 ++ r0x6Chunk12 ++ r0x6Chunk13 ++ r0x6Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group2Mask : Nat :=
  sunMask% [
    "80000010208000010400000000080001400000000028002z26/24008020000040000128800888z19",
    "/2z11/842000210000001008000000002140028028z29/800500000000028z23/4z85/1402z10/8z",
    "63/52z57/4z26/80084080000000148200004008z13/2004008180000000020802z12/10001z17/2",
    "z27/600000008405z17/400001z24/1a008z11/200000000020000000008228z15/2012001012000",
    "0240000000023000000004600018z11/4002z92/40100000220004z52/102z54/900000001z1433/"]

theorem r0x6Group2_checked : removed layer0 (3,0,1) r0x6Group2 = r0x6Group2Mask := by
  simp only [r0x6Group2, removed_append,
    r0x6Chunk10_checked, r0x6Chunk11_checked, r0x6Chunk12_checked, r0x6Chunk13_checked,
    r0x6Chunk14_checked]
  unfold r0x6Group2Mask
  decide +kernel

end Sun273568.Prune29
