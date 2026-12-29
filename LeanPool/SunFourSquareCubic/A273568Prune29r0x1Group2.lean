/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group2 : List Cut :=
  r0x1Chunk10 ++ r0x1Chunk11 ++ r0x1Chunk12 ++ r0x1Chunk13 ++ r0x1Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group2Mask : Nat :=
  sunMask% [
    "42000000009000000001z32/840072052z16/40000001z11/42021z13/201z26/12z19/200020000",
    "0801z50/8z33/2009848800300804e200042080210400e400180810dz28/68652820418z74/2z250",
    "/10204z125/2z17/1z24/8z277/8z33/8000004z59/1014z181/8z33/4z41/40004z53/1z14/8002",
    "z97/1z13/1008z86/4z35/1z26/1z49/1000000200000040000008z112/90000000010az31/15000",
    "0000001400000800000004z58/1008z13/4z43/1z3041/"]

theorem r0x1Group2_checked : removed layer0 (0,4,4) r0x1Group2 = r0x1Group2Mask := by
  simp only [r0x1Group2, removed_append,
    r0x1Chunk10_checked, r0x1Chunk11_checked, r0x1Chunk12_checked, r0x1Chunk13_checked,
    r0x1Chunk14_checked]
  unfold r0x1Group2Mask
  decide +kernel

end Sun273568.Prune29
