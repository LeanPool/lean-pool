/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group6 : List Cut :=
  r0x1Chunk30 ++ r0x1Chunk31 ++ r0x1Chunk32 ++ r0x1Chunk33 ++ r0x1Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group6Mask : Nat :=
  sunMask% [
    "8018000003z49/cz32/4002z21/4z70/2801z95/208z11/2z24/4z30/2z77/2z52/108z27/1002z7",
    "1/12000000c02z12/1408204000008000000001z19/50010044004010000000002008z20/4z32/4z",
    "10/8z19/30008z20/23048z14/40000803048z12/4020010880100001z27/10000004001z12/5000",
    "08420020100181001z21/c0004z20/1z80/1081008004z150/60284z13/200890002z26/18200000",
    "410008012z88/208z10/4z48/8z58/24z10/1z16/1z43/11z36/8z7744/"]

theorem r0x1Group6_checked : removed layer0 (0,4,4) r0x1Group6 = r0x1Group6Mask := by
  simp only [r0x1Group6, removed_append,
    r0x1Chunk30_checked, r0x1Chunk31_checked, r0x1Chunk32_checked, r0x1Chunk33_checked,
    r0x1Chunk34_checked]
  unfold r0x1Group6Mask
  decide +kernel

end Sun273568.Prune29
