/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group1 : List Cut :=
  r0x1Chunk5 ++ r0x1Chunk6 ++ r0x1Chunk7 ++ r0x1Chunk8 ++ r0x1Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group1Mask : Nat :=
  sunMask% [
    "402z14/8z20/22001z26/40000000028502000000001z12/85020801028z11/40004000000040000",
    "0002084010008401z19/1z14/802z37/2z12/1z42/8z24/8z135/20400000002z87/280000000004",
    "000004008z15/200000020004z13/82021002021z24/1280002000000001z17/a00000200000000c",
    "2804z44/4200002012z20/91408204000008z14/2000082z14/200041z16/41z53/1008z24/11z14",
    "/248001090002z11/20004z12/1z18/1z39/4z27/1001z26/800002z42/1z19/8z205/182z11/9z3",
    "0/182z1554/"]

theorem r0x1Group1_checked : removed layer0 (0,4,4) r0x1Group1 = r0x1Group1Mask := by
  simp only [r0x1Group1, removed_append,
    r0x1Chunk5_checked, r0x1Chunk6_checked, r0x1Chunk7_checked, r0x1Chunk8_checked,
    r0x1Chunk9_checked]
  unfold r0x1Group1Mask
  decide +kernel

end Sun273568.Prune29
