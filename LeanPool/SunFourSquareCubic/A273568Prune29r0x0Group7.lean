/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group7 : List Cut :=
  r0x0Chunk35 ++ r0x0Chunk36 ++ r0x0Chunk37 ++ r0x0Chunk38 ++ r0x0Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group7Mask : Nat :=
  sunMask% [
    "88020000000014a1000c05d03511c000000a8fe0011c00000201z10/2100000007c0006828304z19",
    "/2000018800102z15/50cz51/8000100000020004z58/c040000010000808001z63/488z33/8z11/",
    "4z39/102401z15/b300001z28/12000802220018z26/40008z48/8z34/400000002z52/4z97/81z1",
    "0/41z44/110000020c00802z75/1z52/10009z20/4z6702/"]

theorem r0x0Group7_checked : removed layer0 (0,1,3) r0x0Group7 = r0x0Group7Mask := by
  simp only [r0x0Group7, removed_append,
    r0x0Chunk35_checked, r0x0Chunk36_checked, r0x0Chunk37_checked, r0x0Chunk38_checked,
    r0x0Chunk39_checked]
  unfold r0x0Group7Mask
  decide +kernel

end Sun273568.Prune29
