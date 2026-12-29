/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group6 : List Cut :=
  r0x0Chunk30 ++ r0x0Chunk31 ++ r0x0Chunk32 ++ r0x0Chunk33 ++ r0x0Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group6Mask : Nat :=
  sunMask% [
    "84241606904000000108000104z16/10000004009000020800004z38/244z10/1z22/44z10/2z56/",
    "1z27/4z31/40000004z119/c08z17/20400000200007c8502790a00e4281321409210084281z10/5",
    "02z14/81z14/100040400000008000000000202z31/8z32/4z26/804010001z22/46289z12/c512z",
    "13/11448281z10/22400008000002z5984/"]

theorem r0x0Group6_checked : removed layer0 (0,1,3) r0x0Group6 = r0x0Group6Mask := by
  simp only [r0x0Group6, removed_append,
    r0x0Chunk30_checked, r0x0Chunk31_checked, r0x0Chunk32_checked, r0x0Chunk33_checked,
    r0x0Chunk34_checked]
  unfold r0x0Group6Mask
  decide +kernel

end Sun273568.Prune29
