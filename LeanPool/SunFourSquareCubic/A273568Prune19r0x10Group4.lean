/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group4 : List Cut :=
  r0x10Chunk20 ++ r0x10Chunk21 ++ r0x10Chunk22 ++ r0x10Chunk23 ++ r0x10Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group4Mask : Nat :=
  sunMask% [
    "64z20/10008004z122/8z39/8f040000000001a08z10/38230401008z27/1z57/8z17/1z25/20500",
    "000000214040000008z12/4008z14/8z15/4z14/42z13/8z64/8800200018z20/1z13/1z20/20048",
    "00041000c00100000a0408cz13/428z12/1444a0000300011100800000000040ez15/10140a00000",
    "00a00044040110002z19/2z19/15008z10/54z21/28z19/18z14/14z18/10040082z25/1z11/4000",
    "0002108z2941/"]

theorem r0x10Group4_checked : removed layer0 (5,2,5) r0x10Group4 = r0x10Group4Mask := by
  simp only [r0x10Group4, removed_append,
    r0x10Chunk20_checked, r0x10Chunk21_checked, r0x10Chunk22_checked, r0x10Chunk23_checked,
    r0x10Chunk24_checked]
  unfold r0x10Group4Mask
  decide +kernel

end Sun273568.Prune19
