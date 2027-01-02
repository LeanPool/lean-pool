/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group4 : List Cut :=
  r0x4Chunk20 ++ r0x4Chunk21 ++ r0x4Chunk22 ++ r0x4Chunk23 ++ r0x4Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group4Mask : Nat :=
  sunMask% [
    "a7000002000008z20/8z37/3a1000040408z39/50005z17/34000000e000a18z15/4181201810000",
    "00004z13/113809f080000000640001e400000000010cz22/18z10/8c00002754000000080008z35",
    "/1z25/2z67/8z21/2z16/50880c0400000088002z11/8z17/1004100020000000028z10/10000000",
    "08400000208z19/800002z30/3104000000200a411z52/640000049z3402/"]

theorem r0x4Group4_checked : removed layer0 (2,1,4) r0x4Group4 = r0x4Group4Mask := by
  simp only [r0x4Group4, removed_append,
    r0x4Chunk20_checked, r0x4Chunk21_checked, r0x4Chunk22_checked, r0x4Chunk23_checked,
    r0x4Chunk24_checked]
  unfold r0x4Group4Mask
  decide +kernel

end Sun273568.Prune23
