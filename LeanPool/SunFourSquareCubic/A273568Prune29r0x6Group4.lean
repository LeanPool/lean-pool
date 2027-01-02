/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group4 : List Cut :=
  r0x6Chunk20 ++ r0x6Chunk21 ++ r0x6Chunk22 ++ r0x6Chunk23 ++ r0x6Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group4Mask : Nat :=
  sunMask% [
    "420082z140/44z55/22z20/40000000001z36/102z86/20048000a001z15/4008z15/az10/480000",
    "0001048000002z11/1000001z21/404140008z12/82z38/28z17/1080004z36/11526z41/1522z10",
    "/108800044000000008z14/5z49/8000000020040000101z21/8z67/68000000051001100000008z",
    "55/22z57/8z19/4000000404000000a004z14/30000008z28/400840080000044z16/1z14/8z32/1",
    "2z36/258080000000014z26/4040000808z15/101z57/2z16/20104000040800008z12/2z3228/"]

theorem r0x6Group4_checked : removed layer0 (3,0,1) r0x6Group4 = r0x6Group4Mask := by
  simp only [r0x6Group4, removed_append,
    r0x6Chunk20_checked, r0x6Chunk21_checked, r0x6Chunk22_checked, r0x6Chunk23_checked,
    r0x6Chunk24_checked]
  unfold r0x6Group4Mask
  decide +kernel

end Sun273568.Prune29
