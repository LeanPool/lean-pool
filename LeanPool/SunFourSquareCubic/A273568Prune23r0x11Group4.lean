/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group4 : List Cut :=
  r0x11Chunk20 ++ r0x11Chunk21 ++ r0x11Chunk22 ++ r0x11Chunk23 ++ r0x11Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group4Mask : Nat :=
  sunMask% [
    "100011z23/4z31/80094000451021040000210010001000000002401088400000508000002000002",
    "z19/4004z21/10002z23/4000000800002z26/801z12/44800414z17/1420500004z15/860200000",
    "cz14/41z17/10200a01405351182001008800000044100000828018004z11/10050088008060028z",
    "14/100080000030100000000040004z18/1000074029z10/1402140084004z4382/"]

theorem r0x11Group4_checked : removed layer0 (5,3,3) r0x11Group4 = r0x11Group4Mask := by
  simp only [r0x11Group4, removed_append,
    r0x11Chunk20_checked, r0x11Chunk21_checked, r0x11Chunk22_checked, r0x11Chunk23_checked,
    r0x11Chunk24_checked]
  unfold r0x11Group4Mask
  decide +kernel

end Sun273568.Prune23
