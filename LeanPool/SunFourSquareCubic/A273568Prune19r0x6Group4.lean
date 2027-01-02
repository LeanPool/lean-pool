/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group4 : List Cut :=
  r0x6Chunk20 ++ r0x6Chunk21 ++ r0x6Chunk22 ++ r0x6Chunk23 ++ r0x6Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group4Mask : Nat :=
  sunMask% [
    "100c00004de0740200000810843000184a4008040000a35a95d6c28088091189z14/22f00bc00c90",
    "000007480382040002000000000100020023z22/20000801z93/4z98/5a1004900841250400001cc",
    "00000020a002401z3095/"]

theorem r0x6Group4_checked : removed layer0 (3,0,1) r0x6Group4 = r0x6Group4Mask := by
  simp only [r0x6Group4, removed_append,
    r0x6Chunk20_checked, r0x6Chunk21_checked, r0x6Chunk22_checked, r0x6Chunk23_checked,
    r0x6Chunk24_checked]
  unfold r0x6Group4Mask
  decide +kernel

end Sun273568.Prune19
