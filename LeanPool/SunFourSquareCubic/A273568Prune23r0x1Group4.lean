/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group4 : List Cut :=
  r0x1Chunk20 ++ r0x1Chunk21 ++ r0x1Chunk22 ++ r0x1Chunk23 ++ r0x1Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group4Mask : Nat :=
  sunMask% [
    "10000003z40/4000000008z11/5000000002000012z17/2z10/900080000000084z19/8z27/e0020",
    "00000040000100400480010000010000001000000001031082801c0000102100000016200000400c",
    "00000180800044221000000002z69/82001008004z19/1023c04280000010002z16/7100000008z2",
    "5/120000200000008z14/1z14/8000100000004029402800000004000000020000000002z13/4020",
    "0820109000d00000080069000402010021e000002z3892/"]

theorem r0x1Group4_checked : removed layer0 (0,4,4) r0x1Group4 = r0x1Group4Mask := by
  simp only [r0x1Group4, removed_append,
    r0x1Chunk20_checked, r0x1Chunk21_checked, r0x1Chunk22_checked, r0x1Chunk23_checked,
    r0x1Chunk24_checked]
  unfold r0x1Group4Mask
  decide +kernel

end Sun273568.Prune23
