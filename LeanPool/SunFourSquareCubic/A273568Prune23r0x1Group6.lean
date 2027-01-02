/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group6 : List Cut :=
  r0x1Chunk30 ++ r0x1Chunk31 ++ r0x1Chunk32

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group6Mask : Nat :=
  sunMask% [
    "2111z31/8a8z14/540000000500201000101z49/40000008z27/81000000000402400008008002z2",
    "3/4z13/4z16/8084z96/400000000401z42/42008040180000081z34/az34/800000800040000000",
    "0408z44/2z10/1z31/100a04z10/28001z11/1080004010012008z19/2z11/101z17/10004004z55",
    "16/"]

theorem r0x1Group6_checked : removed layer0 (0,4,4) r0x1Group6 = r0x1Group6Mask := by
  simp only [r0x1Group6, removed_append,
    r0x1Chunk30_checked, r0x1Chunk31_checked, r0x1Chunk32_checked]
  unfold r0x1Group6Mask
  decide +kernel

end Sun273568.Prune23
