/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group7 : List Cut :=
  r0x5Chunk35 ++ r0x5Chunk36 ++ r0x5Chunk37

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group7Mask : Nat :=
  sunMask% [
    "4z60/108040000000005z10/1z42/10000800004z72/44z39/1z77/20003z15/640000000002z110",
    "/2z13/19000308z14/c02z12/4a201z13/4z134/202z32/1z39/5z31/4z14/2z14/20002z11/1000",
    "4z45/1z30/4z11/402z15/1z88/220001z18/44z24/800002z80/2003018400101z22/1z4925/"]

theorem r0x5Group7_checked : removed layer0 (2,5,5) r0x5Group7 = r0x5Group7Mask := by
  simp only [r0x5Group7, removed_append,
    r0x5Chunk35_checked, r0x5Chunk36_checked, r0x5Chunk37_checked]
  unfold r0x5Group7Mask
  decide +kernel

end Sun273568.Prune23
