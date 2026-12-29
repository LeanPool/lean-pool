/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch12
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group12 : List Cut :=
  r0x5Chunk60 ++ r0x5Chunk61 ++ r0x5Chunk62 ++ r0x5Chunk63 ++ r0x5Chunk64

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group12Mask : Nat :=
  sunMask% [
    "10000004000908000002z21/90084z12/8z21/4z11/4020000000020080424000002001234800000",
    "00010900000004800000000108z11/100001000000001200000008001z21/123018000400000ez10",
    "/448a8z12/80801220000004000202000e8000000014z12/2z14/4248z11/24z15/e34z27/920000",
    "05100c002000680000002z10/18242z22/109080008084z23/84z12/8z32/6080009080000001200",
    "12z8679/"]

theorem r0x5Group12_checked : removed layer0 (2,5,5) r0x5Group12 = r0x5Group12Mask := by
  simp only [r0x5Group12, removed_append,
    r0x5Chunk60_checked, r0x5Chunk61_checked, r0x5Chunk62_checked, r0x5Chunk63_checked,
    r0x5Chunk64_checked]
  unfold r0x5Group12Mask
  decide +kernel

end Sun273568.Prune29
