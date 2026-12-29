/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group9 : List Cut :=
  r0x6Chunk45 ++ r0x6Chunk46 ++ r0x6Chunk47 ++ r0x6Chunk48 ++ r0x6Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group9Mask : Nat :=
  sunMask% [
    "842c1008428z27/4216z38/85az12/b0000000cz48/904z25/2z69/41z33/48z13/2z58/4z10/2z1",
    "3/80200308000000020000041001z45/4z25/4z24/1002z33/102z65/408000a00000040018z14/1",
    "00000c20002242000020400044z28/44z10/140000000280008z32/104002460400204z34/48cz46",
    "/1180000400020000008282a888z22/820000000001z22/804420460000022z17/8z12/140001z83",
    "61/"]

theorem r0x6Group9_checked : removed layer0 (3,0,1) r0x6Group9 = r0x6Group9Mask := by
  simp only [r0x6Group9, removed_append,
    r0x6Chunk45_checked, r0x6Chunk46_checked, r0x6Chunk47_checked, r0x6Chunk48_checked,
    r0x6Chunk49_checked]
  unfold r0x6Group9Mask
  decide +kernel

end Sun273568.Prune29
