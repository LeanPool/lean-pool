/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group1 : List Cut :=
  r0x6Chunk5 ++ r0x6Chunk6 ++ r0x6Chunk7 ++ r0x6Chunk8 ++ r0x6Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group1Mask : Nat :=
  sunMask% [
    "104518z10/2100000018003000100008020000011008000000020080100240000000004800c00040",
    "0000000100030003z11/8400000010000000001z13/48z15/100230003z11/9400000050000000c0",
    "1z12/82z13/80080889000000044020000000548000000120200844807200000090064z14/401904",
    "00000081c800002z13/2268z11/182145021020000414a20851z1276/"]

theorem r0x6Group1_checked : removed layer0 (3,0,1) r0x6Group1 = r0x6Group1Mask := by
  simp only [r0x6Group1, removed_append,
    r0x6Chunk5_checked, r0x6Chunk6_checked, r0x6Chunk7_checked, r0x6Chunk8_checked,
    r0x6Chunk9_checked]
  unfold r0x6Group1Mask
  decide +kernel

end Sun273568.Prune23
