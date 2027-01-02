/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group7 : List Cut :=
  r0x8Chunk35 ++ r0x8Chunk36 ++ r0x8Chunk37 ++ r0x8Chunk38 ++ r0x8Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group7Mask : Nat :=
  sunMask% [
    "4z52/1000000008000004z48/20000001z83/2z31/4z82/10000000008000000190232z10/1001a1",
    "000004826a2000100000020080204066080d02z11/a080820000000400000100000002c812000040",
    "1z13/8104a2008000010150022000401001z13/80480000006318800000202030012c08z16/80040",
    "000002000100000a002048080200000101044z11/832z26/200000000248z11/10104z5504/"]

theorem r0x8Group7_checked : removed layer0 (4,0,4) r0x8Group7 = r0x8Group7Mask := by
  simp only [r0x8Group7, removed_append,
    r0x8Chunk35_checked, r0x8Chunk36_checked, r0x8Chunk37_checked, r0x8Chunk38_checked,
    r0x8Chunk39_checked]
  unfold r0x8Group7Mask
  decide +kernel

end Sun273568.Prune23
