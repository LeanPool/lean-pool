/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch13
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group13 : List Cut :=
  r0x11Chunk65 ++ r0x11Chunk66 ++ r0x11Chunk67 ++ r0x11Chunk68 ++ r0x11Chunk69

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group13Mask : Nat :=
  sunMask% [
    "80000000080001002z30/4008000880000000008z14/1z14/800000001z50/11a850001024z15/1z",
    "17/a60003000000005800004004z10/4z30/82z10/10004z26/14408200000000408z11/2z28/1f2",
    "22208800000a46401244441000000232008000005800822208000020020000088600180000000080",
    "0000002z19/211c10000404014000464248060400000242308z8321/"]

theorem r0x11Group13_checked : removed layer0 (5,3,3) r0x11Group13 = r0x11Group13Mask := by
  simp only [r0x11Group13, removed_append,
    r0x11Chunk65_checked, r0x11Chunk66_checked, r0x11Chunk67_checked, r0x11Chunk68_checked,
    r0x11Chunk69_checked]
  unfold r0x11Group13Mask
  decide +kernel

end Sun273568.Prune29
