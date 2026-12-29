/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group3 : List Cut :=
  r0x11Chunk15 ++ r0x11Chunk16 ++ r0x11Chunk17 ++ r0x11Chunk18 ++ r0x11Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group3Mask : Nat :=
  sunMask% [
    "2z29/10880c000230000080000cz20/58000000002z16/800000000010100a00825c0000000408z2",
    "1/1z13/2e000c700000060328000800000400301004az17/8000000041459000080000080a400000",
    "002048420100000000200000080058b0a0820000000002000061080000008c04z12/800040200000",
    "000021z13/8z51/64a00000000045012800021014200000000400001z14/20004z13/2z3897/"]

theorem r0x11Group3_checked : removed layer0 (5,3,3) r0x11Group3 = r0x11Group3Mask := by
  simp only [r0x11Group3, removed_append,
    r0x11Chunk15_checked, r0x11Chunk16_checked, r0x11Chunk17_checked, r0x11Chunk18_checked,
    r0x11Chunk19_checked]
  unfold r0x11Group3Mask
  decide +kernel

end Sun273568.Prune23
