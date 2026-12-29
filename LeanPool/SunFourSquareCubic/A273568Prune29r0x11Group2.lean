/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group2 : List Cut :=
  r0x11Chunk10 ++ r0x11Chunk11 ++ r0x11Chunk12 ++ r0x11Chunk13 ++ r0x11Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group2Mask : Nat :=
  sunMask% [
    "80001a4z11/108z78/291200400120003c82000108800161z10/2c20000c2z55/104003200808z73",
    "/8z59/38bz36/404008b0005z14/4z27/1z40/82z17/14c00260000000c0000000008z53/4z21/48",
    "0000020000002z38/50020500000000208802z25/1cc1az19/190049834z12/100az10/110008020",
    "02z32/8z26/820001z13/4z24/200010000000084z1615/"]

theorem r0x11Group2_checked : removed layer0 (5,3,3) r0x11Group2 = r0x11Group2Mask := by
  simp only [r0x11Group2, removed_append,
    r0x11Chunk10_checked, r0x11Chunk11_checked, r0x11Chunk12_checked, r0x11Chunk13_checked,
    r0x11Chunk14_checked]
  unfold r0x11Group2Mask
  decide +kernel

end Sun273568.Prune29
