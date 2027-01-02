/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch14
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group14 : List Cut :=
  r0x11Chunk70 ++ r0x11Chunk71 ++ r0x11Chunk72 ++ r0x11Chunk73 ++ r0x11Chunk74

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group14Mask : Nat :=
  sunMask% [
    "8070030000006001z10/900460124804001z19/18100800048z24/120000000040008z25/1404z22",
    "/8002z10/342920800a01z13/200200a016904z16/1002000000a0c9102c800009c9000020020380",
    "041a40481002004z27/40004800006z27/148z31/28z15/2020008z13/888082008082z17/200080",
    "00000a2082000082z8839/"]

theorem r0x11Group14_checked : removed layer0 (5,3,3) r0x11Group14 = r0x11Group14Mask := by
  simp only [r0x11Group14, removed_append,
    r0x11Chunk70_checked, r0x11Chunk71_checked, r0x11Chunk72_checked, r0x11Chunk73_checked,
    r0x11Chunk74_checked]
  unfold r0x11Group14Mask
  decide +kernel

end Sun273568.Prune29
