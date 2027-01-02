/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch15
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group15 : List Cut :=
  r0x11Chunk75 ++ r0x11Chunk76 ++ r0x11Chunk77 ++ r0x11Chunk78 ++ r0x11Chunk79

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group15Mask : Nat :=
  sunMask% [
    "808000040000000081008z19/20110100000000018z34/40d0000300000000020000400a00000000",
    "20200042z22/287a11c87a83c0800081400284002z14/228342001101000200000200006z26/4800",
    "004815002503002902002000480018014z20/801000230030005004000210004002z35/80c006292",
    "41202z9311/"]

theorem r0x11Group15_checked : removed layer0 (5,3,3) r0x11Group15 = r0x11Group15Mask := by
  simp only [r0x11Group15, removed_append,
    r0x11Chunk75_checked, r0x11Chunk76_checked, r0x11Chunk77_checked, r0x11Chunk78_checked,
    r0x11Chunk79_checked]
  unfold r0x11Group15Mask
  decide +kernel

end Sun273568.Prune29
