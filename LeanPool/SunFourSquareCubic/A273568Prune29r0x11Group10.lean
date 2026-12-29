/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch10
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group10 : List Cut :=
  r0x11Chunk50 ++ r0x11Chunk51 ++ r0x11Chunk52 ++ r0x11Chunk53 ++ r0x11Chunk54

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group10Mask : Nat :=
  sunMask% [
    "1z20/200000011202z32/11z17/4400000020a42200000048z11/2008z30/1008000000088814000",
    "00066488000002285028100d0210000810000048800001000000a001z20/47002044000080100800",
    "0000150420800000a00400000041082000042046104000800c0040000002000000104z21/2002000",
    "000008z11/24z14/8z13/6z51/2004040205410000800002a0005000320000022z7016/"]

theorem r0x11Group10_checked : removed layer0 (5,3,3) r0x11Group10 = r0x11Group10Mask := by
  simp only [r0x11Group10, removed_append,
    r0x11Chunk50_checked, r0x11Chunk51_checked, r0x11Chunk52_checked, r0x11Chunk53_checked,
    r0x11Chunk54_checked]
  unfold r0x11Group10Mask
  decide +kernel

end Sun273568.Prune29
