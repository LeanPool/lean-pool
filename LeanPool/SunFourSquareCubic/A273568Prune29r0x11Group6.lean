/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group6 : List Cut :=
  r0x11Chunk30 ++ r0x11Chunk31 ++ r0x11Chunk32 ++ r0x11Chunk33 ++ r0x11Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group6Mask : Nat :=
  sunMask% [
    "2000800000004800120302z19/20038z17/40648z11/240800000008980004030609000026z11/18",
    "000209080002z73/2z60/6a012z24/1000400000000020110518800002002z15/8008000004z36/6",
    "88000000010000002z13/510008b0000001z17/1z45/14z15/9600016z12/180000001028z20/8z2",
    "1/27000az14/80004z17/8024000000000600060000052z19/10004008z16/800000080004000000",
    "1z16/1z4950/"]

theorem r0x11Group6_checked : removed layer0 (5,3,3) r0x11Group6 = r0x11Group6Mask := by
  simp only [r0x11Group6, removed_append,
    r0x11Chunk30_checked, r0x11Chunk31_checked, r0x11Chunk32_checked, r0x11Chunk33_checked,
    r0x11Chunk34_checked]
  unfold r0x11Group6Mask
  decide +kernel

end Sun273568.Prune29
