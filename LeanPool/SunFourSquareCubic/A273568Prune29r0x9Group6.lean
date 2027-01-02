/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group6 : List Cut :=
  r0x9Chunk30 ++ r0x9Chunk31 ++ r0x9Chunk32 ++ r0x9Chunk33 ++ r0x9Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group6Mask : Nat :=
  sunMask% [
    "151042a8z20/82az10/84010000000005z12/1001100000000061000000008z15/1000c0a0100000",
    "0028z14/1z190/428z11/5z31/a800000000088008200000202011z13/5808z16/60200000000040",
    "400001z52/460c0001z31/4z13/1z46/3z15/2z17/6z11/8a94z14/14az17/800000000940000002",
    "z70/21040000000002002008z11/1001z12/4z40/848z12/4z22/214z14/85z11/1e000000000e00",
    "0000602008z21/808z5732/"]

theorem r0x9Group6_checked : removed layer0 (4,1,2) r0x9Group6 = r0x9Group6Mask := by
  simp only [r0x9Group6, removed_append,
    r0x9Chunk30_checked, r0x9Chunk31_checked, r0x9Chunk32_checked, r0x9Chunk33_checked,
    r0x9Chunk34_checked]
  unfold r0x9Group6Mask
  decide +kernel

end Sun273568.Prune29
