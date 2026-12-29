/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group9 : List Cut :=
  r0x11Chunk45 ++ r0x11Chunk46 ++ r0x11Chunk47 ++ r0x11Chunk48 ++ r0x11Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group9Mask : Nat :=
  sunMask% [
    "1204400000240c80000a000000063000084z36/6000000ba90804z11/1a92006a420152100800002",
    "4801a204084220000204000100000001100002z25/81z32/1000042c0040000000003001z11/8z38",
    "/6e00az20/2012z12/588000008000000094200044001z16/1z11/18100000000208606002181002",
    "8404z18/2101008z6576/"]

theorem r0x11Group9_checked : removed layer0 (5,3,3) r0x11Group9 = r0x11Group9Mask := by
  simp only [r0x11Group9, removed_append,
    r0x11Chunk45_checked, r0x11Chunk46_checked, r0x11Chunk47_checked, r0x11Chunk48_checked,
    r0x11Chunk49_checked]
  unfold r0x11Group9Mask
  decide +kernel

end Sun273568.Prune29
