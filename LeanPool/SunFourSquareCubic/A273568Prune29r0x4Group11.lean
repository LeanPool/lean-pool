/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch11
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group11 : List Cut :=
  r0x4Chunk55 ++ r0x4Chunk56

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group11Mask : Nat :=
  sunMask% [
    "804118z35/900088abz17/42110000001000000005000004002140000800a0104z17/88z22/8z51/",
    "200001z9578/"]

theorem r0x4Group11_checked : removed layer0 (2,1,4) r0x4Group11 = r0x4Group11Mask := by
  simp only [r0x4Group11, removed_append,
    r0x4Chunk55_checked, r0x4Chunk56_checked]
  unfold r0x4Group11Mask
  decide +kernel

end Sun273568.Prune29
