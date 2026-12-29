/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch11
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group11 : List Cut :=
  r0x11Chunk55 ++ r0x11Chunk56 ++ r0x11Chunk57 ++ r0x11Chunk58 ++ r0x11Chunk59

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group11Mask : Nat :=
  sunMask% [
    "20000008008c8d8080001380000000862000130858200204000000000200048z16/801z10/24z34/",
    "2820000000004000000002000000000101008z33/9080c00000001018020c0000000804000000000",
    "c00010001800010000001000008z42/10009000000000220284z39/808z17/42z18/40008300082a",
    "ae51000001578aa000000a00400000c08000034450000800088004z7517/"]

theorem r0x11Group11_checked : removed layer0 (5,3,3) r0x11Group11 = r0x11Group11Mask := by
  simp only [r0x11Group11, removed_append,
    r0x11Chunk55_checked, r0x11Chunk56_checked, r0x11Chunk57_checked, r0x11Chunk58_checked,
    r0x11Chunk59_checked]
  unfold r0x11Group11Mask
  decide +kernel

end Sun273568.Prune29
