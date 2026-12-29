/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group9 : List Cut :=
  r0x0Chunk45 ++ r0x0Chunk46 ++ r0x0Chunk47 ++ r0x0Chunk48

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group9Mask : Nat :=
  sunMask% [
    "100048z56/29z21/1z14/20008z95/1z16/4104z22/20300119311102c0220808z12/10880000001",
    "0010110002z113/42100000010800000001z10/186004z26/4308280c20cz20/8110041600000000",
    "440000080001000000181000010408z14/200004z30/24z24/8300000008020102060000004z9135",
    "/"]

theorem r0x0Group9_checked : removed layer0 (0,1,3) r0x0Group9 = r0x0Group9Mask := by
  simp only [r0x0Group9, removed_append,
    r0x0Chunk45_checked, r0x0Chunk46_checked, r0x0Chunk47_checked, r0x0Chunk48_checked]
  unfold r0x0Group9Mask
  decide +kernel

end Sun273568.Prune29
