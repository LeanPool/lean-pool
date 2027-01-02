/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group1 : List Cut :=
  r0x11Chunk5 ++ r0x11Chunk6 ++ r0x11Chunk7 ++ r0x11Chunk8 ++ r0x11Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group1Mask : Nat :=
  sunMask% [
    "2023c238440008z20/a040000000008z76/18z10/13z13/2z11/2010000000044z17/1800008z11/",
    "2z32/221z19/20020000000020a02004000000004z23/1z16/24000000000100002004z29/4z38/1",
    "8z12/1000002z15/201100040218z16/2004000002z39/48z18/202004800000000014z49/8z313/",
    "4z11/4z18/202z21/893z15/4z23/8z10/11000101z43/18z23/300020000104z53/85000a005020",
    "0002z15/4z23/108z16/a004z18/20220004z19/400000000040100008408z42/1z1687/"]

theorem r0x11Group1_checked : removed layer0 (5,3,3) r0x11Group1 = r0x11Group1Mask := by
  simp only [r0x11Group1, removed_append,
    r0x11Chunk5_checked, r0x11Chunk6_checked, r0x11Chunk7_checked, r0x11Chunk8_checked,
    r0x11Chunk9_checked]
  unfold r0x11Group1Mask
  decide +kernel

end Sun273568.Prune23
