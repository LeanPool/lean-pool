/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group9 : List Cut :=
  r0x5Chunk45 ++ r0x5Chunk46 ++ r0x5Chunk47 ++ r0x5Chunk48 ++ r0x5Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group9Mask : Nat :=
  sunMask% [
    "2az20/a004000000080000000004010000004100002z49/1z35/1180cz28/6060008180000801z27",
    "/8z25/280000az16/21051010ca8000c4z38/a8z13/22019000005002000c400000440000008z11/",
    "1000c580000000018a00000000404z39/8004000000604z19/1z61/4z29/400001808000a0000014",
    "048005z39/8005z11/5z25/128z12/10000004010860128438z23/2z14/4000000002z14/5z6537/"]

theorem r0x5Group9_checked : removed layer0 (2,5,5) r0x5Group9 = r0x5Group9Mask := by
  simp only [r0x5Group9, removed_append,
    r0x5Chunk45_checked, r0x5Chunk46_checked, r0x5Chunk47_checked, r0x5Chunk48_checked,
    r0x5Chunk49_checked]
  unfold r0x5Group9Mask
  decide +kernel

end Sun273568.Prune29
