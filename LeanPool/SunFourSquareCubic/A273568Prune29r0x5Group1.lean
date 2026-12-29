/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group1 : List Cut :=
  r0x5Chunk5 ++ r0x5Chunk6 ++ r0x5Chunk7 ++ r0x5Chunk8 ++ r0x5Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group1Mask : Nat :=
  sunMask% [
    "2000682152z15/13z29/2z37/18000000001z33/20400a0008z30/2z68/400012000004z22/81008",
    "04z21/100240000040800001000000400000000c080040000000080001cz44/8z26/200000000020",
    "4z18/11310010444284z18/21801z12/80104284z13/a10008000000000200040000001131z17/40",
    "014000az15/2320000028z11/88z10/40012001z15/4z20/4440b041100c0042014z13/40b04z819",
    "/"]

theorem r0x5Group1_checked : removed layer0 (2,5,5) r0x5Group1 = r0x5Group1Mask := by
  simp only [r0x5Group1, removed_append,
    r0x5Chunk5_checked, r0x5Chunk6_checked, r0x5Chunk7_checked, r0x5Chunk8_checked,
    r0x5Chunk9_checked]
  unfold r0x5Group1Mask
  decide +kernel

end Sun273568.Prune29
