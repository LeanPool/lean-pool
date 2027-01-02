/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group1 : List Cut :=
  r0x1Chunk5 ++ r0x1Chunk6 ++ r0x1Chunk7 ++ r0x1Chunk8 ++ r0x1Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group1Mask : Nat :=
  sunMask% [
    "481z31/4z27/10020000210228000000001z26/10000004z16/40000000382z24/88000401000000",
    "0010000040002000000000943020000000081000000a1c006840000000883000001800050884004z",
    "10/24z30/a1z14/1000001000008z25/10000800000001z38/4z38/2z11/14000004z10/20000480",
    "00000008z17/900000204z16/2000000c100098401202009z25/48z22/10004z83/4z21/1z12/200",
    "0800000004z12/800820080800041z22/4z17/4z25/428z29/2z15/4z77/10002z16/8001002z100",
    "1/"]

theorem r0x1Group1_checked : removed layer0 (0,4,4) r0x1Group1 = r0x1Group1Mask := by
  simp only [r0x1Group1, removed_append,
    r0x1Chunk5_checked, r0x1Chunk6_checked, r0x1Chunk7_checked, r0x1Chunk8_checked,
    r0x1Chunk9_checked]
  unfold r0x1Group1Mask
  decide +kernel

end Sun273568.Prune23
