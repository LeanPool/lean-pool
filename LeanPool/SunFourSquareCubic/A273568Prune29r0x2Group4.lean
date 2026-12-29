/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group4 : List Cut :=
  r0x2Chunk20 ++ r0x2Chunk21 ++ r0x2Chunk22 ++ r0x2Chunk23 ++ r0x2Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group4Mask : Nat :=
  sunMask% [
    "8z26/502z70/810002z19/48000002000200000120000000008204z10/4026100042002z20/80000",
    "03000001002z19/426028z30/1201z20/c0d0000000101402z13/14z68/1100000001802z13/8z31",
    "/1000080000002z23/10004z13/2z34/8z145/2z19/2000820080001000000000240008000000008",
    "z19/2001004000100000800040000201004z24/200044z10/401080000022z15/108000006z26/40",
    "02z28/20008z25/4004z62/12z24/2z93/40800400008z39/4001z22/300011z23/2001020014z41",
    "/30002z4896/"]

theorem r0x2Group4_checked : removed layer0 (1,0,3) r0x2Group4 = r0x2Group4Mask := by
  simp only [r0x2Group4, removed_append,
    r0x2Chunk20_checked, r0x2Chunk21_checked, r0x2Chunk22_checked, r0x2Chunk23_checked,
    r0x2Chunk24_checked]
  unfold r0x2Group4Mask
  decide +kernel

end Sun273568.Prune29
