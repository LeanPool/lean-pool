/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group5 : List Cut :=
  r0x3Chunk25 ++ r0x3Chunk26 ++ r0x3Chunk27 ++ r0x3Chunk28 ++ r0x3Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group5Mask : Nat :=
  sunMask% [
    "4520000000010020000000003z13/640000a06204800019b0000000018z23/2z28/88000004z11/2",
    "80000004000000208800011z11/80000000004408088008z14/200200001020000000800008z14/2",
    "4z10/88201ba800000051400ea80000014010000200001z31/40000000208z41/4z14/1000000000",
    "22z31/8z19/1z14/164z21/3200002401z69/28000020001z26/8z30/2z28/a8z13/4z35/8z77/44",
    "z14/40000406z18/c8z15/488z4624/"]

theorem r0x3Group5_checked : removed layer0 (1,2,4) r0x3Group5 = r0x3Group5Mask := by
  simp only [r0x3Group5, removed_append,
    r0x3Chunk25_checked, r0x3Chunk26_checked, r0x3Chunk27_checked, r0x3Chunk28_checked,
    r0x3Chunk29_checked]
  unfold r0x3Group5Mask
  decide +kernel

end Sun273568.Prune23
