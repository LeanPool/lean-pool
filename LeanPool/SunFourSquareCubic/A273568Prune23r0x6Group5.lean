/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group5 : List Cut :=
  r0x6Chunk25 ++ r0x6Chunk26 ++ r0x6Chunk27 ++ r0x6Chunk28 ++ r0x6Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group5Mask : Nat :=
  sunMask% [
    "2z22/184z46/1084z151/1000300003800000000cz19/810020180600000003z12/1060a4z12/1z2",
    "2/48z26/10002z13/1z26/4800000003z18/4z12/44z21/600000020000004200000000440a1z16/",
    "2022000200000684z14/142420010000002800000001208480000000001040082001010048000000",
    "010640003242000000200008684z29/614000001a100402200000100c810100000021z20/100004z",
    "20/2z25/4z4822/"]

theorem r0x6Group5_checked : removed layer0 (3,0,1) r0x6Group5 = r0x6Group5Mask := by
  simp only [r0x6Group5, removed_append,
    r0x6Chunk25_checked, r0x6Chunk26_checked, r0x6Chunk27_checked, r0x6Chunk28_checked,
    r0x6Chunk29_checked]
  unfold r0x6Group5Mask
  decide +kernel

end Sun273568.Prune23
