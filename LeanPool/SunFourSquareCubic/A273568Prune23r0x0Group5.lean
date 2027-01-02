/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group5 : List Cut :=
  r0x0Chunk25 ++ r0x0Chunk26 ++ r0x0Chunk27 ++ r0x0Chunk28

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group5Mask : Nat :=
  sunMask% [
    "1108z17/24200108z10/480000008z90/100000280088000030004200082z10/1z114/8400000200",
    "0000cz47/80002008z10/2z10/804z15/200004000000000100200004z12/200a00008z22/1z27/2",
    "z78/20080008z11/20000006z12/80000000088000020702z43/2z30/8000001801z20/4z137/8z2",
    "4/4z18/200800002000004000000008z42/8008z22/c0000000004000008z34/20005z5144/"]

theorem r0x0Group5_checked : removed layer0 (0,1,3) r0x0Group5 = r0x0Group5Mask := by
  simp only [r0x0Group5, removed_append,
    r0x0Chunk25_checked, r0x0Chunk26_checked, r0x0Chunk27_checked, r0x0Chunk28_checked]
  unfold r0x0Group5Mask
  decide +kernel

end Sun273568.Prune23
