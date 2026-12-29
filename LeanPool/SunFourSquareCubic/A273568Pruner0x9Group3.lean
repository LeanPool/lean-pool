/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group3 : List Cut :=
  r0x9Chunk15 ++ r0x9Chunk16 ++ r0x9Chunk17 ++ r0x9Chunk18 ++ r0x9Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group3Mask : Nat :=
  sunMask% [
    "18049050000261000000008z20/4z21/102000000508z12/1z10/700008800000009d00000800000",
    "82000020011200004z10/1z26/a0000000001z22/181041004000400311111000000800400020000",
    "0000ba0188822004280001010040002z11/44010001248b24000200100000002002z40/460202z15",
    "/101z14/2321002z15/100000001000000004001z11/8z37/4z42/41z11/4c2z21/52z2045/"]

theorem r0x9Group3_checked : removed layer0 (4,1,2) r0x9Group3 = r0x9Group3Mask := by
  simp only [r0x9Group3, removed_append,
    r0x9Chunk15_checked, r0x9Chunk16_checked, r0x9Chunk17_checked, r0x9Chunk18_checked,
    r0x9Chunk19_checked]
  unfold r0x9Group3Mask
  decide +kernel

end Sun273568.Prune17
