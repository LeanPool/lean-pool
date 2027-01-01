/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x6f1` for the tripleq19x6face1 case. -/
noncomputable def q19x6f1_part_0000 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0001 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0002 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0003 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0004 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0005 : Tree := (.split [o19x4868, o19x3754, o19x3756,
    o19x3681, o19x4869, o19x3758, o19x3759, o19x4870,
   o19x4794, o19x3760, o19x4871, o19x3764, o19x3765, o19x3766, o19x4872, o19x3769, o19x3770,
   o19x3771, o19x3772, o19x4873, o19x4874, o19x4098, o19x4875, o19x3780, o19x3781, o19x4876,
   o19x3783, o19x4877, o19x4878] q19x6f1_part_0001 q19x6f1_part_0002 q19x6f1_part_0003
    q19x6f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0006 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0007 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0008 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0009 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0010 : Tree := (.split [o19x3812, o19x3754, o19x4880,
    o19x4754, o19x4881, o19x3816, o19x4882, o19x4883,
   o19x3878, o19x3715, o19x3798, o19x4884, o19x4885, o19x4886, o19x4872, o19x3770, o19x4887,
   o19x4888, o19x4091, o19x4889, o19x3883, o19x3884, o19x3886, o19x4875, o19x4890, o19x3781,
   o19x4891, o19x4892, o19x3786] q19x6f1_part_0006 q19x6f1_part_0007 q19x6f1_part_0008
    q19x6f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0011 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f1_part_0012 : Tree := (.split [] q19x6f1_part_0000 q19x6f1_part_0005
    q19x6f1_part_0010 q19x6f1_part_0011)

/-- Generated certificate tree. -/
noncomputable def q19x6f1 : Tree := q19x6f1_part_0012
theorem okq19x6f1 : (covered 19 dirs19 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q19x6f1 ||| 0x0) =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
