/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x6f1` for the tripleq19x6face1 case. -/
noncomputable def q19x6f1 : Tree := (.split [] (.leaf [o19_3753])
 (.split [o19_4868, o19_3754, o19_3756, o19_3681, o19_4869, o19_3758, o19_3759, o19_4870,
   o19_4794, o19_3760, o19_4871, o19_3764, o19_3765, o19_3766, o19_4872, o19_3769, o19_3770,
   o19_3771, o19_3772, o19_4873, o19_4874, o19_4098, o19_4875, o19_3780, o19_3781, o19_4876,
   o19_3783, o19_4877, o19_4878] (.leaf [o19_4879])
 (.leaf [o19_4879])
 (.leaf [o19_3753])
 (.leaf [o19_4879]))
 (.split [o19_3812, o19_3754, o19_4880, o19_4754, o19_4881, o19_3816, o19_4882, o19_4883,
   o19_3878, o19_3715, o19_3798, o19_4884, o19_4885, o19_4886, o19_4872, o19_3770, o19_4887,
   o19_4888, o19_4091, o19_4889, o19_3883, o19_3884, o19_3886, o19_4875, o19_4890, o19_3781,
   o19_4891, o19_4892, o19_3786] (.leaf [o19_3753])
 (.leaf [o19_3753])
 (.leaf [o19_3753])
 (.leaf [o19_3753]))
 (.leaf [o19_4879]))
theorem okq19x6f1 : (covered 19 dirs19 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q19x6f1 ||| 0x0) =
  (sunMask% [
      "g4275/"])
  := by decide +kernel

end Sun273568.Triples
