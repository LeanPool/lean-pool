/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x6f1` for the tripleq23x6face1 case. -/
noncomputable def q23x6f1 : Tree := (.split [] (.leaf [o23_4414])
 (.split [o23_5770, o23_4415, o23_4417, o23_4420, o23_4423, o23_4425, o23_5771, o23_5772,
   o23_5773, o23_5774, o23_5775, o23_5776, o23_4432, o23_5777, o23_4434, o23_4435, o23_4438,
   o23_5778, o23_4440, o23_4441, o23_4443, o23_5779, o23_4444, o23_4298, o23_5780, o23_5781,
   o23_4446, o23_4447, o23_5782, o23_5783, o23_5784, o23_4451, o23_4453, o23_4455, o23_5785,
   o23_4854, o23_5786, o23_5787, o23_5788, o23_4458] (.leaf [o23_5789])
 (.leaf [o23_5789])
 (.leaf [o23_4414])
 (.leaf [o23_5789]))
 (.split [o23_4501, o23_4415, o23_5790, o23_5791, o23_5792, o23_5793, o23_5794, o23_4535,
   o23_4582, o23_4507, o23_4583, o23_4584, o23_4585, o23_4353, o23_4435, o23_4753, o23_5795,
   o23_5796, o23_5797, o23_5798, o23_4937, o23_4586, o23_5799, o23_5786, o23_5800, o23_4589,
   o23_5801, o23_5802, o23_4512, o23_5803, o23_4590, o23_5804, o23_4591, o23_5805, o23_5806,
   o23_4593, o23_5807, o23_4594, o23_5808, o23_5809] (.leaf [o23_4414])
 (.leaf [o23_4414])
 (.leaf [o23_4414])
 (.leaf [o23_4414]))
 (.leaf [o23_5789]))
theorem okq23x6f1 : (covered 23 dirs23 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q23x6f1 ||| 0x0) =
  (sunMask% [
      "g6210/"])
  := by decide +kernel

end Sun273568.Triples
