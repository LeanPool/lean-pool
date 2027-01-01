/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x6f1` for the tripleq23x6face1 case. -/
noncomputable def q23x6f1_part_0000 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0001 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0002 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0003 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0004 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0005 : Tree := (.split [o23x5770, o23x4415, o23x4417,
    o23x4420, o23x4423, o23x4425, o23x5771, o23x5772,
   o23x5773, o23x5774, o23x5775, o23x5776, o23x4432, o23x5777, o23x4434, o23x4435, o23x4438,
   o23x5778, o23x4440, o23x4441, o23x4443, o23x5779, o23x4444, o23x4298, o23x5780, o23x5781,
   o23x4446, o23x4447, o23x5782, o23x5783, o23x5784, o23x4451, o23x4453, o23x4455, o23x5785,
   o23x4854, o23x5786, o23x5787, o23x5788, o23x4458] q23x6f1_part_0001 q23x6f1_part_0002
    q23x6f1_part_0003 q23x6f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0006 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0007 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0008 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0009 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0010 : Tree := (.split [o23x4501, o23x4415, o23x5790,
    o23x5791, o23x5792, o23x5793, o23x5794, o23x4535,
   o23x4582, o23x4507, o23x4583, o23x4584, o23x4585, o23x4353, o23x4435, o23x4753, o23x5795,
   o23x5796, o23x5797, o23x5798, o23x4937, o23x4586, o23x5799, o23x5786, o23x5800, o23x4589,
   o23x5801, o23x5802, o23x4512, o23x5803, o23x4590, o23x5804, o23x4591, o23x5805, o23x5806,
   o23x4593, o23x5807, o23x4594, o23x5808, o23x5809] q23x6f1_part_0006 q23x6f1_part_0007
    q23x6f1_part_0008 q23x6f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0011 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f1_part_0012 : Tree := (.split [] q23x6f1_part_0000 q23x6f1_part_0005
    q23x6f1_part_0010 q23x6f1_part_0011)

/-- Generated certificate tree. -/
noncomputable def q23x6f1 : Tree := q23x6f1_part_0012
theorem okq23x6f1 : (covered 23 dirs23 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q23x6f1 ||| 0x0) =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
