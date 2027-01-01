/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x6f1` for the tripleq29x6face1 case. -/
noncomputable def q29x6f1_part_0000 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0001 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0002 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0003 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0004 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0005 : Tree := (.split [o29x7184, o29x5482, o29x5484,
    o29x7185, o29x7186, o29x5489, o29x7187, o29x5490,
   o29x7188, o29x5491, o29x5495, o29x5497, o29x7189, o29x5498, o29x7190, o29x7191, o29x5500,
   o29x7192, o29x7193, o29x7194, o29x7195, o29x7196, o29x7197, o29x7198, o29x7199, o29x5504,
   o29x5506, o29x5507, o29x7200, o29x5508, o29x7201, o29x5510, o29x7202, o29x5514, o29x5515,
   o29x5516, o29x7203, o29x7204, o29x5521, o29x5522, o29x7205, o29x7206, o29x7207, o29x5528,
   o29x5529, o29x7208] q29x6f1_part_0001 q29x6f1_part_0002 q29x6f1_part_0003 q29x6f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0006 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0007 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0008 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0009 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0010 : Tree := (.split [o29x5585, o29x5482, o29x7210,
    o29x5542, o29x7211, o29x5544, o29x7212, o29x5545,
   o29x7213, o29x5492, o29x5495, o29x7214, o29x7189, o29x5560, o29x5653, o29x7215, o29x5562,
   o29x5671, o29x7216, o29x7195, o29x7198, o29x7199, o29x7217, o29x5673, o29x5566, o29x7218,
   o29x7219, o29x7220, o29x5676, o29x7207, o29x5677, o29x5528, o29x5529, o29x5678, o29x5679,
   o29x5680, o29x7221, o29x7222, o29x7223, o29x7224, o29x7225, o29x7226, o29x5682, o29x7227,
   o29x7228, o29x5685] q29x6f1_part_0006 q29x6f1_part_0007 q29x6f1_part_0008 q29x6f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0011 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f1_part_0012 : Tree := (.split [] q29x6f1_part_0000 q29x6f1_part_0005
    q29x6f1_part_0010 q29x6f1_part_0011)

/-- Generated certificate tree. -/
noncomputable def q29x6f1 : Tree := q29x6f1_part_0012
theorem okq29x6f1 : (covered 29 dirs29 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q29x6f1 ||| 0x0) =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
