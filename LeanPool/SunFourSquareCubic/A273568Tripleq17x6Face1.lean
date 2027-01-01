/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x6f1` for the tripleq17x6face1 case. -/
noncomputable def q17x6f1_part_0000 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0001 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0002 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0003 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0004 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0005 : Tree := (.split [o17x4440, o17x3378, o17x3380,
    o17x4381, o17x4441, o17x4442, o17x3385, o17x4443,
   o17x4444, o17x4445, o17x3391, o17x4446, o17x3393, o17x4447, o17x3394, o17x3395, o17x3396,
   o17x3823, o17x4448, o17x4449, o17x3399, o17x4450, o17x3829, o17x3400, o17x4451, o17x3403,
   o17x3404, o17x4452, o17x3759, o17x4453, o17x4454] q17x6f1_part_0001 q17x6f1_part_0002
    q17x6f1_part_0003 q17x6f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0006 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0007 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0008 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0009 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0010 : Tree := (.split [o17x3435, o17x3378, o17x4456,
    o17x4457, o17x3511, o17x3470, o17x3471, o17x3417,
   o17x3512, o17x3513, o17x3482, o17x3515, o17x4458, o17x4459, o17x4460, o17x3517, o17x3518,
   o17x4461, o17x4462, o17x4448, o17x4463, o17x4464, o17x4452, o17x4465, o17x4466, o17x4467,
   o17x3448, o17x4468, o17x3524, o17x4469, o17x4470] q17x6f1_part_0006 q17x6f1_part_0007
    q17x6f1_part_0008 q17x6f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0011 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f1_part_0012 : Tree := (.split [] q17x6f1_part_0000 q17x6f1_part_0005
    q17x6f1_part_0010 q17x6f1_part_0011)

/-- Generated certificate tree. -/
noncomputable def q17x6f1 : Tree := q17x6f1_part_0012
theorem okq17x6f1 : (covered 17 dirs17 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q17x6f1 ||| 0x0) =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
