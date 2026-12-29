/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x6f1` for the tripleq17x6face1 case. -/
noncomputable def q17x6f1 : Tree := (.split [] (.leaf [o17_3377])
 (.split [o17_4440, o17_3378, o17_3380, o17_4381, o17_4441, o17_4442, o17_3385, o17_4443,
   o17_4444, o17_4445, o17_3391, o17_4446, o17_3393, o17_4447, o17_3394, o17_3395, o17_3396,
   o17_3823, o17_4448, o17_4449, o17_3399, o17_4450, o17_3829, o17_3400, o17_4451, o17_3403,
   o17_3404, o17_4452, o17_3759, o17_4453, o17_4454] (.leaf [o17_4455])
 (.leaf [o17_4455])
 (.leaf [o17_3377])
 (.leaf [o17_4455]))
 (.split [o17_3435, o17_3378, o17_4456, o17_4457, o17_3511, o17_3470, o17_3471, o17_3417,
   o17_3512, o17_3513, o17_3482, o17_3515, o17_4458, o17_4459, o17_4460, o17_3517, o17_3518,
   o17_4461, o17_4462, o17_4448, o17_4463, o17_4464, o17_4452, o17_4465, o17_4466, o17_4467,
   o17_3448, o17_4468, o17_3524, o17_4469, o17_4470] (.leaf [o17_3377])
 (.leaf [o17_3377])
 (.leaf [o17_3377])
 (.leaf [o17_3377]))
 (.leaf [o17_4455]))
theorem okq17x6f1 : (covered 17 dirs17 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q17x6f1 ||| 0x0) =
  (sunMask% [
      "3g3442/"])
  := by decide +kernel

end Sun273568.Triples
