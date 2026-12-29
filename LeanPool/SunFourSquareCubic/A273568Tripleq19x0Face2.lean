/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x0f2` for the tripleq19x0face2 case. -/
noncomputable def q19x0f2 : Tree := (.split [] (.leaf [o19_25])
 (.split [o19_156, o19_381, o19_215, o19_107, o19_416, o19_449, o19_207, o19_218, o19_450,
   o19_451, o19_452, o19_453, o19_454, o19_455, o19_222, o19_456, o19_123, o19_457, o19_422,
   o19_213, o19_120] (.leaf [o19_25])
 (.leaf [o19_25])
 (.split [o19_432, o19_128, o19_93, o19_216, o19_31, o19_434, o19_458, o19_459, o19_460, o19_161,
   o19_430, o19_352, o19_461, o19_462, o19_463] (.leaf [o19_25])
 (.split [o19_359,o19_423,o19_73,o19_219,o19_117,o19_464] (.leaf [o19_25])
 (.leaf [o19_25])
 (.leaf [o19_230,o19_465])
 (.leaf [o19_465,o19_466]))
 (.split [o19_359,o19_219] (.leaf [o19_423,o19_117,o19_467,o19_464,o19_468,o19_465,o19_466])
 (.leaf [o19_127,o19_230,o19_73])
 (.leaf [o19_127,o19_442,o19_230,o19_467,o19_468])
 (.leaf [o19_127,o19_230,o19_467,o19_466]))
 (.split [o19_423,o19_117,o19_469,o19_467,o19_464,o19_466] (.leaf [o19_25])
 (.leaf [o19_359,o19_219,o19_431])
 (.leaf [o19_359,o19_219])
 (.leaf [o19_204,o19_470,o19_350])))
 (.split [o19_432, o19_423, o19_216, o19_31, o19_471, o19_459, o19_117, o19_431, o19_469,
   o19_467, o19_161, o19_472, o19_473, o19_474, o19_466, o19_475, o19_476, o19_477] (.leaf
   [o19_25])
 (.leaf [o19_25])
 (.split [o19_204,o19_93,o19_434,o19_470,o19_350,o19_478,o19_460,o19_462] (.leaf [o19_25])
 (.leaf [o19_25])
 (.leaf [])
 (.leaf [o19_25]))
 (.leaf [o19_25])))
 (.split [o19_156, o19_381, o19_432, o19_340, o19_212, o19_471, o19_199, o19_425, o19_458,
   o19_479, o19_459, o19_480, o19_460, o19_481, o19_161, o19_430, o19_352, o19_438, o19_462,
   o19_463, o19_356] (.split [o19_204, o19_215, o19_449, o19_434, o19_267, o19_350, o19_452,
   o19_214, o19_482, o19_469, o19_483, o19_472, o19_473, o19_461, o19_466, o19_422, o19_476,
   o19_477] (.leaf [o19_262])
 (.split [o19_423,o19_327,o19_216,o19_470,o19_117,o19_478,o19_454,o19_456] (.leaf [o19_262])
 (.leaf [])
 (.leaf [o19_262])
 (.leaf [o19_262]))
 (.leaf [o19_262])
 (.leaf [o19_262]))
 (.split [o19_360, o19_215, o19_327, o19_216, o19_198, o19_434, o19_451, o19_452, o19_454,
   o19_455, o19_467, o19_456, o19_422, o19_213, o19_120] (.split [o19_204, o19_350, o19_469,
   o19_461, o19_466, o19_484] (.leaf [o19_423, o19_117, o19_478])
 (.leaf [o19_127,o19_435])
 (.leaf [o19_127,o19_435,o19_214])
 (.leaf [o19_262]))
 (.split [o19_127,o19_435] (.leaf [o19_359,o19_442,o19_469,o19_461])
 (.leaf [o19_359,o19_442,o19_230,o19_485,o19_461])
 (.leaf [o19_359,o19_442,o19_312])
 (.leaf [o19_204,o19_350,o19_469,o19_486,o19_485,o19_461,o19_484]))
 (.split [o19_127,o19_204,o19_312,o19_435,o19_350,o19_484] (.leaf [o19_469,o19_486])
 (.leaf [o19_442,o19_486])
 (.leaf [o19_262])
 (.leaf [o19_262]))
 (.leaf [o19_262]))
 (.leaf [o19_262])
 (.leaf [o19_262]))
 (.leaf [o19_262]))
theorem okq19x0f2 : (covered 19 dirs19 (0, 1, 3) (0, 1, 0) (1, 0, 1) q19x0f2 |||
  (sunMask% [
      "1402z44/4z46/1z142/40c06000000004z33/1z39/2z102/4201z18/8z2366/"]))
  =
  (sunMask% [
      "g4275/"])
  := by decide +kernel

end Sun273568.Triples
