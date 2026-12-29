/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x0f2` for the tripleq17x0face2 case. -/
noncomputable def q17x0f2 : Tree := (.split [] (.leaf [o17_29])
 (.split [o17_170, o17_378, o17_429, o17_221, o17_419, o17_225, o17_346, o17_11, o17_224,
   o17_430, o17_14, o17_217, o17_431, o17_432, o17_156, o17_433, o17_434, o17_435, o17_227,
   o17_123, o17_213] (.leaf [o17_29])
 (.leaf [o17_29])
 (.split [o17_326, o17_32, o17_214, o17_194, o17_119, o17_120, o17_395, o17_436, o17_128,
   o17_437, o17_438, o17_373] (.leaf [o17_29])
 (.split [o17_354,o17_70,o17_173,o17_37,o17_223] (.leaf [o17_29])
 (.leaf [o17_29])
 (.leaf [o17_97,o17_185,o17_45])
 (.leaf [o17_185,o17_439,o17_278]))
 (.split [o17_354,o17_440,o17_185,o17_441,o17_223,o17_141,o17_93] (.leaf [o17_439])
 (.leaf [o17_130])
 (.leaf [o17_130])
 (.leaf [o17_130]))
 (.split [o17_241,o17_440,o17_185,o17_441,o17_439,o17_442,o17_443] (.leaf [o17_29])
 (.leaf [o17_354,o17_173])
 (.leaf [o17_354,o17_141,o17_93])
 (.leaf [o17_444,o17_445,o17_446])))
 (.split [o17_326, o17_32, o17_421, o17_12, o17_447, o17_439, o17_442, o17_448, o17_373, o17_443,
   o17_350] (.leaf [o17_29])
 (.leaf [o17_29])
 (.split [o17_194, o17_119, o17_120, o17_395, o17_436, o17_241, o17_444, o17_185, o17_244,
   o17_182, o17_37] (.leaf [o17_29])
 (.leaf [o17_29])
 (.leaf [o17_446])
 (.leaf [o17_29]))
 (.leaf [o17_29])))
 (.split [o17_170, o17_378, o17_449, o17_221, o17_419, o17_119, o17_421, o17_436, o17_241,
   o17_244, o17_182, o17_416, o17_396, o17_450, o17_451, o17_452, o17_373, o17_443, o17_453,
   o17_350, o17_446] (.split [o17_95, o17_263, o17_225, o17_239, o17_454, o17_444, o17_431,
   o17_156, o17_455, o17_123, o17_445] (.leaf [o17_261])
 (.split [o17_194, o17_345, o17_346, o17_395, o17_269, o17_180, o17_11, o17_224, o17_430, o17_14,
   o17_439] (.leaf [o17_261])
 (.leaf [o17_227])
 (.leaf [o17_261])
 (.leaf [o17_261]))
 (.leaf [o17_261])
 (.leaf [o17_261]))
 (.split [o17_95, o17_263, o17_194, o17_414, o17_345, o17_346, o17_395, o17_430, o17_156,
   o17_456, o17_218, o17_123] (.split [o17_444, o17_440, o17_180, o17_441, o17_14, o17_431,
   o17_445] (.leaf [o17_439, o17_442, o17_227])
 (.leaf [o17_130,o17_360,o17_311])
 (.leaf [o17_130,o17_379])
 (.leaf [o17_261]))
 (.split [o17_130,o17_181,o17_440,o17_180,o17_441,o17_360,o17_311] (.leaf [o17_354])
 (.leaf [o17_354])
 (.leaf [o17_354])
 (.leaf [o17_444]))
 (.split [o17_130,o17_302,o17_379,o17_181,o17_269] (.leaf [o17_444,o17_180,o17_65])
 (.leaf [o17_131,o17_180,o17_290])
 (.leaf [o17_261])
 (.leaf [o17_261]))
 (.leaf [o17_261]))
 (.leaf [o17_261])
 (.leaf [o17_261]))
 (.leaf [o17_261]))
theorem okq17x0f2 : (covered 17 dirs17 (0, 1, 3) (0, 1, 0) (1, 0, 1) q17x0f2 |||
  (sunMask% [
      "1z117/1z113/180000000cz10/2z1721/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by decide +kernel

end Sun273568.Triples
