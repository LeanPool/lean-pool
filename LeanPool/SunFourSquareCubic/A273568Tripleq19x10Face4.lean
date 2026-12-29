/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x10f4` for the tripleq19x10face4 case. -/
noncomputable def q19x10f4 : Tree :=
  (.split [] (.split [o19x6044, o19x3450, o19x6045, o19x3404, o19x3739, o19x6046, o19x3462,
    o19x3408, o19x6359, o19x6358, o19x6030, o19x3565, o19x3924, o19x4009, o19x6471, o19x6410,
    o19x6033, o19x4131, o19x3926, o19x3724, o19x6469, o19x3466, o19x6202, o19x4132, o19x4133,
    o19x6324, o19x6315, o19x3440, o19x6177] (.split [o19x3400, o19x6161, o19x3721, o19x6086,
    o19x3405, o19x3406, o19x6022, o19x3455, o19x6152, o19x6233, o19x6027, o19x6467, o19x3430,
    o19x3737, o19x6043] (.leaf [o19x6034])
 (.leaf [o19x6140])
 (.split [] (.leaf [o19x6034])
 (.leaf [o19x6034])
 (.leaf [])
 (.leaf []))
 (.leaf [o19x6140]))
 (.split [o19x3721, o19x6086, o19x3405, o19x3406, o19x6140, o19x6022, o19x3455, o19x3447,
   o19x6152, o19x6024, o19x3413, o19x6467, o19x6029, o19x3383, o19x6123, o19x6533, o19x3737,
   o19x6043] (.leaf [o19x6049, o19x6020, o19x6027])
 (.leaf [o19x3400,o19x6050,o19x6049])
 (.leaf [o19x3400,o19x6063,o19x4134])
 (.leaf [o19x3400,o19x4134,o19x3529]))
 (.split [o19x3400, o19x6063, o19x4134, o19x3406, o19x6498, o19x6022, o19x3933, o19x3750,
   o19x3998, o19x3373, o19x6233, o19x6292, o19x6316, o19x3430, o19x3431, o19x4140, o19x6043]
   (.leaf [o19x6161, o19x3721, o19x6086, o19x3796])
 (.split [o19x6086,o19x3405,o19x6140] (.leaf [o19x6161,o19x3721])
 (.leaf [o19x3721,o19x6533])
 (.leaf [o19x3796])
 (.leaf [o19x3796]))
 (.split [o19x3796,o19x3744,o19x3963,o19x3931] (.leaf [o19x6161])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x3796,o19x3744,o19x3931] (.leaf [o19x6140])
 (.leaf [o19x6086,o19x3405])
 (.leaf [])
 (.leaf [o19x6057])))
 (.split [o19x3400, o19x3602, o19x6299, o19x4134, o19x6140, o19x6534, o19x3750, o19x3998,
   o19x3853, o19x6292, o19x6186, o19x6343, o19x4159, o19x4158, o19x3399] (.split [o19x6086,
   o19x3405, o19x3406, o19x6022, o19x3455, o19x3933, o19x3413, o19x6533] (.leaf [o19x3721])
 (.leaf [o19x3721])
 (.leaf [])
 (.leaf [o19x3721]))
 (.split [o19x3721,o19x6086,o19x3405,o19x3406,o19x3455,o19x6533,o19x6408] (.leaf [o19x3413])
 (.leaf [])
 (.leaf [o19x4140])
 (.leaf []))
 (.split [o19x6265, o19x6022, o19x3933, o19x3373, o19x4006, o19x6428, o19x4140] (.leaf [o19x6086,
   o19x3405, o19x3796])
 (.leaf [o19x3721,o19x6086,o19x3405])
 (.leaf [o19x3796])
 (.leaf [o19x3405,o19x3796]))
 (.split [o19x3721,o19x3405,o19x3917,o19x3933,o19x6533] (.leaf [o19x3455,o19x4140])
 (.leaf [o19x3455])
 (.leaf [o19x6265,o19x6227])
 (.leaf [o19x6231]))))
 (.split [o19x3400, o19x3721, o19x6247, o19x6045, o19x3602, o19x3442, o19x6119, o19x6047,
   o19x6131, o19x3917, o19x3455, o19x3529, o19x6070, o19x6059, o19x6182, o19x6205, o19x4118,
   o19x3644, o19x6372, o19x3853, o19x4127, o19x6030, o19x3730, o19x6417, o19x6083, o19x3731,
   o19x6535, o19x6419, o19x6186, o19x6178, o19x4067, o19x6420, o19x6190, o19x6082, o19x6362,
   o19x6350, o19x4150, o19x6352, o19x6533, o19x6319, o19x6408] (.split [o19x3450, o19x6050,
   o19x3362, o19x6051, o19x6057, o19x3404, o19x6086, o19x3405, o19x6068, o19x4134, o19x3570,
   o19x3369, o19x6152] (.leaf [o19x3621])
 (.leaf [o19x3621])
 (.leaf [o19x3621])
 (.leaf [o19x3621]))
 (.leaf [o19x3621,o19x3450,o19x3567,o19x3362])
 (.split [o19x3450, o19x6057, o19x3739, o19x3815, o19x6195, o19x3462, o19x4134, o19x3369,
   o19x3801, o19x3750, o19x3892, o19x6536, o19x6390, o19x6204, o19x3926, o19x6343, o19x3466,
   o19x6202] (.split [o19x6044, o19x6086, o19x3405, o19x6537] (.leaf [o19x3621])
 (.leaf [o19x3621])
 (.leaf [])
 (.leaf []))
 (.split [o19x3567,o19x3362,o19x3566,o19x3405,o19x6061,o19x6148,o19x3534] (.leaf [o19x3621])
 (.leaf [o19x3621])
 (.leaf [o19x3940])
 (.leaf [o19x3621]))
 (.split [o19x6044,o19x3933,o19x6292] (.leaf [o19x3405])
 (.leaf [o19x3405,o19x6211])
 (.leaf [o19x6231])
 (.leaf [o19x6231]))
 (.split [o19x3566, o19x6299, o19x3940, o19x6211, o19x3933, o19x3827] (.leaf [o19x3362, o19x6046,
   o19x3405, o19x6428, o19x6148])
 (.leaf [o19x3567,o19x3362,o19x3634,o19x3405])
 (.leaf [o19x6231])
 (.leaf [o19x6231])))
 (.split [o19x3362, o19x3634, o19x4004, o19x4050, o19x6057, o19x3739, o19x3815, o19x3566,
   o19x6195, o19x3954, o19x6068, o19x3649, o19x6130, o19x3938, o19x3750, o19x3892, o19x3999,
   o19x3520, o19x3834, o19x6194, o19x4174, o19x6204, o19x6377, o19x3534] (.leaf [o19x3621,
   o19x3450])
 (.leaf [o19x3621,o19x3752])
 (.split [o19x3450,o19x3913,o19x3914,o19x4134,o19x3369] (.leaf [o19x3567,o19x3933])
 (.leaf [o19x6206,o19x3567])
 (.leaf [o19x3933])
 (.leaf [o19x6235,o19x3567]))
 (.leaf [o19x6242,o19x6235,o19x6206,o19x3567])))
 (.split [o19x6044, o19x3450, o19x6248, o19x6299, o19x6046, o19x3982, o19x3462, o19x6191,
   o19x4134, o19x4037, o19x3933, o19x3412, o19x6428, o19x4015, o19x4157, o19x3910, o19x4132,
   o19x6350, o19x3744, o19x3931, o19x4158, o19x6312] (.split [o19x3400, o19x6045, o19x3739,
   o19x6265, o19x3796, o19x6022, o19x6359, o19x6278, o19x3373, o19x4052, o19x3990, o19x6505,
   o19x4131, o19x3485, o19x4064, o19x6319, o19x3397] (.split [o19x3374, o19x3963, o19x6513]
   (.leaf [o19x6161])
 (.leaf [])
 (.leaf [o19x6210])
 (.leaf [o19x6161]))
 (.split [o19x6057,o19x3404,o19x3963] (.leaf [])
 (.leaf [])
 (.leaf [o19x6161])
 (.leaf [o19x6231]))
 (.leaf [o19x6057,o19x6226,o19x6210])
 (.leaf [o19x6231]))
 (.split [o19x3400, o19x6045, o19x6057, o19x3739, o19x6227, o19x3750, o19x6372, o19x4052,
   o19x4131, o19x6343, o19x6533, o19x3963, o19x6319] (.split [o19x3404, o19x6265, o19x3408,
   o19x6022] (.leaf [])
 (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231]))
 (.leaf [o19x6231])
 (.leaf [o19x6231])
 (.leaf [o19x6231]))
 (.leaf [o19x6231])
 (.leaf [o19x6231]))
 (.leaf [o19x6231]))
theorem okq19x10f4 : (covered 19 dirs19 (5, 2, 5) (0, 0, 1) (1, 1, 0) q19x10f4 |||
  (sunMask% [
      "2z23/4z46/1z369/8z104/1z2226/4z24/4z31/1z48/2z34/2z332/1z80/4z42/2z766/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
