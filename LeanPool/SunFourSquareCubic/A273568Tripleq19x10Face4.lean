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
noncomputable def q19x10f4Part0000 : Tree := (.leaf [o19x6034])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0001 : Tree := (.leaf [o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0002 : Tree := (.leaf [o19x6034])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0003 : Tree := (.leaf [o19x6034])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0006 : Tree := (.split [] q19x10f4Part0002
    q19x10f4Part0003 q19x10f4Part0004 q19x10f4Part0005)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0007 : Tree := (.leaf [o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0008 : Tree := (.split [o19x3400, o19x6161, o19x3721,
    o19x6086,
    o19x3405, o19x3406, o19x6022, o19x3455, o19x6152, o19x6233, o19x6027, o19x6467, o19x3430,
    o19x3737, o19x6043] q19x10f4Part0000 q19x10f4Part0001 q19x10f4Part0006 q19x10f4Part0007)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0009 : Tree := (.leaf [o19x6049, o19x6020, o19x6027])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0010 : Tree := (.leaf [o19x3400,o19x6050,o19x6049])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0011 : Tree := (.leaf [o19x3400,o19x6063,o19x4134])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0012 : Tree := (.leaf [o19x3400,o19x4134,o19x3529])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0013 : Tree := (.split [o19x3721, o19x6086, o19x3405,
    o19x3406, o19x6140, o19x6022, o19x3455, o19x3447,
   o19x6152, o19x6024, o19x3413, o19x6467, o19x6029, o19x3383, o19x6123, o19x6533, o19x3737,
   o19x6043] q19x10f4Part0009 q19x10f4Part0010 q19x10f4Part0011 q19x10f4Part0012)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0014 : Tree := (.leaf [o19x6161, o19x3721, o19x6086,
    o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0015 : Tree := (.leaf [o19x6161,o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0016 : Tree := (.leaf [o19x3721,o19x6533])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0017 : Tree := (.leaf [o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0018 : Tree := (.leaf [o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0019 : Tree := (.split [o19x6086,o19x3405,o19x6140]
    q19x10f4Part0015 q19x10f4Part0016 q19x10f4Part0017 q19x10f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0020 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0024 : Tree := (.split [o19x3796,o19x3744,o19x3963,o19x3931]
    q19x10f4Part0020 q19x10f4Part0021 q19x10f4Part0022 q19x10f4Part0023)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0025 : Tree := (.leaf [o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0026 : Tree := (.leaf [o19x6086,o19x3405])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0028 : Tree := (.leaf [o19x6057])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0029 : Tree := (.split [o19x3796,o19x3744,o19x3931]
    q19x10f4Part0025 q19x10f4Part0026 q19x10f4Part0027 q19x10f4Part0028)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0030 : Tree := (.split [o19x3400, o19x6063, o19x4134,
    o19x3406, o19x6498, o19x6022, o19x3933, o19x3750,
   o19x3998, o19x3373, o19x6233, o19x6292, o19x6316, o19x3430, o19x3431, o19x4140, o19x6043]
    q19x10f4Part0014 q19x10f4Part0019 q19x10f4Part0024 q19x10f4Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0031 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0032 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0034 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0035 : Tree := (.split [o19x6086,
   o19x3405, o19x3406, o19x6022, o19x3455, o19x3933, o19x3413, o19x6533] q19x10f4Part0031
    q19x10f4Part0032 q19x10f4Part0033 q19x10f4Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0036 : Tree := (.leaf [o19x3413])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0038 : Tree := (.leaf [o19x4140])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0040 : Tree := (.split
    [o19x3721,o19x6086,o19x3405,o19x3406,o19x3455,o19x6533,o19x6408] q19x10f4Part0036
    q19x10f4Part0037 q19x10f4Part0038 q19x10f4Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0041 : Tree := (.leaf [o19x6086,
   o19x3405, o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0042 : Tree := (.leaf [o19x3721,o19x6086,o19x3405])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0043 : Tree := (.leaf [o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0044 : Tree := (.leaf [o19x3405,o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0045 : Tree := (.split [o19x6265, o19x6022, o19x3933,
    o19x3373, o19x4006, o19x6428, o19x4140] q19x10f4Part0041 q19x10f4Part0042 q19x10f4Part0043
    q19x10f4Part0044)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0046 : Tree := (.leaf [o19x3455,o19x4140])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0047 : Tree := (.leaf [o19x3455])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0048 : Tree := (.leaf [o19x6265,o19x6227])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0049 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0050 : Tree := (.split
    [o19x3721,o19x3405,o19x3917,o19x3933,o19x6533] q19x10f4Part0046 q19x10f4Part0047
    q19x10f4Part0048 q19x10f4Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0051 : Tree := (.split [o19x3400, o19x3602, o19x6299,
    o19x4134, o19x6140, o19x6534, o19x3750, o19x3998,
   o19x3853, o19x6292, o19x6186, o19x6343, o19x4159, o19x4158, o19x3399] q19x10f4Part0035
    q19x10f4Part0040 q19x10f4Part0045 q19x10f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0052 : Tree := (.split [o19x6044, o19x3450, o19x6045,
    o19x3404, o19x3739, o19x6046, o19x3462,
    o19x3408, o19x6359, o19x6358, o19x6030, o19x3565, o19x3924, o19x4009, o19x6471, o19x6410,
    o19x6033, o19x4131, o19x3926, o19x3724, o19x6469, o19x3466, o19x6202, o19x4132, o19x4133,
    o19x6324, o19x6315, o19x3440, o19x6177] q19x10f4Part0008 q19x10f4Part0013 q19x10f4Part0030
    q19x10f4Part0051)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0053 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0054 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0055 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0056 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0057 : Tree := (.split [o19x3450, o19x6050,
   o19x3362, o19x6051, o19x6057, o19x3404, o19x6086, o19x3405, o19x6068, o19x4134, o19x3570,
   o19x3369, o19x6152] q19x10f4Part0053 q19x10f4Part0054 q19x10f4Part0055 q19x10f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0058 : Tree := (.leaf [o19x3621,o19x3450,o19x3567,o19x3362])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0059 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0060 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0063 : Tree := (.split [o19x6044, o19x6086, o19x3405,
    o19x6537] q19x10f4Part0059 q19x10f4Part0060 q19x10f4Part0061 q19x10f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0064 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0065 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0066 : Tree := (.leaf [o19x3940])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0067 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0068 : Tree := (.split
    [o19x3567,o19x3362,o19x3566,o19x3405,o19x6061,o19x6148,o19x3534] q19x10f4Part0064
    q19x10f4Part0065 q19x10f4Part0066 q19x10f4Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0069 : Tree := (.leaf [o19x3405])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0070 : Tree := (.leaf [o19x3405,o19x6211])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0071 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0072 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0073 : Tree := (.split [o19x6044,o19x3933,o19x6292]
    q19x10f4Part0069 q19x10f4Part0070 q19x10f4Part0071 q19x10f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0074 : Tree := (.leaf [o19x3362, o19x6046,
   o19x3405, o19x6428, o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0075 : Tree := (.leaf [o19x3567,o19x3362,o19x3634,o19x3405])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0076 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0077 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0078 : Tree := (.split [o19x3566, o19x6299, o19x3940,
    o19x6211, o19x3933, o19x3827] q19x10f4Part0074 q19x10f4Part0075 q19x10f4Part0076
    q19x10f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0079 : Tree := (.split [o19x3450, o19x6057, o19x3739,
    o19x3815, o19x6195, o19x3462, o19x4134, o19x3369,
   o19x3801, o19x3750, o19x3892, o19x6536, o19x6390, o19x6204, o19x3926, o19x6343, o19x3466,
   o19x6202] q19x10f4Part0063 q19x10f4Part0068 q19x10f4Part0073 q19x10f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0080 : Tree := (.leaf [o19x3621,
   o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0081 : Tree := (.leaf [o19x3621,o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0082 : Tree := (.leaf [o19x3567,o19x3933])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0083 : Tree := (.leaf [o19x6206,o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0084 : Tree := (.leaf [o19x3933])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0085 : Tree := (.leaf [o19x6235,o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0086 : Tree := (.split
    [o19x3450,o19x3913,o19x3914,o19x4134,o19x3369] q19x10f4Part0082 q19x10f4Part0083
    q19x10f4Part0084 q19x10f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0087 : Tree := (.leaf [o19x6242,o19x6235,o19x6206,o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0088 : Tree := (.split [o19x3362, o19x3634, o19x4004,
    o19x4050, o19x6057, o19x3739, o19x3815, o19x3566,
   o19x6195, o19x3954, o19x6068, o19x3649, o19x6130, o19x3938, o19x3750, o19x3892, o19x3999,
   o19x3520, o19x3834, o19x6194, o19x4174, o19x6204, o19x6377, o19x3534] q19x10f4Part0080
    q19x10f4Part0081 q19x10f4Part0086 q19x10f4Part0087)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0089 : Tree := (.split [o19x3400, o19x3721, o19x6247,
    o19x6045, o19x3602, o19x3442, o19x6119, o19x6047,
   o19x6131, o19x3917, o19x3455, o19x3529, o19x6070, o19x6059, o19x6182, o19x6205, o19x4118,
   o19x3644, o19x6372, o19x3853, o19x4127, o19x6030, o19x3730, o19x6417, o19x6083, o19x3731,
   o19x6535, o19x6419, o19x6186, o19x6178, o19x4067, o19x6420, o19x6190, o19x6082, o19x6362,
   o19x6350, o19x4150, o19x6352, o19x6533, o19x6319, o19x6408] q19x10f4Part0057 q19x10f4Part0058
    q19x10f4Part0079 q19x10f4Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0090 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0092 : Tree := (.leaf [o19x6210])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0093 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0094 : Tree := (.split [o19x3374, o19x3963, o19x6513]
    q19x10f4Part0090 q19x10f4Part0091 q19x10f4Part0092 q19x10f4Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0097 : Tree := (.leaf [o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0098 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0099 : Tree := (.split [o19x6057,o19x3404,o19x3963]
    q19x10f4Part0095 q19x10f4Part0096 q19x10f4Part0097 q19x10f4Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0100 : Tree := (.leaf [o19x6057,o19x6226,o19x6210])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0101 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0102 : Tree := (.split [o19x3400, o19x6045, o19x3739,
   o19x6265, o19x3796, o19x6022, o19x6359, o19x6278, o19x3373, o19x4052, o19x3990, o19x6505,
   o19x4131, o19x3485, o19x4064, o19x6319, o19x3397] q19x10f4Part0094 q19x10f4Part0099
    q19x10f4Part0100 q19x10f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0104 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0105 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0106 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0107 : Tree := (.split [o19x3404, o19x6265, o19x3408,
   o19x6022] q19x10f4Part0103 q19x10f4Part0104 q19x10f4Part0105 q19x10f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0108 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0109 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0110 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0111 : Tree := (.split [o19x3400, o19x6045, o19x6057,
    o19x3739, o19x6227, o19x3750, o19x6372, o19x4052,
   o19x4131, o19x6343, o19x6533, o19x3963, o19x6319] q19x10f4Part0107 q19x10f4Part0108
    q19x10f4Part0109 q19x10f4Part0110)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0112 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0113 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0114 : Tree := (.split [o19x6044, o19x3450, o19x6248,
    o19x6299, o19x6046, o19x3982, o19x3462, o19x6191,
   o19x4134, o19x4037, o19x3933, o19x3412, o19x6428, o19x4015, o19x4157, o19x3910, o19x4132,
   o19x6350, o19x3744, o19x3931, o19x4158, o19x6312] q19x10f4Part0102 q19x10f4Part0111
    q19x10f4Part0112 q19x10f4Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0115 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f4Part0116 : Tree := (.split [] q19x10f4Part0052
    q19x10f4Part0089 q19x10f4Part0114 q19x10f4Part0115)

/-- Generated certificate tree. -/
noncomputable def q19x10f4 : Tree := q19x10f4Part0116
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
