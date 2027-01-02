/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x6f4` for the tripleq19x6face4 case. -/
noncomputable def q19x6f4Part0000 : Tree := (.leaf [o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0001 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0002 : Tree := (.leaf [o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0003 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0004 : Tree := (.split [o19x3432, o19x4719, o19x4717,
    o19x3555,
    o19x4688, o19x3970] q19x6f4Part0000 q19x6f4Part0001 q19x6f4Part0002 q19x6f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0005 : Tree := (.leaf [o19x3432,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0006 : Tree := (.leaf [o19x5041,o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0007 : Tree := (.leaf [o19x3432,o19x5041,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0008 : Tree := (.leaf [o19x3432,o19x5041])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0009 : Tree := (.split
    [o19x4719,o19x4717,o19x4108,o19x3555,o19x4688] q19x6f4Part0005 q19x6f4Part0006
    q19x6f4Part0007 q19x6f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0010 : Tree := (.leaf [o19x4754,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0011 : Tree := (.leaf [o19x5041,o19x3955,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0012 : Tree := (.leaf [o19x4754,o19x4919,o19x5041,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0013 : Tree := (.leaf [o19x4919,o19x5041,o19x3955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0014 : Tree := (.split
    [o19x3432,o19x3543,o19x4717,o19x3972,o19x3970] q19x6f4Part0010 q19x6f4Part0011
    q19x6f4Part0012 q19x6f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0015 : Tree := (.leaf [o19x4688,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0016 : Tree := (.leaf [o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0017 : Tree := (.leaf [o19x4919,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0018 : Tree := (.leaf [o19x4919,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0019 : Tree := (.split
    [o19x3432,o19x4719,o19x4717,o19x3555,o19x5041,o19x3955] q19x6f4Part0015 q19x6f4Part0016
    q19x6f4Part0017 q19x6f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0020 : Tree := (.split [o19x4714, o19x3401, o19x4716,
    o19x3364, o19x4697,
    o19x3402, o19x4676, o19x3368, o19x3964, o19x4966, o19x4677, o19x3434, o19x3409, o19x3459,
    o19x4701, o19x3518, o19x4703, o19x3474, o19x3706, o19x4679, o19x4893, o19x4705, o19x3423,
    o19x4687, o19x4711, o19x3927, o19x4695] q19x6f4Part0004 q19x6f4Part0009 q19x6f4Part0014
    q19x6f4Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0021 : Tree := (.leaf [o19x3434, o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0022 : Tree := (.leaf [o19x4738,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0023 : Tree := (.leaf [o19x3434,o19x3518,o19x4688,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0024 : Tree := (.leaf [o19x4738,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0025 : Tree := (.split [o19x4714, o19x4697, o19x3453,
    o19x3706, o19x4679,
   o19x3384, o19x3423, o19x4760, o19x3558, o19x3927] q19x6f4Part0021 q19x6f4Part0022
    q19x6f4Part0023 q19x6f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0026 : Tree := (.leaf
    [o19x4736,o19x4764,o19x4738,o19x3453,o19x4756,o19x3605])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0027 : Tree := (.leaf [o19x3518, o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0028 : Tree := (.leaf [o19x4095,o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0029 : Tree := (.leaf [o19x4144,o19x4919,o19x3518])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0030 : Tree := (.leaf [o19x4144,o19x4095,o19x4919])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0031 : Tree := (.split [o19x4714, o19x4753, o19x3432,
    o19x3434, o19x3706, o19x4679, o19x3423, o19x4923,
   o19x5042, o19x3927] q19x6f4Part0027 q19x6f4Part0028 q19x6f4Part0029 q19x6f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0032 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0033 : Tree := (.leaf [o19x4756])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0034 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0035 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0036 : Tree := (.split
    [o19x4714,o19x4736,o19x3453,o19x3605,o19x3927] q19x6f4Part0032 q19x6f4Part0033
    q19x6f4Part0034 q19x6f4Part0035)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0037 : Tree := (.split [o19x3401, o19x3568, o19x4716,
    o19x3364, o19x3402, o19x4675, o19x3366, o19x4719,
   o19x4698, o19x4717, o19x3368, o19x3409, o19x4772, o19x4678, o19x3984, o19x4761, o19x4763,
   o19x4701, o19x4108, o19x3555, o19x4703, o19x3474, o19x3514, o19x4759, o19x3435, o19x3375,
   o19x4816, o19x5041, o19x4705, o19x3477, o19x4707, o19x3444, o19x4139, o19x4687, o19x4725,
   o19x4689, o19x3727, o19x4695] q19x6f4Part0025 q19x6f4Part0026 q19x6f4Part0031
    q19x6f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0038 : Tree := (.leaf [o19x4716, o19x3402,
   o19x4754, o19x5046])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0039 : Tree := (.leaf [o19x3402,o19x4717,o19x4966])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0040 : Tree := (.leaf [o19x4754,o19x3976])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0041 : Tree := (.leaf [o19x4717])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0042 : Tree := (.split [o19x3364, o19x3543, o19x4677,
    o19x3819, o19x5041, o19x4687] q19x6f4Part0038 q19x6f4Part0039 q19x6f4Part0040
    q19x6f4Part0041)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0043 : Tree := (.leaf [o19x3402, o19x4677, o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0044 : Tree := (.leaf [o19x3402,o19x3393])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0045 : Tree := (.leaf [o19x3543,o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0046 : Tree := (.leaf [o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0047 : Tree := (.split [o19x4716, o19x3364, o19x4144,
    o19x4717, o19x4966, o19x4679, o19x5041, o19x4687] q19x6f4Part0043 q19x6f4Part0044
    q19x6f4Part0045 q19x6f4Part0046)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0048 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0049 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0050 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0051 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0052 : Tree := (.split
    [o19x3543,o19x3976,o19x3878,o19x3819,o19x5047,o19x4679,o19x4048] q19x6f4Part0048
    q19x6f4Part0049 q19x6f4Part0050 q19x6f4Part0051)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0053 : Tree := (.leaf [o19x3364, o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0054 : Tree := (.leaf [o19x3751,o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0055 : Tree := (.leaf [o19x3751,o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0056 : Tree := (.leaf [o19x3751,o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0057 : Tree := (.split [o19x4716, o19x4144, o19x4717,
    o19x3819, o19x4759, o19x5047, o19x5041, o19x4687] q19x6f4Part0053 q19x6f4Part0054
    q19x6f4Part0055 q19x6f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0058 : Tree := (.split [o19x4714, o19x3401, o19x4753,
    o19x4697, o19x4675, o19x3432, o19x3972, o19x3434,
   o19x4919, o19x4763, o19x3518, o19x3968, o19x3706, o19x4816, o19x4893, o19x4139, o19x3971,
   o19x3712, o19x4775, o19x4722, o19x5043, o19x3423, o19x3673, o19x5044, o19x4922, o19x4923,
   o19x4826, o19x4711, o19x4907, o19x4902, o19x5042, o19x3970, o19x3927, o19x5045] q19x6f4Part0042
    q19x6f4Part0047 q19x6f4Part0052 q19x6f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0059 : Tree := (.leaf [o19x3402,
   o19x4108, o19x3518, o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0060 : Tree := (.leaf [o19x3751,o19x3402,o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0061 : Tree := (.leaf [o19x3751,o19x4679,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0062 : Tree := (.leaf [o19x3751,o19x5049,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0063 : Tree := (.split [o19x3401, o19x3364, o19x4697,
    o19x3434,
   o19x3968, o19x3706, o19x4816, o19x4893, o19x3673, o19x4826, o19x3590] q19x6f4Part0059
    q19x6f4Part0060 q19x6f4Part0061 q19x6f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0064 : Tree := (.leaf [o19x4736, o19x3605])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0065 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0066 : Tree := (.leaf [o19x5050])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0067 : Tree := (.leaf [o19x3605,o19x5050])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0068 : Tree := (.split [o19x3751, o19x3401, o19x3364,
    o19x3603, o19x4991, o19x4816, o19x4893, o19x5049] q19x6f4Part0064 q19x6f4Part0065
    q19x6f4Part0066 q19x6f4Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0069 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0070 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0071 : Tree := (.leaf [o19x3401,o19x3819,o19x4955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0072 : Tree := (.leaf [o19x3401,o19x4955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0073 : Tree := (.split [o19x3751, o19x3364, o19x3932,
    o19x3434, o19x4816, o19x5049, o19x5051, o19x5052,
   o19x4940, o19x4148] q19x6f4Part0069 q19x6f4Part0070 q19x6f4Part0071 q19x6f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0074 : Tree := (.leaf [o19x3401,
   o19x3364, o19x4816, o19x5051, o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0075 : Tree := (.leaf
    [o19x3603,o19x4991,o19x4816,o19x5054,o19x3605,o19x4175,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0076 : Tree := (.leaf
    [o19x3364,o19x4816,o19x5054,o19x5030,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0077 : Tree := (.leaf
    [o19x5011,o19x4989,o19x5054,o19x3605,o19x4175,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0078 : Tree := (.split [o19x3751, o19x3932, o19x3435,
    o19x5049, o19x5050, o19x5053, o19x4148] q19x6f4Part0074 q19x6f4Part0075 q19x6f4Part0076
    q19x6f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0079 : Tree := (.split [o19x4714, o19x4716, o19x4753,
    o19x3432, o19x5033, o19x4144, o19x4717, o19x3972,
   o19x4095, o19x4966, o19x4919, o19x3409, o19x4763, o19x3633, o19x4759, o19x3937, o19x4149,
   o19x5041, o19x4139, o19x4748, o19x4687, o19x4923, o19x4907, o19x5042, o19x3927, o19x5048,
   o19x4147, o19x3728, o19x3855, o19x5045] q19x6f4Part0063 q19x6f4Part0068 q19x6f4Part0073
    q19x6f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0080 : Tree := (.split [o19x3441, o19x4964, o19x4696,
    o19x3365, o19x4915, o19x4777, o19x4822,
    o19x4699, o19x3370, o19x4702, o19x3490, o19x3537, o19x3414, o19x3416, o19x3465, o19x4823,
    o19x3417, o19x4681, o19x3379, o19x4129, o19x4130, o19x4684, o19x3464, o19x4710, o19x4912,
    o19x5040, o19x4712, o19x5037, o19x4692, o19x4824, o19x4833, o19x3611, o19x3930, o19x4039,
    o19x3439, o19x4918, o19x4729] q19x6f4Part0020 q19x6f4Part0037 q19x6f4Part0058
    q19x6f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0081 : Tree := (.leaf [o19x3401, o19x3441, o19x3364,
   o19x4698, o19x3664, o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0082 : Tree := (.leaf [o19x3364, o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0083 : Tree := (.leaf [o19x4814,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0084 : Tree := (.leaf [o19x3364,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0085 : Tree := (.leaf [o19x4814,o19x4810,o19x4136,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0086 : Tree := (.split [o19x3751, o19x3624, o19x4698,
    o19x4787, o19x3519, o19x3740, o19x4681, o19x3385,
   o19x4863, o19x4039] q19x6f4Part0082 q19x6f4Part0083 q19x6f4Part0084 q19x6f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0087 : Tree := (.leaf [o19x3664])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0088 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0089 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0090 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0091 : Tree := (.split
    [o19x3751,o19x3401,o19x4698,o19x3740,o19x4863] q19x6f4Part0087 q19x6f4Part0088
    q19x6f4Part0089 q19x6f4Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0092 : Tree := (.leaf [o19x4915, o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0093 : Tree := (.leaf [o19x4810,o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0094 : Tree := (.leaf [o19x4915,o19x3916,o19x4730])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0095 : Tree := (.leaf [o19x3916,o19x4730,o19x4810])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0096 : Tree := (.split [o19x3751, o19x3658, o19x4864,
    o19x4814, o19x4787, o19x3519, o19x3740, o19x3417,
   o19x4136, o19x4863] q19x6f4Part0092 q19x6f4Part0093 q19x6f4Part0094 q19x6f4Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0097 : Tree := (.split [o19x4736, o19x3568, o19x4738,
    o19x4716, o19x3402, o19x4675,
   o19x3366, o19x4719, o19x4717, o19x3368, o19x3686, o19x3453, o19x3409, o19x4678, o19x3984,
   o19x4699, o19x4757, o19x4786, o19x4758, o19x4703, o19x3474, o19x3415, o19x4759, o19x4825,
   o19x3465, o19x4743, o19x4120, o19x3985, o19x4045, o19x3477, o19x3379, o19x4684, o19x3384,
   o19x4689, o19x4745, o19x4848, o19x5048, o19x3728] q19x6f4Part0081 q19x6f4Part0086
    q19x6f4Part0091 q19x6f4Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0098 : Tree := (.leaf [o19x4045,
   o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0099 : Tree := (.leaf [o19x4864,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0100 : Tree := (.leaf [o19x4864,o19x4045])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0101 : Tree := (.leaf [o19x4864,o19x4045,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0102 : Tree := (.split [o19x3366, o19x3409, o19x4757,
    o19x4786, o19x3535] q19x6f4Part0098 q19x6f4Part0099 q19x6f4Part0100 q19x6f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0103 : Tree := (.leaf [o19x4757])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0104 : Tree := (.leaf [o19x4732])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0105 : Tree := (.leaf [o19x4757])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0106 : Tree := (.leaf [o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0107 : Tree := (.split
    [o19x4864,o19x3366,o19x3409,o19x4786,o19x4865,o19x3535] q19x6f4Part0103 q19x6f4Part0104
    q19x6f4Part0105 q19x6f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0108 : Tree := (.leaf [o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0109 : Tree := (.leaf [o19x4865,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0110 : Tree := (.leaf [o19x3916,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0111 : Tree := (.leaf [o19x3916,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0112 : Tree := (.split
    [o19x4864,o19x3366,o19x3409,o19x4786,o19x4045,o19x5058] q19x6f4Part0108 q19x6f4Part0109
    q19x6f4Part0110 q19x6f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0113 : Tree := (.leaf [o19x4045,o19x5058,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0114 : Tree := (.leaf [o19x3681,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0115 : Tree := (.leaf [o19x3916,o19x4045,o19x5058])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0116 : Tree := (.leaf [o19x3681,o19x3916,o19x4045,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0117 : Tree := (.split
    [o19x3792,o19x4866,o19x4981,o19x3409,o19x4865] q19x6f4Part0113 q19x6f4Part0114
    q19x6f4Part0115 q19x6f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0118 : Tree := (.split [o19x3751, o19x4736, o19x3568,
    o19x4738, o19x4675, o19x3624, o19x3468, o19x3915,
   o19x3451, o19x4814, o19x4717, o19x4965, o19x4678, o19x4751, o19x4810, o19x4703, o19x3474,
   o19x4825, o19x4787, o19x3519, o19x3985, o19x3521, o19x3579, o19x3740, o19x3384, o19x4863,
   o19x3728] q19x6f4Part0102 q19x6f4Part0107 q19x6f4Part0112 q19x6f4Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0119 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0120 : Tree := (.leaf [o19x3401,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0121 : Tree := (.leaf [o19x4175,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0122 : Tree := (.leaf [o19x4175])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0123 : Tree := (.split [o19x4714, o19x4736, o19x4738,
    o19x4777,
   o19x3937, o19x4120, o19x3521, o19x5062] q19x6f4Part0119 q19x6f4Part0120 q19x6f4Part0121
    q19x6f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0124 : Tree := (.leaf [o19x4714, o19x4675, o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0125 : Tree := (.leaf [o19x4675,o19x4757,o19x4810,o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0126 : Tree := (.leaf [o19x4714,o19x5030,o19x5062])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0127 : Tree := (.leaf [o19x4714,o19x3519,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0128 : Tree := (.split [o19x4736, o19x4738, o19x3624,
    o19x4814, o19x4989, o19x4787, o19x4120, o19x3521,
   o19x3740, o19x4983, o19x4978] q19x6f4Part0124 q19x6f4Part0125 q19x6f4Part0126
    q19x6f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0129 : Tree := (.leaf [o19x4777,
   o19x3937, o19x4120, o19x4692, o19x5053, o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0130 : Tree := (.leaf
    [o19x4736,o19x4738,o19x4120,o19x3729,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0131 : Tree := (.leaf
    [o19x4154,o19x3968,o19x4692,o19x5053,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0132 : Tree := (.leaf
    [o19x4738,o19x4120,o19x3852,o19x5053,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0133 : Tree := (.split [o19x4714, o19x5033, o19x4699,
    o19x5054, o19x4175, o19x5030, o19x5062] q19x6f4Part0129 q19x6f4Part0130 q19x6f4Part0131
    q19x6f4Part0132)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0134 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0135 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0136 : Tree := (.leaf [o19x4736,o19x3925])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0137 : Tree := (.leaf [o19x4736,o19x4980,o19x3925])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0138 : Tree := (.split [o19x4714, o19x4738, o19x5033,
    o19x4814, o19x4120, o19x5030, o19x3852, o19x5062,
   o19x3729, o19x5063] q19x6f4Part0134 q19x6f4Part0135 q19x6f4Part0136 q19x6f4Part0137)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0139 : Tree := (.split [o19x3751, o19x3568, o19x3658,
    o19x4864, o19x4915, o19x3915, o19x4717, o19x3916,
   o19x4730, o19x3932, o19x4981, o19x3409, o19x3984, o19x4822, o19x3465, o19x4045, o19x4991,
   o19x4823, o19x3417, o19x4136, o19x4077, o19x4139, o19x5059, o19x4863, o19x5060, o19x5061,
   o19x4687, o19x5048, o19x3728, o19x3398] q19x6f4Part0123 q19x6f4Part0128 q19x6f4Part0133
    q19x6f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0140 : Tree := (.leaf [o19x4675, o19x4789])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0141 : Tree := (.leaf [o19x4675,o19x3451,o19x4980])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0142 : Tree := (.leaf [o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0143 : Tree := (.leaf [o19x4980,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0144 : Tree := (.split [o19x3568, o19x4738, o19x3915,
    o19x4730, o19x3409, o19x3519, o19x4045, o19x3728] q19x6f4Part0140 q19x6f4Part0141
    q19x6f4Part0142 q19x6f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0145 : Tree := (.leaf [o19x4675, o19x3915,
   o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0146 : Tree := (.leaf [o19x3568,o19x3681,o19x4675,o19x3851])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0147 : Tree := (.leaf [o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0148 : Tree := (.leaf [o19x3681,o19x4982])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0149 : Tree := (.split [o19x4738, o19x3451, o19x4980,
    o19x4866, o19x4045, o19x3728] q19x6f4Part0145 q19x6f4Part0146 q19x6f4Part0147
    q19x6f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0150 : Tree := (.leaf [o19x4714, o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0151 : Tree := (.leaf [o19x4738,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0152 : Tree := (.leaf [o19x4714,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0153 : Tree := (.leaf [o19x4714,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0154 : Tree := (.split [o19x3568, o19x4980, o19x4730,
    o19x3409, o19x3984, o19x4160, o19x4045, o19x3728] q19x6f4Part0150 q19x6f4Part0151
    q19x6f4Part0152 q19x6f4Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0155 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0156 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0157 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0158 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0159 : Tree := (.split
    [o19x4982,o19x4870,o19x4980,o19x4866,o19x4160,o19x3519,o19x4995] q19x6f4Part0155
    q19x6f4Part0156 q19x6f4Part0157 q19x6f4Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0160 : Tree := (.split [o19x3751, o19x4736, o19x3658,
    o19x3402, o19x3624, o19x3792, o19x4814, o19x3916,
   o19x4981, o19x4989, o19x4810, o19x3465, o19x4787, o19x4120, o19x3521, o19x3579, o19x3740,
   o19x3417, o19x4136, o19x4077, o19x3655, o19x3934, o19x4865, o19x4863, o19x5061, o19x4858,
   o19x4977, o19x4075, o19x3592, o19x3936, o19x5048, o19x4996, o19x4978, o19x5064] q19x6f4Part0144
    q19x6f4Part0149 q19x6f4Part0154 q19x6f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0161 : Tree := (.split [o19x4764, o19x4973, o19x3738,
    o19x4718, o19x4095, o19x3603, o19x4763, o19x4815,
   o19x5026, o19x4702, o19x3537, o19x4861, o19x3633, o19x3435, o19x4727, o19x4149, o19x4076,
   o19x3523, o19x4092, o19x4079, o19x4055, o19x3626, o19x4737, o19x3605, o19x3597, o19x4849,
   o19x3901, o19x3387, o19x5055, o19x4760, o19x3558, o19x4725, o19x4923, o19x5056, o19x4931,
   o19x3727, o19x5057] q19x6f4Part0097 q19x6f4Part0118 q19x6f4Part0139 q19x6f4Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0162 : Tree := (.leaf [o19x3401, o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0163 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0164 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0165 : Tree := (.leaf [o19x3765,o19x5059])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0166 : Tree := (.leaf [o19x3765,o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0167 : Tree := (.split
    [o19x3845,o19x3537,o19x3712,o19x5049,o19x3673] q19x6f4Part0163 q19x6f4Part0164
    q19x6f4Part0165 q19x6f4Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0168 : Tree := (.leaf
    [o19x4754,o19x3765,o19x5059,o19x3712,o19x5049,o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0169 : Tree := (.leaf [o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0171 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0172 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0173 : Tree := (.split
    [o19x3845,o19x3879,o19x3765,o19x5049,o19x3988] q19x6f4Part0169 q19x6f4Part0170
    q19x6f4Part0171 q19x6f4Part0172)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0174 : Tree := (.split [o19x4714,
   o19x4753, o19x4675, o19x3432, o19x3543, o19x3972, o19x3434, o19x3819, o19x4937, o19x3490,
   o19x3937, o19x4893, o19x4917, o19x3971, o19x4141, o19x3979, o19x4692, o19x4833, o19x3611]
    q19x6f4Part0162 q19x6f4Part0167 q19x6f4Part0168 q19x6f4Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0175 : Tree := (.leaf [o19x4816,
   o19x3673, o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0176 : Tree := (.leaf
    [o19x4816,o19x5054,o19x3511,o19x5030,o19x5051,o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0177 : Tree := (.leaf
    [o19x4989,o19x3765,o19x5051,o19x4141,o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0178 : Tree := (.leaf [o19x3765,o19x5054,o19x5030,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0179 : Tree := (.split [o19x4675, o19x3434,
   o19x3819, o19x3537, o19x3937, o19x4149, o19x3971, o19x5048, o19x4905] q19x6f4Part0175
    q19x6f4Part0176 q19x6f4Part0177 q19x6f4Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0180 : Tree := (.leaf [o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0181 : Tree := (.leaf [o19x3605,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0182 : Tree := (.leaf [o19x4675,o19x4160,o19x3765])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0183 : Tree := (.leaf [o19x3605,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0184 : Tree := (.split [o19x4989, o19x4702, o19x3537,
    o19x4149, o19x4823, o19x5054, o19x3511, o19x4175,
   o19x5030, o19x5048, o19x4940] q19x6f4Part0180 q19x6f4Part0181 q19x6f4Part0182
    q19x6f4Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0185 : Tree := (.leaf [o19x3543, o19x4893])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0186 : Tree := (.leaf [o19x5048,o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0187 : Tree := (.leaf [o19x5068,o19x4893])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0188 : Tree := (.leaf [o19x5048])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0189 : Tree := (.split [o19x4675, o19x3434, o19x3819,
    o19x4989, o19x3765, o19x3971, o19x5054, o19x4162,
   o19x5030, o19x4141] q19x6f4Part0185 q19x6f4Part0186 q19x6f4Part0187 q19x6f4Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0190 : Tree := (.leaf [o19x4675, o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0191 : Tree := (.leaf [o19x3605,o19x4849,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0192 : Tree := (.leaf [o19x4675,o19x3971,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0193 : Tree := (.leaf [o19x4170,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0194 : Tree := (.split [o19x4989, o19x4160, o19x3765,
    o19x4885, o19x5054, o19x4175, o19x4162, o19x5030,
   o19x5069, o19x5048, o19x5067, o19x4940] q19x6f4Part0190 q19x6f4Part0191 q19x6f4Part0192
    q19x6f4Part0193)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0195 : Tree := (.split [o19x4714, o19x4753, o19x3738,
    o19x3432, o19x3972, o19x5049, o19x3901, o19x4955,
   o19x4692, o19x5066, o19x4833, o19x3611, o19x3488, o19x3439] q19x6f4Part0179 q19x6f4Part0184
    q19x6f4Part0189 q19x6f4Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0196 : Tree := (.leaf [o19x4714,
   o19x3850, o19x3434, o19x3712])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0197 : Tree := (.leaf [o19x3712,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0198 : Tree := (.leaf [o19x3434,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0199 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0200 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0201 : Tree := (.split [o19x4714,o19x3490,o19x3901]
    q19x6f4Part0197 q19x6f4Part0198 q19x6f4Part0199 q19x6f4Part0200)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0202 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0203 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0204 : Tree := (.split [o19x4753, o19x4675, o19x4864,
    o19x4947, o19x4941, o19x5070, o19x5068, o19x3972,
   o19x5071, o19x3845, o19x3459, o19x3819, o19x4989, o19x4160, o19x4937, o19x3414, o19x3937,
   o19x3765, o19x4893, o19x5072, o19x4167, o19x4974, o19x3934, o19x3436, o19x3971, o19x5049,
   o19x4143, o19x4141, o19x3979, o19x4932, o19x4049, o19x3988, o19x3811] q19x6f4Part0196
    q19x6f4Part0201 q19x6f4Part0202 q19x6f4Part0203)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0205 : Tree := (.leaf [o19x4893, o19x4833, o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0206 : Tree := (.leaf [o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0207 : Tree := (.leaf [o19x4893,o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0208 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0209 : Tree := (.split [o19x4753, o19x4675, o19x3860,
    o19x4141, o19x5062, o19x4049] q19x6f4Part0205 q19x6f4Part0206 q19x6f4Part0207
    q19x6f4Part0208)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0210 : Tree := (.leaf [o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0211 : Tree := (.leaf [o19x4980,o19x5069,o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0212 : Tree := (.leaf [o19x4675,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0213 : Tree := (.leaf [o19x3403,o19x4980,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0214 : Tree := (.split
    [o19x4753,o19x3860,o19x5012,o19x4141,o19x5062] q19x6f4Part0210 q19x6f4Part0211
    q19x6f4Part0212 q19x6f4Part0213)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0215 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0216 : Tree := (.leaf [o19x4753, o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0217 : Tree := (.leaf [o19x5015])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0218 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0219 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0220 : Tree := (.split [o19x3403, o19x5038, o19x3869,
    o19x4980, o19x3860, o19x4143, o19x4141, o19x5074] q19x6f4Part0216 q19x6f4Part0217
    q19x6f4Part0218 q19x6f4Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0221 : Tree := (.split [o19x4714, o19x4941, o19x3432,
    o19x5070, o19x3972, o19x3845, o19x3819, o19x5011,
   o19x4989, o19x5034, o19x3765, o19x4885, o19x5054, o19x4170, o19x5049, o19x4175, o19x5030,
   o19x5048] q19x6f4Part0209 q19x6f4Part0214 q19x6f4Part0215 q19x6f4Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0222 : Tree := (.split [o19x3751, o19x4764, o19x4973,
    o19x4696, o19x3544, o19x5033, o19x4965, o19x3932,
   o19x4919, o19x4981, o19x3984, o19x4016, o19x4699, o19x4963, o19x4154, o19x3968, o19x5047,
   o19x4894, o19x4076, o19x4155, o19x4895, o19x4750, o19x5065, o19x4055, o19x4139, o19x3837,
   o19x3899, o19x4845, o19x5050, o19x5053, o19x3930, o19x3398, o19x4148] q19x6f4Part0174
    q19x6f4Part0195 q19x6f4Part0204 q19x6f4Part0221)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0223 : Tree := (.leaf [o19x4687,
   o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0224 : Tree := (.leaf [o19x4687])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0225 : Tree := (.leaf [o19x4692,o19x3439])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0226 : Tree := (.leaf [o19x3402,o19x5047,o19x4885])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0227 : Tree := (.split [o19x4702, o19x3537, o19x3968,
    o19x4149,
   o19x4823, o19x4139, o19x3852, o19x4971, o19x5050, o19x5053, o19x4148] q19x6f4Part0223
    q19x6f4Part0224 q19x6f4Part0225 q19x6f4Part0226)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0228 : Tree := (.leaf [o19x4120, o19x4971, o19x5053,
    o19x3729, o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0229 : Tree := (.leaf [o19x4120,o19x4978,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0230 : Tree := (.leaf [o19x4885,o19x4999,o19x5053,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0231 : Tree := (.leaf
    [o19x4885,o19x4999,o19x3729,o19x5073,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0232 : Tree := (.split [o19x3402, o19x4814, o19x4980,
    o19x4702, o19x4991, o19x4823, o19x4139, o19x4153,
   o19x4996] q19x6f4Part0228 q19x6f4Part0229 q19x6f4Part0230 q19x6f4Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0233 : Tree := (.leaf [o19x4692, o19x4940, o19x3439])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0234 : Tree := (.leaf [o19x3402,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0235 : Tree := (.leaf [o19x5074,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0236 : Tree := (.leaf [o19x3402,o19x4996,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0237 : Tree := (.split [o19x3968, o19x5047, o19x3765,
    o19x4885, o19x4139, o19x5069, o19x3852, o19x5050,
   o19x5053, o19x5067, o19x5080, o19x4148] q19x6f4Part0233 q19x6f4Part0234 q19x6f4Part0235
    q19x6f4Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0238 : Tree := (.leaf [o19x4139, o19x5069])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0239 : Tree := (.leaf [o19x4866,o19x3521])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0240 : Tree := (.leaf [o19x4139])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0241 : Tree := (.leaf [o19x3761,o19x3521])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0242 : Tree := (.split [o19x3402, o19x4814, o19x4980,
    o19x3968, o19x4885, o19x4999, o19x4996, o19x5053,
   o19x5073, o19x5080] q19x6f4Part0238 q19x6f4Part0239 q19x6f4Part0240 q19x6f4Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0243 : Tree := (.split [o19x3751,
   o19x3658, o19x4696, o19x4864, o19x4981, o19x3626, o19x4737, o19x3605, o19x5079, o19x3925,
   o19x4849, o19x4739, o19x5062, o19x4918] q19x6f4Part0227 q19x6f4Part0232 q19x6f4Part0237
    q19x6f4Part0242)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0244 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0245 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0246 : Tree := (.leaf [o19x4885,o19x4999])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0247 : Tree := (.leaf [o19x4885,o19x4999])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0248 : Tree := (.split [o19x5081, o19x4702, o19x4977,
    o19x5062, o19x4978] q19x6f4Part0244 q19x6f4Part0245 q19x6f4Part0246 q19x6f4Part0247)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0249 : Tree := (.leaf [o19x4736,o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0251 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0252 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0253 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0254 : Tree := (.split
    [o19x5081,o19x5082,o19x4885,o19x4999,o19x5062] q19x6f4Part0250 q19x6f4Part0251
    q19x6f4Part0252 q19x6f4Part0253)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0255 : Tree := (.leaf
    [o19x3681,o19x4885,o19x5029,o19x4999,o19x4977])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0256 : Tree := (.split [o19x3751, o19x3658, o19x3402,
    o19x4864, o19x4814, o19x4980, o19x4866, o19x4981,
   o19x3919, o19x5026, o19x3804, o19x3521, o19x4991, o19x3626, o19x4737, o19x3605, o19x4986,
   o19x4849, o19x4996, o19x5073] q19x6f4Part0248 q19x6f4Part0249 q19x6f4Part0254
    q19x6f4Part0255)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0257 : Tree := (.leaf [o19x3819,
   o19x5069, o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0258 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0259 : Tree := (.leaf [o19x5015,o19x3819,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0260 : Tree := (.leaf [o19x3402,o19x4170])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0261 : Tree := (.split [o19x3658, o19x5070, o19x4016,
    o19x5049, o19x5073] q19x6f4Part0257 q19x6f4Part0258 q19x6f4Part0259 q19x6f4Part0260)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0262 : Tree := (.leaf [o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0263 : Tree := (.leaf [o19x3521,o19x3626,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0264 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0265 : Tree := (.leaf [o19x3521,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0266 : Tree := (.split
    [o19x3658,o19x3402,o19x5070,o19x5028,o19x5049,o19x5073] q19x6f4Part0262 q19x6f4Part0263
    q19x6f4Part0264 q19x6f4Part0265)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0267 : Tree := (.leaf [o19x3403])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0268 : Tree := (.leaf [o19x3658,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0269 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0270 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0271 : Tree := (.split
    [o19x5015,o19x3869,o19x5070,o19x3819,o19x4170,o19x5022,o19x5073] q19x6f4Part0267
    q19x6f4Part0268 q19x6f4Part0269 q19x6f4Part0270)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0272 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0273 : Tree := (.split [o19x3751, o19x3826, o19x4864,
    o19x5081, o19x4980, o19x3860, o19x4981, o19x4154,
   o19x3968, o19x3765, o19x4885, o19x3805, o19x4139, o19x5050, o19x5074, o19x5062, o19x5053,
   o19x4148] q19x6f4Part0261 q19x6f4Part0266 q19x6f4Part0271 q19x6f4Part0272)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0274 : Tree := (.leaf [o19x4814, o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0275 : Tree := (.leaf [o19x4814,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0276 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0277 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0278 : Tree := (.split [o19x3751,
   o19x5026, o19x4918] q19x6f4Part0274 q19x6f4Part0275 q19x6f4Part0276 q19x6f4Part0277)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0279 : Tree := (.leaf [o19x3751,o19x4814,o19x5025,o19x4977])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0280 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0281 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0282 : Tree := (.split [o19x3658, o19x3402, o19x3826,
    o19x3857, o19x3432, o19x5081, o19x4965, o19x4980,
   o19x3761, o19x3860, o19x4180, o19x4981, o19x3919, o19x4861, o19x3968, o19x5047, o19x3521,
   o19x4991, o19x4885, o19x5028, o19x5003, o19x4986, o19x5029, o19x4999, o19x4988, o19x3903,
   o19x5039, o19x4922, o19x5062, o19x3936, o19x4996, o19x4850, o19x5073] q19x6f4Part0278
    q19x6f4Part0279 q19x6f4Part0280 q19x6f4Part0281)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0283 : Tree := (.split [o19x4714, o19x3441, o19x4964,
    o19x3738, o19x5033, o19x3916, o19x3972, o19x5075,
   o19x3932, o19x3459, o19x5011, o19x4989, o19x4160, o19x4172, o19x5012, o19x4759, o19x3435,
   o19x5054, o19x4175, o19x4748, o19x5030, o19x5055, o19x5076, o19x4176, o19x4068, o19x3745,
   o19x4094, o19x4712, o19x5037, o19x3428, o19x5077, o19x5048, o19x5078] q19x6f4Part0243
    q19x6f4Part0256 q19x6f4Part0273 q19x6f4Part0282)
/-- Generated certificate helper. -/
noncomputable def q19x6f4Part0284 : Tree := (.split [] q19x6f4Part0080 q19x6f4Part0161
    q19x6f4Part0222 q19x6f4Part0283)

/-- Generated certificate tree. -/
noncomputable def q19x6f4 : Tree := q19x6f4Part0284
theorem okq19x6f4 : (covered 19 dirs19 (3, 0, 1) (0, 0, 1) (1, 1, 0) q19x6f4 |||
  (sunMask% [
      "1200000000400az32/1z1046/1z143/2cz30/200008z154/80000000cz662/2z104/140000004z",
      "234/50800000084z72/20044088800001z18/1z132/11101z20/2000000090000000008z67/200",
      "001104400000000022z20/1z11/40118z10/8z31/1000200400088z177/1004008z20/4z41/208",
      "82z21/12802200050004000000004z409/a000418z20/8z291/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
