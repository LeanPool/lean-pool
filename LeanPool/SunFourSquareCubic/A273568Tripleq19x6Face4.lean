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
noncomputable def q19x6f4_part_0000 : Tree := (.leaf [o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0001 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0002 : Tree := (.leaf [o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0003 : Tree := (.leaf [o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0004 : Tree := (.split [o19x3432, o19x4719, o19x4717,
    o19x3555,
    o19x4688, o19x3970] q19x6f4_part_0000 q19x6f4_part_0001 q19x6f4_part_0002 q19x6f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0005 : Tree := (.leaf [o19x3432,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0006 : Tree := (.leaf [o19x5041,o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0007 : Tree := (.leaf [o19x3432,o19x5041,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0008 : Tree := (.leaf [o19x3432,o19x5041])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0009 : Tree := (.split
    [o19x4719,o19x4717,o19x4108,o19x3555,o19x4688] q19x6f4_part_0005 q19x6f4_part_0006
    q19x6f4_part_0007 q19x6f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0010 : Tree := (.leaf [o19x4754,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0011 : Tree := (.leaf [o19x5041,o19x3955,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0012 : Tree := (.leaf [o19x4754,o19x4919,o19x5041,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0013 : Tree := (.leaf [o19x4919,o19x5041,o19x3955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0014 : Tree := (.split
    [o19x3432,o19x3543,o19x4717,o19x3972,o19x3970] q19x6f4_part_0010 q19x6f4_part_0011
    q19x6f4_part_0012 q19x6f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0015 : Tree := (.leaf [o19x4688,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0016 : Tree := (.leaf [o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0017 : Tree := (.leaf [o19x4919,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0018 : Tree := (.leaf [o19x4919,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0019 : Tree := (.split
    [o19x3432,o19x4719,o19x4717,o19x3555,o19x5041,o19x3955] q19x6f4_part_0015 q19x6f4_part_0016
    q19x6f4_part_0017 q19x6f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0020 : Tree := (.split [o19x4714, o19x3401, o19x4716,
    o19x3364, o19x4697,
    o19x3402, o19x4676, o19x3368, o19x3964, o19x4966, o19x4677, o19x3434, o19x3409, o19x3459,
    o19x4701, o19x3518, o19x4703, o19x3474, o19x3706, o19x4679, o19x4893, o19x4705, o19x3423,
    o19x4687, o19x4711, o19x3927, o19x4695] q19x6f4_part_0004 q19x6f4_part_0009 q19x6f4_part_0014
    q19x6f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0021 : Tree := (.leaf [o19x3434, o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0022 : Tree := (.leaf [o19x4738,o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0023 : Tree := (.leaf [o19x3434,o19x3518,o19x4688,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0024 : Tree := (.leaf [o19x4738,o19x5042])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0025 : Tree := (.split [o19x4714, o19x4697, o19x3453,
    o19x3706, o19x4679,
   o19x3384, o19x3423, o19x4760, o19x3558, o19x3927] q19x6f4_part_0021 q19x6f4_part_0022
    q19x6f4_part_0023 q19x6f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0026 : Tree := (.leaf
    [o19x4736,o19x4764,o19x4738,o19x3453,o19x4756,o19x3605])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0027 : Tree := (.leaf [o19x3518, o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0028 : Tree := (.leaf [o19x4095,o19x3558])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0029 : Tree := (.leaf [o19x4144,o19x4919,o19x3518])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0030 : Tree := (.leaf [o19x4144,o19x4095,o19x4919])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0031 : Tree := (.split [o19x4714, o19x4753, o19x3432,
    o19x3434, o19x3706, o19x4679, o19x3423, o19x4923,
   o19x5042, o19x3927] q19x6f4_part_0027 q19x6f4_part_0028 q19x6f4_part_0029 q19x6f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0032 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0033 : Tree := (.leaf [o19x4756])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0034 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0035 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0036 : Tree := (.split
    [o19x4714,o19x4736,o19x3453,o19x3605,o19x3927] q19x6f4_part_0032 q19x6f4_part_0033
    q19x6f4_part_0034 q19x6f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0037 : Tree := (.split [o19x3401, o19x3568, o19x4716,
    o19x3364, o19x3402, o19x4675, o19x3366, o19x4719,
   o19x4698, o19x4717, o19x3368, o19x3409, o19x4772, o19x4678, o19x3984, o19x4761, o19x4763,
   o19x4701, o19x4108, o19x3555, o19x4703, o19x3474, o19x3514, o19x4759, o19x3435, o19x3375,
   o19x4816, o19x5041, o19x4705, o19x3477, o19x4707, o19x3444, o19x4139, o19x4687, o19x4725,
   o19x4689, o19x3727, o19x4695] q19x6f4_part_0025 q19x6f4_part_0026 q19x6f4_part_0031
    q19x6f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0038 : Tree := (.leaf [o19x4716, o19x3402,
   o19x4754, o19x5046])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0039 : Tree := (.leaf [o19x3402,o19x4717,o19x4966])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0040 : Tree := (.leaf [o19x4754,o19x3976])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0041 : Tree := (.leaf [o19x4717])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0042 : Tree := (.split [o19x3364, o19x3543, o19x4677,
    o19x3819, o19x5041, o19x4687] q19x6f4_part_0038 q19x6f4_part_0039 q19x6f4_part_0040
    q19x6f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0043 : Tree := (.leaf [o19x3402, o19x4677, o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0044 : Tree := (.leaf [o19x3402,o19x3393])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0045 : Tree := (.leaf [o19x3543,o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0046 : Tree := (.leaf [o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0047 : Tree := (.split [o19x4716, o19x3364, o19x4144,
    o19x4717, o19x4966, o19x4679, o19x5041, o19x4687] q19x6f4_part_0043 q19x6f4_part_0044
    q19x6f4_part_0045 q19x6f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0048 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0049 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0050 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0051 : Tree := (.leaf [o19x4754])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0052 : Tree := (.split
    [o19x3543,o19x3976,o19x3878,o19x3819,o19x5047,o19x4679,o19x4048] q19x6f4_part_0048
    q19x6f4_part_0049 q19x6f4_part_0050 q19x6f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0053 : Tree := (.leaf [o19x3364, o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0054 : Tree := (.leaf [o19x3751,o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0055 : Tree := (.leaf [o19x3751,o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0056 : Tree := (.leaf [o19x3751,o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0057 : Tree := (.split [o19x4716, o19x4144, o19x4717,
    o19x3819, o19x4759, o19x5047, o19x5041, o19x4687] q19x6f4_part_0053 q19x6f4_part_0054
    q19x6f4_part_0055 q19x6f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0058 : Tree := (.split [o19x4714, o19x3401, o19x4753,
    o19x4697, o19x4675, o19x3432, o19x3972, o19x3434,
   o19x4919, o19x4763, o19x3518, o19x3968, o19x3706, o19x4816, o19x4893, o19x4139, o19x3971,
   o19x3712, o19x4775, o19x4722, o19x5043, o19x3423, o19x3673, o19x5044, o19x4922, o19x4923,
   o19x4826, o19x4711, o19x4907, o19x4902, o19x5042, o19x3970, o19x3927, o19x5045] q19x6f4_part_0042
    q19x6f4_part_0047 q19x6f4_part_0052 q19x6f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0059 : Tree := (.leaf [o19x3402,
   o19x4108, o19x3518, o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0060 : Tree := (.leaf [o19x3751,o19x3402,o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0061 : Tree := (.leaf [o19x3751,o19x4679,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0062 : Tree := (.leaf [o19x3751,o19x5049,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0063 : Tree := (.split [o19x3401, o19x3364, o19x4697,
    o19x3434,
   o19x3968, o19x3706, o19x4816, o19x4893, o19x3673, o19x4826, o19x3590] q19x6f4_part_0059
    q19x6f4_part_0060 q19x6f4_part_0061 q19x6f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0064 : Tree := (.leaf [o19x4736, o19x3605])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0065 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0066 : Tree := (.leaf [o19x5050])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0067 : Tree := (.leaf [o19x3605,o19x5050])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0068 : Tree := (.split [o19x3751, o19x3401, o19x3364,
    o19x3603, o19x4991, o19x4816, o19x4893, o19x5049] q19x6f4_part_0064 q19x6f4_part_0065
    q19x6f4_part_0066 q19x6f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0069 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0070 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0071 : Tree := (.leaf [o19x3401,o19x3819,o19x4955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0072 : Tree := (.leaf [o19x3401,o19x4955])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0073 : Tree := (.split [o19x3751, o19x3364, o19x3932,
    o19x3434, o19x4816, o19x5049, o19x5051, o19x5052,
   o19x4940, o19x4148] q19x6f4_part_0069 q19x6f4_part_0070 q19x6f4_part_0071 q19x6f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0074 : Tree := (.leaf [o19x3401,
   o19x3364, o19x4816, o19x5051, o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0075 : Tree := (.leaf
    [o19x3603,o19x4991,o19x4816,o19x5054,o19x3605,o19x4175,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0076 : Tree := (.leaf
    [o19x3364,o19x4816,o19x5054,o19x5030,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0077 : Tree := (.leaf
    [o19x5011,o19x4989,o19x5054,o19x3605,o19x4175,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0078 : Tree := (.split [o19x3751, o19x3932, o19x3435,
    o19x5049, o19x5050, o19x5053, o19x4148] q19x6f4_part_0074 q19x6f4_part_0075 q19x6f4_part_0076
    q19x6f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0079 : Tree := (.split [o19x4714, o19x4716, o19x4753,
    o19x3432, o19x5033, o19x4144, o19x4717, o19x3972,
   o19x4095, o19x4966, o19x4919, o19x3409, o19x4763, o19x3633, o19x4759, o19x3937, o19x4149,
   o19x5041, o19x4139, o19x4748, o19x4687, o19x4923, o19x4907, o19x5042, o19x3927, o19x5048,
   o19x4147, o19x3728, o19x3855, o19x5045] q19x6f4_part_0063 q19x6f4_part_0068 q19x6f4_part_0073
    q19x6f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0080 : Tree := (.split [o19x3441, o19x4964, o19x4696,
    o19x3365, o19x4915, o19x4777, o19x4822,
    o19x4699, o19x3370, o19x4702, o19x3490, o19x3537, o19x3414, o19x3416, o19x3465, o19x4823,
    o19x3417, o19x4681, o19x3379, o19x4129, o19x4130, o19x4684, o19x3464, o19x4710, o19x4912,
    o19x5040, o19x4712, o19x5037, o19x4692, o19x4824, o19x4833, o19x3611, o19x3930, o19x4039,
    o19x3439, o19x4918, o19x4729] q19x6f4_part_0020 q19x6f4_part_0037 q19x6f4_part_0058
    q19x6f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0081 : Tree := (.leaf [o19x3401, o19x3441, o19x3364,
   o19x4698, o19x3664, o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0082 : Tree := (.leaf [o19x3364, o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0083 : Tree := (.leaf [o19x4814,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0084 : Tree := (.leaf [o19x3364,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0085 : Tree := (.leaf [o19x4814,o19x4810,o19x4136,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0086 : Tree := (.split [o19x3751, o19x3624, o19x4698,
    o19x4787, o19x3519, o19x3740, o19x4681, o19x3385,
   o19x4863, o19x4039] q19x6f4_part_0082 q19x6f4_part_0083 q19x6f4_part_0084 q19x6f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0087 : Tree := (.leaf [o19x3664])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0088 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0089 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0090 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0091 : Tree := (.split
    [o19x3751,o19x3401,o19x4698,o19x3740,o19x4863] q19x6f4_part_0087 q19x6f4_part_0088
    q19x6f4_part_0089 q19x6f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0092 : Tree := (.leaf [o19x4915, o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0093 : Tree := (.leaf [o19x4810,o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0094 : Tree := (.leaf [o19x4915,o19x3916,o19x4730])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0095 : Tree := (.leaf [o19x3916,o19x4730,o19x4810])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0096 : Tree := (.split [o19x3751, o19x3658, o19x4864,
    o19x4814, o19x4787, o19x3519, o19x3740, o19x3417,
   o19x4136, o19x4863] q19x6f4_part_0092 q19x6f4_part_0093 q19x6f4_part_0094 q19x6f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0097 : Tree := (.split [o19x4736, o19x3568, o19x4738,
    o19x4716, o19x3402, o19x4675,
   o19x3366, o19x4719, o19x4717, o19x3368, o19x3686, o19x3453, o19x3409, o19x4678, o19x3984,
   o19x4699, o19x4757, o19x4786, o19x4758, o19x4703, o19x3474, o19x3415, o19x4759, o19x4825,
   o19x3465, o19x4743, o19x4120, o19x3985, o19x4045, o19x3477, o19x3379, o19x4684, o19x3384,
   o19x4689, o19x4745, o19x4848, o19x5048, o19x3728] q19x6f4_part_0081 q19x6f4_part_0086
    q19x6f4_part_0091 q19x6f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0098 : Tree := (.leaf [o19x4045,
   o19x4681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0099 : Tree := (.leaf [o19x4864,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0100 : Tree := (.leaf [o19x4864,o19x4045])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0101 : Tree := (.leaf [o19x4864,o19x4045,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0102 : Tree := (.split [o19x3366, o19x3409, o19x4757,
    o19x4786, o19x3535] q19x6f4_part_0098 q19x6f4_part_0099 q19x6f4_part_0100 q19x6f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0103 : Tree := (.leaf [o19x4757])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0104 : Tree := (.leaf [o19x4732])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0105 : Tree := (.leaf [o19x4757])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0106 : Tree := (.leaf [o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0107 : Tree := (.split
    [o19x4864,o19x3366,o19x3409,o19x4786,o19x4865,o19x3535] q19x6f4_part_0103 q19x6f4_part_0104
    q19x6f4_part_0105 q19x6f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0108 : Tree := (.leaf [o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0109 : Tree := (.leaf [o19x4865,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0110 : Tree := (.leaf [o19x3916,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0111 : Tree := (.leaf [o19x3916,o19x4136])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0112 : Tree := (.split
    [o19x4864,o19x3366,o19x3409,o19x4786,o19x4045,o19x5058] q19x6f4_part_0108 q19x6f4_part_0109
    q19x6f4_part_0110 q19x6f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0113 : Tree := (.leaf [o19x4045,o19x5058,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0114 : Tree := (.leaf [o19x3681,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0115 : Tree := (.leaf [o19x3916,o19x4045,o19x5058])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0116 : Tree := (.leaf [o19x3681,o19x3916,o19x4045,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0117 : Tree := (.split
    [o19x3792,o19x4866,o19x4981,o19x3409,o19x4865] q19x6f4_part_0113 q19x6f4_part_0114
    q19x6f4_part_0115 q19x6f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0118 : Tree := (.split [o19x3751, o19x4736, o19x3568,
    o19x4738, o19x4675, o19x3624, o19x3468, o19x3915,
   o19x3451, o19x4814, o19x4717, o19x4965, o19x4678, o19x4751, o19x4810, o19x4703, o19x3474,
   o19x4825, o19x4787, o19x3519, o19x3985, o19x3521, o19x3579, o19x3740, o19x3384, o19x4863,
   o19x3728] q19x6f4_part_0102 q19x6f4_part_0107 q19x6f4_part_0112 q19x6f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0119 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0120 : Tree := (.leaf [o19x3401,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0121 : Tree := (.leaf [o19x4175,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0122 : Tree := (.leaf [o19x4175])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0123 : Tree := (.split [o19x4714, o19x4736, o19x4738,
    o19x4777,
   o19x3937, o19x4120, o19x3521, o19x5062] q19x6f4_part_0119 q19x6f4_part_0120 q19x6f4_part_0121
    q19x6f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0124 : Tree := (.leaf [o19x4714, o19x4675, o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0125 : Tree := (.leaf [o19x4675,o19x4757,o19x4810,o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0126 : Tree := (.leaf [o19x4714,o19x5030,o19x5062])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0127 : Tree := (.leaf [o19x4714,o19x3519,o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0128 : Tree := (.split [o19x4736, o19x4738, o19x3624,
    o19x4814, o19x4989, o19x4787, o19x4120, o19x3521,
   o19x3740, o19x4983, o19x4978] q19x6f4_part_0124 q19x6f4_part_0125 q19x6f4_part_0126
    q19x6f4_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0129 : Tree := (.leaf [o19x4777,
   o19x3937, o19x4120, o19x4692, o19x5053, o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0130 : Tree := (.leaf
    [o19x4736,o19x4738,o19x4120,o19x3729,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0131 : Tree := (.leaf
    [o19x4154,o19x3968,o19x4692,o19x5053,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0132 : Tree := (.leaf
    [o19x4738,o19x4120,o19x3852,o19x5053,o19x4148])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0133 : Tree := (.split [o19x4714, o19x5033, o19x4699,
    o19x5054, o19x4175, o19x5030, o19x5062] q19x6f4_part_0129 q19x6f4_part_0130 q19x6f4_part_0131
    q19x6f4_part_0132)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0134 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0135 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0136 : Tree := (.leaf [o19x4736,o19x3925])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0137 : Tree := (.leaf [o19x4736,o19x4980,o19x3925])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0138 : Tree := (.split [o19x4714, o19x4738, o19x5033,
    o19x4814, o19x4120, o19x5030, o19x3852, o19x5062,
   o19x3729, o19x5063] q19x6f4_part_0134 q19x6f4_part_0135 q19x6f4_part_0136 q19x6f4_part_0137)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0139 : Tree := (.split [o19x3751, o19x3568, o19x3658,
    o19x4864, o19x4915, o19x3915, o19x4717, o19x3916,
   o19x4730, o19x3932, o19x4981, o19x3409, o19x3984, o19x4822, o19x3465, o19x4045, o19x4991,
   o19x4823, o19x3417, o19x4136, o19x4077, o19x4139, o19x5059, o19x4863, o19x5060, o19x5061,
   o19x4687, o19x5048, o19x3728, o19x3398] q19x6f4_part_0123 q19x6f4_part_0128 q19x6f4_part_0133
    q19x6f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0140 : Tree := (.leaf [o19x4675, o19x4789])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0141 : Tree := (.leaf [o19x4675,o19x3451,o19x4980])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0142 : Tree := (.leaf [o19x5030])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0143 : Tree := (.leaf [o19x4980,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0144 : Tree := (.split [o19x3568, o19x4738, o19x3915,
    o19x4730, o19x3409, o19x3519, o19x4045, o19x3728] q19x6f4_part_0140 q19x6f4_part_0141
    q19x6f4_part_0142 q19x6f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0145 : Tree := (.leaf [o19x4675, o19x3915,
   o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0146 : Tree := (.leaf [o19x3568,o19x3681,o19x4675,o19x3851])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0147 : Tree := (.leaf [o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0148 : Tree := (.leaf [o19x3681,o19x4982])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0149 : Tree := (.split [o19x4738, o19x3451, o19x4980,
    o19x4866, o19x4045, o19x3728] q19x6f4_part_0145 q19x6f4_part_0146 q19x6f4_part_0147
    q19x6f4_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0150 : Tree := (.leaf [o19x4714, o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0151 : Tree := (.leaf [o19x4738,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0152 : Tree := (.leaf [o19x4714,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0153 : Tree := (.leaf [o19x4714,o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0154 : Tree := (.split [o19x3568, o19x4980, o19x4730,
    o19x3409, o19x3984, o19x4160, o19x4045, o19x3728] q19x6f4_part_0150 q19x6f4_part_0151
    q19x6f4_part_0152 q19x6f4_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0155 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0156 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0157 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0158 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0159 : Tree := (.split
    [o19x4982,o19x4870,o19x4980,o19x4866,o19x4160,o19x3519,o19x4995] q19x6f4_part_0155
    q19x6f4_part_0156 q19x6f4_part_0157 q19x6f4_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0160 : Tree := (.split [o19x3751, o19x4736, o19x3658,
    o19x3402, o19x3624, o19x3792, o19x4814, o19x3916,
   o19x4981, o19x4989, o19x4810, o19x3465, o19x4787, o19x4120, o19x3521, o19x3579, o19x3740,
   o19x3417, o19x4136, o19x4077, o19x3655, o19x3934, o19x4865, o19x4863, o19x5061, o19x4858,
   o19x4977, o19x4075, o19x3592, o19x3936, o19x5048, o19x4996, o19x4978, o19x5064] q19x6f4_part_0144
    q19x6f4_part_0149 q19x6f4_part_0154 q19x6f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0161 : Tree := (.split [o19x4764, o19x4973, o19x3738,
    o19x4718, o19x4095, o19x3603, o19x4763, o19x4815,
   o19x5026, o19x4702, o19x3537, o19x4861, o19x3633, o19x3435, o19x4727, o19x4149, o19x4076,
   o19x3523, o19x4092, o19x4079, o19x4055, o19x3626, o19x4737, o19x3605, o19x3597, o19x4849,
   o19x3901, o19x3387, o19x5055, o19x4760, o19x3558, o19x4725, o19x4923, o19x5056, o19x4931,
   o19x3727, o19x5057] q19x6f4_part_0097 q19x6f4_part_0118 q19x6f4_part_0139 q19x6f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0162 : Tree := (.leaf [o19x3401, o19x4679])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0163 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0164 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0165 : Tree := (.leaf [o19x3765,o19x5059])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0166 : Tree := (.leaf [o19x3765,o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0167 : Tree := (.split
    [o19x3845,o19x3537,o19x3712,o19x5049,o19x3673] q19x6f4_part_0163 q19x6f4_part_0164
    q19x6f4_part_0165 q19x6f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0168 : Tree := (.leaf
    [o19x4754,o19x3765,o19x5059,o19x3712,o19x5049,o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0169 : Tree := (.leaf [o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0171 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0172 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0173 : Tree := (.split
    [o19x3845,o19x3879,o19x3765,o19x5049,o19x3988] q19x6f4_part_0169 q19x6f4_part_0170
    q19x6f4_part_0171 q19x6f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0174 : Tree := (.split [o19x4714,
   o19x4753, o19x4675, o19x3432, o19x3543, o19x3972, o19x3434, o19x3819, o19x4937, o19x3490,
   o19x3937, o19x4893, o19x4917, o19x3971, o19x4141, o19x3979, o19x4692, o19x4833, o19x3611]
    q19x6f4_part_0162 q19x6f4_part_0167 q19x6f4_part_0168 q19x6f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0175 : Tree := (.leaf [o19x4816,
   o19x3673, o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0176 : Tree := (.leaf
    [o19x4816,o19x5054,o19x3511,o19x5030,o19x5051,o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0177 : Tree := (.leaf
    [o19x4989,o19x3765,o19x5051,o19x4141,o19x5052])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0178 : Tree := (.leaf [o19x3765,o19x5054,o19x5030,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0179 : Tree := (.split [o19x4675, o19x3434,
   o19x3819, o19x3537, o19x3937, o19x4149, o19x3971, o19x5048, o19x4905] q19x6f4_part_0175
    q19x6f4_part_0176 q19x6f4_part_0177 q19x6f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0180 : Tree := (.leaf [o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0181 : Tree := (.leaf [o19x3605,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0182 : Tree := (.leaf [o19x4675,o19x4160,o19x3765])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0183 : Tree := (.leaf [o19x3605,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0184 : Tree := (.split [o19x4989, o19x4702, o19x3537,
    o19x4149, o19x4823, o19x5054, o19x3511, o19x4175,
   o19x5030, o19x5048, o19x4940] q19x6f4_part_0180 q19x6f4_part_0181 q19x6f4_part_0182
    q19x6f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0185 : Tree := (.leaf [o19x3543, o19x4893])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0186 : Tree := (.leaf [o19x5048,o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0187 : Tree := (.leaf [o19x5068,o19x4893])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0188 : Tree := (.leaf [o19x5048])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0189 : Tree := (.split [o19x4675, o19x3434, o19x3819,
    o19x4989, o19x3765, o19x3971, o19x5054, o19x4162,
   o19x5030, o19x4141] q19x6f4_part_0185 q19x6f4_part_0186 q19x6f4_part_0187 q19x6f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0190 : Tree := (.leaf [o19x4675, o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0191 : Tree := (.leaf [o19x3605,o19x4849,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0192 : Tree := (.leaf [o19x4675,o19x3971,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0193 : Tree := (.leaf [o19x4170,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0194 : Tree := (.split [o19x4989, o19x4160, o19x3765,
    o19x4885, o19x5054, o19x4175, o19x4162, o19x5030,
   o19x5069, o19x5048, o19x5067, o19x4940] q19x6f4_part_0190 q19x6f4_part_0191 q19x6f4_part_0192
    q19x6f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0195 : Tree := (.split [o19x4714, o19x4753, o19x3738,
    o19x3432, o19x3972, o19x5049, o19x3901, o19x4955,
   o19x4692, o19x5066, o19x4833, o19x3611, o19x3488, o19x3439] q19x6f4_part_0179 q19x6f4_part_0184
    q19x6f4_part_0189 q19x6f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0196 : Tree := (.leaf [o19x4714,
   o19x3850, o19x3434, o19x3712])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0197 : Tree := (.leaf [o19x3712,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0198 : Tree := (.leaf [o19x3434,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0199 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0200 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0201 : Tree := (.split [o19x4714,o19x3490,o19x3901]
    q19x6f4_part_0197 q19x6f4_part_0198 q19x6f4_part_0199 q19x6f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0202 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0203 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0204 : Tree := (.split [o19x4753, o19x4675, o19x4864,
    o19x4947, o19x4941, o19x5070, o19x5068, o19x3972,
   o19x5071, o19x3845, o19x3459, o19x3819, o19x4989, o19x4160, o19x4937, o19x3414, o19x3937,
   o19x3765, o19x4893, o19x5072, o19x4167, o19x4974, o19x3934, o19x3436, o19x3971, o19x5049,
   o19x4143, o19x4141, o19x3979, o19x4932, o19x4049, o19x3988, o19x3811] q19x6f4_part_0196
    q19x6f4_part_0201 q19x6f4_part_0202 q19x6f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0205 : Tree := (.leaf [o19x4893, o19x4833, o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0206 : Tree := (.leaf [o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0207 : Tree := (.leaf [o19x4893,o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0208 : Tree := (.leaf [o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0209 : Tree := (.split [o19x4753, o19x4675, o19x3860,
    o19x4141, o19x5062, o19x4049] q19x6f4_part_0205 q19x6f4_part_0206 q19x6f4_part_0207
    q19x6f4_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0210 : Tree := (.leaf [o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0211 : Tree := (.leaf [o19x4980,o19x5069,o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0212 : Tree := (.leaf [o19x4675,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0213 : Tree := (.leaf [o19x3403,o19x4980,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0214 : Tree := (.split
    [o19x4753,o19x3860,o19x5012,o19x4141,o19x5062] q19x6f4_part_0210 q19x6f4_part_0211
    q19x6f4_part_0212 q19x6f4_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0215 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0216 : Tree := (.leaf [o19x4753, o19x3811])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0217 : Tree := (.leaf [o19x5015])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0218 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0219 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0220 : Tree := (.split [o19x3403, o19x5038, o19x3869,
    o19x4980, o19x3860, o19x4143, o19x4141, o19x5074] q19x6f4_part_0216 q19x6f4_part_0217
    q19x6f4_part_0218 q19x6f4_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0221 : Tree := (.split [o19x4714, o19x4941, o19x3432,
    o19x5070, o19x3972, o19x3845, o19x3819, o19x5011,
   o19x4989, o19x5034, o19x3765, o19x4885, o19x5054, o19x4170, o19x5049, o19x4175, o19x5030,
   o19x5048] q19x6f4_part_0209 q19x6f4_part_0214 q19x6f4_part_0215 q19x6f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0222 : Tree := (.split [o19x3751, o19x4764, o19x4973,
    o19x4696, o19x3544, o19x5033, o19x4965, o19x3932,
   o19x4919, o19x4981, o19x3984, o19x4016, o19x4699, o19x4963, o19x4154, o19x3968, o19x5047,
   o19x4894, o19x4076, o19x4155, o19x4895, o19x4750, o19x5065, o19x4055, o19x4139, o19x3837,
   o19x3899, o19x4845, o19x5050, o19x5053, o19x3930, o19x3398, o19x4148] q19x6f4_part_0174
    q19x6f4_part_0195 q19x6f4_part_0204 q19x6f4_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0223 : Tree := (.leaf [o19x4687,
   o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0224 : Tree := (.leaf [o19x4687])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0225 : Tree := (.leaf [o19x4692,o19x3439])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0226 : Tree := (.leaf [o19x3402,o19x5047,o19x4885])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0227 : Tree := (.split [o19x4702, o19x3537, o19x3968,
    o19x4149,
   o19x4823, o19x4139, o19x3852, o19x4971, o19x5050, o19x5053, o19x4148] q19x6f4_part_0223
    q19x6f4_part_0224 q19x6f4_part_0225 q19x6f4_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0228 : Tree := (.leaf [o19x4120, o19x4971, o19x5053,
    o19x3729, o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0229 : Tree := (.leaf [o19x4120,o19x4978,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0230 : Tree := (.leaf [o19x4885,o19x4999,o19x5053,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0231 : Tree := (.leaf
    [o19x4885,o19x4999,o19x3729,o19x5073,o19x5063])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0232 : Tree := (.split [o19x3402, o19x4814, o19x4980,
    o19x4702, o19x4991, o19x4823, o19x4139, o19x4153,
   o19x4996] q19x6f4_part_0228 q19x6f4_part_0229 q19x6f4_part_0230 q19x6f4_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0233 : Tree := (.leaf [o19x4692, o19x4940, o19x3439])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0234 : Tree := (.leaf [o19x3402,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0235 : Tree := (.leaf [o19x5074,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0236 : Tree := (.leaf [o19x3402,o19x4996,o19x5073])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0237 : Tree := (.split [o19x3968, o19x5047, o19x3765,
    o19x4885, o19x4139, o19x5069, o19x3852, o19x5050,
   o19x5053, o19x5067, o19x5080, o19x4148] q19x6f4_part_0233 q19x6f4_part_0234 q19x6f4_part_0235
    q19x6f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0238 : Tree := (.leaf [o19x4139, o19x5069])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0239 : Tree := (.leaf [o19x4866,o19x3521])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0240 : Tree := (.leaf [o19x4139])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0241 : Tree := (.leaf [o19x3761,o19x3521])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0242 : Tree := (.split [o19x3402, o19x4814, o19x4980,
    o19x3968, o19x4885, o19x4999, o19x4996, o19x5053,
   o19x5073, o19x5080] q19x6f4_part_0238 q19x6f4_part_0239 q19x6f4_part_0240 q19x6f4_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0243 : Tree := (.split [o19x3751,
   o19x3658, o19x4696, o19x4864, o19x4981, o19x3626, o19x4737, o19x3605, o19x5079, o19x3925,
   o19x4849, o19x4739, o19x5062, o19x4918] q19x6f4_part_0227 q19x6f4_part_0232 q19x6f4_part_0237
    q19x6f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0244 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0245 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0246 : Tree := (.leaf [o19x4885,o19x4999])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0247 : Tree := (.leaf [o19x4885,o19x4999])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0248 : Tree := (.split [o19x5081, o19x4702, o19x4977,
    o19x5062, o19x4978] q19x6f4_part_0244 q19x6f4_part_0245 q19x6f4_part_0246 q19x6f4_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0249 : Tree := (.leaf [o19x4736,o19x3519])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0251 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0252 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0253 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0254 : Tree := (.split
    [o19x5081,o19x5082,o19x4885,o19x4999,o19x5062] q19x6f4_part_0250 q19x6f4_part_0251
    q19x6f4_part_0252 q19x6f4_part_0253)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0255 : Tree := (.leaf
    [o19x3681,o19x4885,o19x5029,o19x4999,o19x4977])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0256 : Tree := (.split [o19x3751, o19x3658, o19x3402,
    o19x4864, o19x4814, o19x4980, o19x4866, o19x4981,
   o19x3919, o19x5026, o19x3804, o19x3521, o19x4991, o19x3626, o19x4737, o19x3605, o19x4986,
   o19x4849, o19x4996, o19x5073] q19x6f4_part_0248 q19x6f4_part_0249 q19x6f4_part_0254
    q19x6f4_part_0255)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0257 : Tree := (.leaf [o19x3819,
   o19x5069, o19x5067])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0258 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0259 : Tree := (.leaf [o19x5015,o19x3819,o19x4141])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0260 : Tree := (.leaf [o19x3402,o19x4170])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0261 : Tree := (.split [o19x3658, o19x5070, o19x4016,
    o19x5049, o19x5073] q19x6f4_part_0257 q19x6f4_part_0258 q19x6f4_part_0259 q19x6f4_part_0260)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0262 : Tree := (.leaf [o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0263 : Tree := (.leaf [o19x3521,o19x3626,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0264 : Tree := (.leaf [o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0265 : Tree := (.leaf [o19x3521,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0266 : Tree := (.split
    [o19x3658,o19x3402,o19x5070,o19x5028,o19x5049,o19x5073] q19x6f4_part_0262 q19x6f4_part_0263
    q19x6f4_part_0264 q19x6f4_part_0265)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0267 : Tree := (.leaf [o19x3403])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0268 : Tree := (.leaf [o19x3658,o19x5029])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0269 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0270 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0271 : Tree := (.split
    [o19x5015,o19x3869,o19x5070,o19x3819,o19x4170,o19x5022,o19x5073] q19x6f4_part_0267
    q19x6f4_part_0268 q19x6f4_part_0269 q19x6f4_part_0270)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0272 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0273 : Tree := (.split [o19x3751, o19x3826, o19x4864,
    o19x5081, o19x4980, o19x3860, o19x4981, o19x4154,
   o19x3968, o19x3765, o19x4885, o19x3805, o19x4139, o19x5050, o19x5074, o19x5062, o19x5053,
   o19x4148] q19x6f4_part_0261 q19x6f4_part_0266 q19x6f4_part_0271 q19x6f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0274 : Tree := (.leaf [o19x4814, o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0275 : Tree := (.leaf [o19x4814,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0276 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0277 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0278 : Tree := (.split [o19x3751,
   o19x5026, o19x4918] q19x6f4_part_0274 q19x6f4_part_0275 q19x6f4_part_0276 q19x6f4_part_0277)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0279 : Tree := (.leaf [o19x3751,o19x4814,o19x5025,o19x4977])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0280 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0281 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0282 : Tree := (.split [o19x3658, o19x3402, o19x3826,
    o19x3857, o19x3432, o19x5081, o19x4965, o19x4980,
   o19x3761, o19x3860, o19x4180, o19x4981, o19x3919, o19x4861, o19x3968, o19x5047, o19x3521,
   o19x4991, o19x4885, o19x5028, o19x5003, o19x4986, o19x5029, o19x4999, o19x4988, o19x3903,
   o19x5039, o19x4922, o19x5062, o19x3936, o19x4996, o19x4850, o19x5073] q19x6f4_part_0278
    q19x6f4_part_0279 q19x6f4_part_0280 q19x6f4_part_0281)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0283 : Tree := (.split [o19x4714, o19x3441, o19x4964,
    o19x3738, o19x5033, o19x3916, o19x3972, o19x5075,
   o19x3932, o19x3459, o19x5011, o19x4989, o19x4160, o19x4172, o19x5012, o19x4759, o19x3435,
   o19x5054, o19x4175, o19x4748, o19x5030, o19x5055, o19x5076, o19x4176, o19x4068, o19x3745,
   o19x4094, o19x4712, o19x5037, o19x3428, o19x5077, o19x5048, o19x5078] q19x6f4_part_0243
    q19x6f4_part_0256 q19x6f4_part_0273 q19x6f4_part_0282)
/-- Generated certificate helper. -/
noncomputable def q19x6f4_part_0284 : Tree := (.split [] q19x6f4_part_0080 q19x6f4_part_0161
    q19x6f4_part_0222 q19x6f4_part_0283)

/-- Generated certificate tree. -/
noncomputable def q19x6f4 : Tree := q19x6f4_part_0284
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
