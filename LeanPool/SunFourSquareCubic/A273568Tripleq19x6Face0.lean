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


/-- Subdivision tree `q19x6f0` for the tripleq19x6face0 case. -/
noncomputable def q19x6f0Part0000 : Tree := (.leaf [o19x3543, o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0002 : Tree := (.leaf [o19x3543])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0003 : Tree := (.leaf [o19x3970,o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0004 : Tree := (.split [o19x4714, o19x4715, o19x3467,
    o19x4716, o19x3432, o19x4717] q19x6f0Part0000 q19x6f0Part0001 q19x6f0Part0002
    q19x6f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0005 : Tree := (.leaf [o19x4714, o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0006 : Tree := (.leaf [o19x4720])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0007 : Tree := (.leaf [o19x4720,o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0008 : Tree := (.leaf [o19x4715,o19x4108])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0009 : Tree := (.split [o19x3467, o19x4716, o19x4718,
    o19x4719, o19x4717, o19x3453, o19x3507, o19x3460] q19x6f0Part0005 q19x6f0Part0006
    q19x6f0Part0007 q19x6f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0010 : Tree := (.leaf [o19x4714, o19x4724, o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0011 : Tree := (.leaf [o19x4714,o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0012 : Tree := (.leaf [o19x4714,o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0013 : Tree := (.leaf [o19x4714,o19x4715,o19x4717])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0014 : Tree := (.split [o19x3467, o19x4718, o19x3543,
    o19x3704, o19x3434, o19x3507, o19x4721, o19x4722,
   o19x3437, o19x4723] q19x6f0Part0010 q19x6f0Part0011 q19x6f0Part0012 q19x6f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0015 : Tree := (.leaf [o19x3432,
   o19x4108, o19x4725, o19x3970, o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0016 : Tree := (.leaf [o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0017 : Tree := (.leaf [o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0018 : Tree := (.leaf [o19x4108,o19x3465,o19x4725,o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0019 : Tree := (.split [o19x4714, o19x4715, o19x4716,
    o19x4717, o19x3453, o19x3555, o19x3558] q19x6f0Part0015 q19x6f0Part0016 q19x6f0Part0017
    q19x6f0Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0020 : Tree := (.split [o19x3401, o19x3568, o19x4696,
    o19x4697,
    o19x3402, o19x4698, o19x3409, o19x4699, o19x4700, o19x4701, o19x4702, o19x3537, o19x3518,
    o19x4703, o19x3474, o19x4704, o19x3414, o19x3416, o19x3706, o19x4705, o19x3477, o19x4706,
    o19x4707, o19x3419, o19x4708, o19x3423, o19x4709, o19x4710, o19x4711, o19x4712, o19x4713,
    o19x3486] q19x6f0Part0004 q19x6f0Part0009 q19x6f0Part0014 q19x6f0Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0021 : Tree := (.leaf [o19x4696, o19x4717, o19x4702,
    o19x4708])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0022 : Tree := (.leaf [o19x4732,o19x3497,o19x4733,o19x4734])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0023 : Tree := (.leaf [o19x4732,o19x4696,o19x3497])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0024 : Tree := (.leaf [o19x4696,o19x4717,o19x4108,o19x4702])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0025 : Tree := (.split [o19x3401,
   o19x4697, o19x4730, o19x3409, o19x3507, o19x4700, o19x3537, o19x3706, o19x4707, o19x3423,
   o19x4731] q19x6f0Part0021 q19x6f0Part0022 q19x6f0Part0023 q19x6f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0026 : Tree := (.leaf [o19x3409,
   o19x4700, o19x3706, o19x4707, o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0027 : Tree := (.leaf [o19x4736,o19x4700,o19x4737])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0028 : Tree := (.leaf [o19x4736,o19x3513,o19x4700,o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0029 : Tree := (.leaf
    [o19x4738,o19x4707,o19x3605,o19x4739,o19x4731])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0030 : Tree := (.split [o19x3401, o19x4732, o19x4735,
    o19x3497, o19x3505, o19x4733, o19x4734] q19x6f0Part0026 q19x6f0Part0027 q19x6f0Part0028
    q19x6f0Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0031 : Tree := (.leaf [o19x4696, o19x3409, o19x3517])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0032 : Tree := (.leaf [o19x3513,o19x4740,o19x4734,o19x4741])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0033 : Tree := (.leaf [o19x3513,o19x3518,o19x4742])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0034 : Tree := (.leaf [o19x3409,o19x4740,o19x4734])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0035 : Tree := (.split [o19x3401, o19x4732, o19x4730,
    o19x3507, o19x4700, o19x3497, o19x3706, o19x4733,
   o19x4707, o19x3423] q19x6f0Part0031 q19x6f0Part0032 q19x6f0Part0033 q19x6f0Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0036 : Tree := (.leaf [o19x3401, o19x4738, o19x3706,
   o19x3423, o19x3428])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0037 : Tree := (.leaf
    [o19x4738,o19x4735,o19x3605,o19x3530,o19x4748])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0038 : Tree := (.leaf
    [o19x3401,o19x4735,o19x4700,o19x3706,o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0039 : Tree := (.leaf
    [o19x4738,o19x4735,o19x3605,o19x3530,o19x4748,o19x3728])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0040 : Tree := (.split [o19x4732, o19x4717, o19x4743,
    o19x4733, o19x4707, o19x4744, o19x3525, o19x4734,
   o19x4745, o19x4746, o19x4747, o19x4731, o19x4039] q19x6f0Part0036 q19x6f0Part0037
    q19x6f0Part0038 q19x6f0Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0041 : Tree := (.split [o19x3568, o19x3467, o19x4716,
    o19x3402, o19x3468, o19x4718, o19x4719, o19x4698,
   o19x4720, o19x3451, o19x3453, o19x4726, o19x4703, o19x3474, o19x4727, o19x3457, o19x3480,
   o19x3419, o19x3460, o19x3484, o19x4728, o19x3486, o19x3488, o19x4729] q19x6f0Part0025
    q19x6f0Part0030 q19x6f0Part0035 q19x6f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0042 : Tree := (.leaf [o19x3402, o19x4699, o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0043 : Tree := (.leaf [o19x3568,o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0045 : Tree := (.leaf [o19x3402,o19x4699,o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0046 : Tree := (.split [o19x4724, o19x4698, o19x3434,
    o19x4703,
   o19x4750] q19x6f0Part0042 q19x6f0Part0043 q19x6f0Part0044 q19x6f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0047 : Tree := (.leaf [o19x3402,o19x4702])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0048 : Tree := (.leaf
    [o19x4732,o19x3402,o19x3468,o19x4733,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0049 : Tree := (.leaf [o19x3546,o19x4733,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0050 : Tree := (.leaf
    [o19x3402,o19x3468,o19x4702,o19x4733,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0051 : Tree := (.split [o19x4724,o19x3568,o19x4698,o19x3453]
    q19x6f0Part0047 q19x6f0Part0048 q19x6f0Part0049 q19x6f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0052 : Tree := (.leaf [o19x4698,o19x4703])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0053 : Tree := (.leaf
    [o19x3546,o19x4698,o19x3453,o19x4752,o19x4733])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0054 : Tree := (.leaf
    [o19x4753,o19x4754,o19x3546,o19x3669,o19x4755])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0055 : Tree := (.leaf [o19x3568,o19x4698])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0056 : Tree := (.split [o19x4724,o19x4751,o19x4702,o19x4750]
    q19x6f0Part0052 q19x6f0Part0053 q19x6f0Part0054 q19x6f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0057 : Tree := (.leaf [o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0058 : Tree := (.leaf [o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0059 : Tree := (.leaf [o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0061 : Tree := (.split
    [o19x3568,o19x3402,o19x4719,o19x4698,o19x3453,o19x4699,o19x4702] q19x6f0Part0057
    q19x6f0Part0058 q19x6f0Part0059 q19x6f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0062 : Tree := (.split [o19x3401, o19x3467, o19x4716,
    o19x4696, o19x4697, o19x4718, o19x4720, o19x3433,
   o19x3409, o19x3507, o19x4700, o19x3537, o19x4721, o19x4704, o19x3497, o19x4727, o19x3706,
   o19x3448, o19x4706, o19x4749, o19x4707, o19x3419, o19x4708, o19x3986, o19x3540, o19x4722,
   o19x3685, o19x3423, o19x3460, o19x4711] q19x6f0Part0046 q19x6f0Part0051 q19x6f0Part0056
    q19x6f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0063 : Tree := (.leaf [o19x4714, o19x3465, o19x4760])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0064 : Tree := (.leaf [o19x3468,o19x3480,o19x3530,o19x4760])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0065 : Tree := (.leaf [o19x3433])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0066 : Tree := (.leaf [o19x3465,o19x4760])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0067 : Tree := (.split [o19x4738, o19x3441, o19x4696,
    o19x4697, o19x4108, o19x4759, o19x3706,
   o19x3419, o19x3444, o19x3423] q19x6f0Part0063 q19x6f0Part0064 q19x6f0Part0065
    q19x6f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0068 : Tree := (.leaf [o19x4696, o19x4759, o19x3706,
    o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0069 : Tree := (.leaf
    [o19x3467,o19x4735,o19x4759,o19x3605,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0070 : Tree := (.leaf
    [o19x3467,o19x3415,o19x3706,o19x3423,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0071 : Tree := (.leaf [o19x4735,o19x3664,o19x3605])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0072 : Tree := (.split [o19x4738, o19x3468, o19x4726,
    o19x4108, o19x3457, o19x3480, o19x3419, o19x3530,
   o19x4760, o19x4734] q19x6f0Part0068 q19x6f0Part0069 q19x6f0Part0070 q19x6f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0073 : Tree := (.leaf [o19x4715, o19x4700, o19x3436])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0074 : Tree := (.leaf [o19x4738,o19x4700,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0075 : Tree := (.leaf
    [o19x4720,o19x3507,o19x4700,o19x3480,o19x4708])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0076 : Tree := (.leaf [o19x4738,o19x4759,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0077 : Tree := (.split [o19x3467, o19x4696, o19x4697,
    o19x3468, o19x4108, o19x3706, o19x3419, o19x3423,
   o19x3460] q19x6f0Part0073 q19x6f0Part0074 q19x6f0Part0075 q19x6f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0078 : Tree := (.leaf [o19x3441, o19x3706,
   o19x3419, o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0079 : Tree := (.leaf [o19x4736,o19x4763])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0080 : Tree := (.leaf [o19x3441,o19x3706,o19x3419,o19x3423])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0081 : Tree := (.leaf [o19x4736,o19x4764,o19x3441])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0082 : Tree := (.split [o19x4738, o19x3468, o19x3984,
    o19x4761, o19x4108, o19x3415, o19x4759, o19x3465,
   o19x3457, o19x3480, o19x3444, o19x3605, o19x4760, o19x4762] q19x6f0Part0078 q19x6f0Part0079
    q19x6f0Part0080 q19x6f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0083 : Tree := (.split [o19x3401, o19x3568, o19x4716,
    o19x3402, o19x4718, o19x4719, o19x4698, o19x4717,
   o19x3453, o19x3454, o19x4756, o19x3409, o19x4699, o19x4757, o19x4702, o19x3537, o19x4758,
   o19x4703, o19x3474, o19x3477, o19x3699, o19x4707, o19x3557, o19x3558, o19x4725, o19x4711,
   o19x3428] q19x6f0Part0067 q19x6f0Part0072 q19x6f0Part0077 q19x6f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0084 : Tree := (.split [o19x3363, o19x3364, o19x4675,
    o19x4676, o19x3365, o19x3366, o19x3367,
    o19x3368, o19x4677, o19x4678, o19x3370, o19x3375, o19x4679, o19x4680, o19x3378, o19x4681,
    o19x3379, o19x4682, o19x4683, o19x3381, o19x4684, o19x3384, o19x3385, o19x4685, o19x3387,
    o19x4686, o19x4687, o19x4688, o19x3389, o19x4689, o19x4690, o19x3391, o19x4691, o19x4692,
    o19x4693, o19x4694, o19x4695, o19x3398] q19x6f0Part0020 q19x6f0Part0041 q19x6f0Part0062
    q19x6f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0085 : Tree := (.leaf [o19x3402, o19x4675, o19x3368,
    o19x4678,
   o19x3611])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0086 : Tree := (.leaf [o19x4738,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0087 : Tree := (.leaf [o19x4778,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0088 : Tree := (.leaf [o19x4738,o19x3402,o19x4675,o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0089 : Tree := (.split [o19x3513, o19x4718, o19x4776,
    o19x4777, o19x3603, o19x3470, o19x4726,
   o19x3505, o19x4737, o19x3606, o19x4695] q19x6f0Part0085 q19x6f0Part0086 q19x6f0Part0087
    q19x6f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0090 : Tree := (.leaf [o19x4718,
   o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0091 : Tree := (.leaf [o19x4738,o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0092 : Tree := (.leaf [o19x4718,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0093 : Tree := (.leaf [o19x4718,o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0094 : Tree := (.split [o19x3622, o19x3513, o19x3505,
    o19x3626, o19x3627, o19x3530, o19x3629] q19x6f0Part0090 q19x6f0Part0091 q19x6f0Part0092
    q19x6f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0095 : Tree := (.leaf [o19x4776, o19x4777, o19x3603,
    o19x3470, o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0096 : Tree := (.leaf [o19x3603,o19x3470,o19x3646,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0097 : Tree := (.leaf [o19x3516,o19x4780])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0098 : Tree := (.leaf
    [o19x3603,o19x3470,o19x3646,o19x3626,o19x4737])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0099 : Tree := (.split [o19x3513, o19x4718, o19x4726,
    o19x3507, o19x4779, o19x4778, o19x3606, o19x3629] q19x6f0Part0095 q19x6f0Part0096
    q19x6f0Part0097 q19x6f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0100 : Tree := (.leaf [o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0101 : Tree := (.leaf [o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0102 : Tree := (.leaf [o19x3513,o19x3646,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0103 : Tree := (.leaf [o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0104 : Tree := (.split [o19x4738, o19x4718, o19x3603,
    o19x4781, o19x4678, o19x3633, o19x3385, o19x3606] q19x6f0Part0100 q19x6f0Part0101
    q19x6f0Part0102 q19x6f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0105 : Tree := (.split [o19x3401, o19x3467, o19x4716,
    o19x4771, o19x3468, o19x4676, o19x3365, o19x3366, o19x3451,
   o19x3453, o19x4772, o19x3370, o19x4773, o19x3503, o19x3500, o19x3504, o19x4774, o19x4775,
   o19x4694] q19x6f0Part0089 q19x6f0Part0094 q19x6f0Part0099 q19x6f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0106 : Tree := (.leaf [o19x3467, o19x3660])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0107 : Tree := (.leaf [o19x3658,o19x3467,o19x3660])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0108 : Tree := (.leaf [o19x3467,o19x3660])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0109 : Tree := (.leaf [o19x3658,o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0110 : Tree := (.split [o19x3401, o19x4738, o19x4792,
    o19x4704, o19x3500, o19x3633, o19x4775, o19x3629, o19x4793] q19x6f0Part0106 q19x6f0Part0107
    q19x6f0Part0108 q19x6f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0115 : Tree := (.split [o19x4738, o19x3658, o19x4794,
    o19x4792, o19x4778, o19x4795, o19x4796, o19x3674,
   o19x3660, o19x4797, o19x4208, o19x4793] q19x6f0Part0111 q19x6f0Part0112 q19x6f0Part0113
    q19x6f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0116 : Tree := (.leaf [o19x3454, o19x4704, o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0117 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0118 : Tree := (.leaf [o19x4704,o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0119 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0120 : Tree := (.split [o19x3467, o19x4794, o19x4798,
    o19x3370, o19x4778, o19x3640, o19x4796, o19x4799,
   o19x3674, o19x3629, o19x3660] q19x6f0Part0116 q19x6f0Part0117 q19x6f0Part0118
    q19x6f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0121 : Tree := (.leaf [o19x4794,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0122 : Tree := (.leaf
    [o19x4794,o19x4792,o19x4795,o19x3674,o19x3660,o19x4208,o19x4793])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0123 : Tree := (.leaf
    [o19x4794,o19x4792,o19x4795,o19x3674,o19x3660,o19x4208,o19x4793])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0124 : Tree := (.leaf [o19x4794])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0125 : Tree := (.split
    [o19x4738,o19x3658,o19x3633,o19x4796,o19x4797] q19x6f0Part0121 q19x6f0Part0122
    q19x6f0Part0123 q19x6f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0126 : Tree := (.split [o19x3622, o19x4782, o19x4783,
    o19x4771, o19x3624, o19x3366, o19x4784, o19x4785,
   o19x3665, o19x3651, o19x3672, o19x4786, o19x4787, o19x4021, o19x3457, o19x3654, o19x4188,
   o19x4788, o19x4789, o19x3656, o19x3627, o19x3530, o19x4686, o19x4790, o19x4791] q19x6f0Part0110
    q19x6f0Part0115 q19x6f0Part0120 q19x6f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0127 : Tree := (.leaf [o19x3468, o19x3365, o19x4718,
    o19x3516, o19x4694])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0128 : Tree := (.leaf [o19x3622,o19x4784,o19x3627,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0129 : Tree := (.leaf [o19x3468,o19x4756,o19x3674,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0130 : Tree := (.leaf [o19x3468,o19x3365,o19x3646,o19x3627])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0131 : Tree := (.split [o19x4716, o19x4676,
   o19x4803, o19x4772, o19x3507, o19x3671, o19x3672, o19x4804, o19x3684, o19x4805, o19x3429]
    q19x6f0Part0127 q19x6f0Part0128 q19x6f0Part0129 q19x6f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0132 : Tree := (.leaf [o19x4676,
   o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0133 : Tree := (.leaf [o19x4798,o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0134 : Tree := (.leaf [o19x4798,o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0135 : Tree := (.leaf [o19x4798,o19x4807])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0136 : Tree := (.split [o19x3622, o19x4784, o19x3669,
    o19x3507, o19x3627, o19x3674, o19x3660] q19x6f0Part0132 q19x6f0Part0133 q19x6f0Part0134
    q19x6f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0137 : Tree := (.leaf [o19x4716, o19x4756, o19x3677,
   o19x4807, o19x3429])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0138 : Tree := (.leaf [o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0139 : Tree := (.leaf [o19x3622,o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0140 : Tree := (.leaf [o19x3622,o19x4716,o19x4676])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0141 : Tree := (.split [o19x4784, o19x3669, o19x4803,
    o19x3507, o19x3671, o19x3516, o19x3684, o19x3627,
   o19x3674, o19x4808, o19x3660, o19x4711, o19x4806] q19x6f0Part0137 q19x6f0Part0138
    q19x6f0Part0139 q19x6f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0142 : Tree := (.leaf [o19x4716,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0143 : Tree := (.leaf [o19x3674,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0144 : Tree := (.leaf [o19x3669,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0145 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0146 : Tree := (.split
    [o19x3622,o19x4676,o19x4784,o19x3454,o19x3507,o19x3627] q19x6f0Part0142 q19x6f0Part0143
    q19x6f0Part0144 q19x6f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0147 : Tree := (.split [o19x3401, o19x3467, o19x3513,
    o19x4771, o19x3366, o19x3664, o19x3665, o19x4800,
   o19x4779, o19x3370, o19x4792, o19x4786, o19x4773, o19x4752, o19x4704, o19x3500, o19x4778,
   o19x4789, o19x4775, o19x3629, o19x3630, o19x4801, o19x4802] q19x6f0Part0131 q19x6f0Part0136
    q19x6f0Part0141 q19x6f0Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0148 : Tree := (.leaf [o19x3467, o19x4716,
   o19x4676, o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0149 : Tree := (.leaf [o19x3401,o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0150 : Tree := (.leaf [o19x3401,o19x3658,o19x3467,o19x4676])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0151 : Tree := (.leaf [o19x3658,o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0152 : Tree := (.split [o19x3365, o19x4718, o19x4144,
   o19x3453, o19x4702, o19x4775, o19x3384, o19x3960, o19x4019] q19x6f0Part0148 q19x6f0Part0149
    q19x6f0Part0150 q19x6f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0153 : Tree := (.leaf [o19x3401, o19x3513])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0154 : Tree := (.leaf [o19x4782,o19x4783,o19x4021])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0155 : Tree := (.leaf [o19x4782,o19x3513,o19x4021])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0156 : Tree := (.leaf [o19x4782,o19x3740])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0157 : Tree := (.split [o19x3658, o19x3738, o19x3366,
    o19x4701, o19x4786, o19x3457, o19x4217, o19x4801] q19x6f0Part0153 q19x6f0Part0154
    q19x6f0Part0155 q19x6f0Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0158 : Tree := (.leaf [o19x3658, o19x3467,
   o19x4676, o19x4718, o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0159 : Tree := (.leaf [o19x3658,o19x4701,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0160 : Tree := (.leaf [o19x3658,o19x3467,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0161 : Tree := (.leaf [o19x3658,o19x4701])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0162 : Tree := (.split [o19x3401, o19x3513, o19x3366,
    o19x4786, o19x4775, o19x4791] q19x6f0Part0158 q19x6f0Part0159 q19x6f0Part0160
    q19x6f0Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0163 : Tree := (.leaf [o19x4718, o19x3368, o19x3453])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0164 : Tree := (.leaf [o19x4814])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0165 : Tree := (.leaf [o19x4718,o19x3453])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0166 : Tree := (.leaf [o19x4718,o19x4814,o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0167 : Tree := (.split [o19x3658, o19x3738, o19x3365,
    o19x4701, o19x4702, o19x3457, o19x3740, o19x4813] q19x6f0Part0163 q19x6f0Part0164
    q19x6f0Part0165 q19x6f0Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0168 : Tree := (.split [o19x3622, o19x4738, o19x3624,
    o19x4809, o19x3651, o19x3454, o19x3370, o19x4810,
   o19x3500, o19x3633, o19x4787, o19x4149, o19x4811, o19x3519, o19x4789, o19x3385, o19x3606,
   o19x3597, o19x3530, o19x4226, o19x4686, o19x4812] q19x6f0Part0152 q19x6f0Part0157
    q19x6f0Part0162 q19x6f0Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0169 : Tree := (.split [o19x4736, o19x4732, o19x3568,
    o19x4719, o19x4720, o19x3569, o19x3964, o19x3571,
   o19x4677, o19x4700, o19x3573, o19x3555, o19x3577, o19x4765, o19x3497, o19x3416, o19x4120,
   o19x4766, o19x3579, o19x4733, o19x3421, o19x3586, o19x3460, o19x4767, o19x3426, o19x3588,
   o19x4734, o19x4768, o19x4746, o19x3533, o19x3592, o19x4769, o19x4770, o19x3535] q19x6f0Part0105
    q19x6f0Part0126 q19x6f0Part0147 q19x6f0Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0170 : Tree := (.leaf [o19x3365, o19x3434, o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0171 : Tree := (.leaf [o19x3365,o19x4698])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0172 : Tree := (.leaf [o19x3434])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0173 : Tree := (.leaf [o19x3365,o19x4698,o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0174 : Tree := (.split [o19x4753, o19x4696, o19x4718,
    o19x3537,
   o19x4825, o19x4826, o19x4734, o19x4827] q19x6f0Part0170 q19x6f0Part0171 q19x6f0Part0172
    q19x6f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0175 : Tree := (.leaf [o19x4753,o19x4825])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0176 : Tree := (.leaf [o19x4732,o19x4753,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0177 : Tree := (.leaf [o19x4753,o19x4825,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0178 : Tree := (.leaf
    [o19x4732,o19x4753,o19x3468,o19x3365,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0179 : Tree := (.split
    [o19x4736,o19x4771,o19x4719,o19x3555,o19x4186,o19x3592] q19x6f0Part0175 q19x6f0Part0176
    q19x6f0Part0177 q19x6f0Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0180 : Tree := (.leaf [o19x3676, o19x4826])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0181 : Tree := (.leaf [o19x3676,o19x4771,o19x4829])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0182 : Tree := (.leaf [o19x3676,o19x3648,o19x4829])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0183 : Tree := (.leaf [o19x4736,o19x4771])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0184 : Tree := (.split [o19x4753, o19x4696, o19x4719,
    o19x3555, o19x4825, o19x3640, o19x4734, o19x4828] q19x6f0Part0180 q19x6f0Part0181
    q19x6f0Part0182 q19x6f0Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0185 : Tree := (.leaf [o19x4753, o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0186 : Tree := (.leaf [o19x4736,o19x4732,o19x3568,o19x3468])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0187 : Tree := (.leaf [o19x4736,o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0188 : Tree := (.leaf [o19x4732,o19x3568,o19x3468,o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0189 : Tree := (.split [o19x3365, o19x4718, o19x4698,
    o19x4730, o19x3537, o19x4706, o19x4830, o19x3592,
   o19x4695] q19x6f0Part0185 q19x6f0Part0186 q19x6f0Part0187 q19x6f0Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0190 : Tree := (.split [o19x4724, o19x3364, o19x4697,
    o19x4820, o19x3546, o19x4821, o19x4822, o19x3518, o19x4704,
   o19x4727, o19x4755, o19x4823, o19x3706, o19x4679, o19x4749, o19x4691, o19x3393, o19x4694,
   o19x4780, o19x4824, o19x4742, o19x3719] q19x6f0Part0174 q19x6f0Part0179 q19x6f0Part0184
    q19x6f0Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0191 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0192 : Tree := (.leaf [o19x4785,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0193 : Tree := (.leaf [o19x4691,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0194 : Tree := (.leaf [o19x3568,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0195 : Tree := (.split [o19x4724, o19x3468,
   o19x4821, o19x3678, o19x4765, o19x4832] q19x6f0Part0191 q19x6f0Part0192 q19x6f0Part0193
    q19x6f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0196 : Tree := (.leaf [o19x4724, o19x3568, o19x3468])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0197 : Tree := (.leaf [o19x4724,o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0198 : Tree := (.leaf [o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0199 : Tree := (.leaf
    [o19x3568,o19x3664,o19x4807,o19x3429,o19x4802])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0200 : Tree := (.split [o19x4785, o19x3569, o19x3678,
    o19x4779, o19x4792, o19x4765, o19x3579, o19x3711,
   o19x4834, o19x3674, o19x4832, o19x4806, o19x4770] q19x6f0Part0196 q19x6f0Part0197
    q19x6f0Part0198 q19x6f0Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0201 : Tree := (.leaf [o19x3992,
   o19x3429])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0202 : Tree := (.leaf [o19x3992,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0203 : Tree := (.leaf [o19x3992,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0204 : Tree := (.leaf [o19x3468,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0205 : Tree := (.split [o19x4724, o19x4785, o19x3678,
    o19x4765, o19x4834, o19x4832, o19x4806] q19x6f0Part0201 q19x6f0Part0202 q19x6f0Part0203
    q19x6f0Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0206 : Tree := (.leaf [o19x4676, o19x4718, o19x4836,
    o19x4832])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0207 : Tree := (.leaf [o19x4676,o19x3664,o19x3674,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0208 : Tree := (.leaf [o19x4724,o19x3678,o19x4832,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0209 : Tree := (.leaf
    [o19x4676,o19x3365,o19x4718,o19x4779,o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0210 : Tree := (.split [o19x3568, o19x3468, o19x3569,
    o19x3686, o19x4792, o19x4835, o19x3503, o19x4765,
   o19x3586, o19x4807, o19x4770] q19x6f0Part0206 q19x6f0Part0207 q19x6f0Part0208
    q19x6f0Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0211 : Tree := (.split [o19x4736, o19x4732, o19x3513,
    o19x4771, o19x4719, o19x3665, o19x4756, o19x4800,
   o19x3671, o19x3573, o19x3555, o19x3577, o19x4704, o19x3500, o19x3516, o19x4727, o19x4831,
   o19x4778, o19x3640, o19x3677, o19x3629, o19x3393, o19x3592] q19x6f0Part0195 q19x6f0Part0200
    q19x6f0Part0205 q19x6f0Part0210)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0212 : Tree := (.leaf [o19x3715])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0213 : Tree := (.leaf
    [o19x3715,o19x3671,o19x4842,o19x3697,o19x4778,o19x4834,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0214 : Tree := (.leaf
    [o19x3715,o19x3671,o19x4842,o19x3697,o19x4778,o19x4834,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0215 : Tree := (.leaf [o19x3715,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0216 : Tree := (.split [o19x4753, o19x3364, o19x4822,
    o19x4841, o19x4027] q19x6f0Part0212 q19x6f0Part0213 q19x6f0Part0214 q19x6f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0217 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0218 : Tree := (.leaf [o19x4704,o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0219 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0220 : Tree := (.leaf [o19x4821,o19x4704,o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0221 : Tree := (.split [o19x4732, o19x3715, o19x3992,
    o19x4727, o19x4778, o19x4834, o19x3629, o19x4801,
   o19x4027, o19x4806, o19x3707] q19x6f0Part0217 q19x6f0Part0218 q19x6f0Part0219
    q19x6f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0226 : Tree := (.split [o19x4753, o19x3364, o19x3715,
    o19x3671, o19x4842, o19x3697, o19x4778, o19x4834,
   o19x4841, o19x3629, o19x4027, o19x4806] q19x6f0Part0222 q19x6f0Part0223 q19x6f0Part0224
    q19x6f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0227 : Tree := (.leaf [o19x4732, o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0228 : Tree := (.leaf [o19x4732,o19x4834])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0229 : Tree := (.leaf [o19x4732,o19x4753,o19x4834])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0230 : Tree := (.leaf [o19x4732,o19x4834])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0231 : Tree := (.split [o19x4736, o19x3364, o19x4822,
    o19x3671, o19x4704, o19x3500, o19x3697, o19x4778,
   o19x3592] q19x6f0Part0227 q19x6f0Part0228 q19x6f0Part0229 q19x6f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0232 : Tree := (.split [o19x4724, o19x3676, o19x4697,
    o19x3513, o19x3648, o19x4719, o19x4820, o19x3678,
   o19x3669, o19x4800, o19x4835, o19x3555, o19x4829, o19x3706, o19x4837, o19x4186, o19x3711,
   o19x4734, o19x4838, o19x4839, o19x3512, o19x4832, o19x4691, o19x4840, o19x3719] q19x6f0Part0216
    q19x6f0Part0221 q19x6f0Part0226 q19x6f0Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0233 : Tree := (.leaf [o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0234 : Tree := (.leaf [o19x4771,o19x4836,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0235 : Tree := (.leaf [o19x4724])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0236 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0237 : Tree := (.split [o19x3364, o19x3365, o19x3367,
    o19x4777, o19x3368, o19x4822,
   o19x3384, o19x4780] q19x6f0Part0233 q19x6f0Part0234 q19x6f0Part0235 q19x6f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0238 : Tree := (.leaf [o19x4776, o19x4777, o19x4836,
    o19x4833, o19x3611])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0239 : Tree := (.leaf [o19x4779,o19x3606])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0240 : Tree := (.leaf [o19x4776,o19x4777,o19x4836,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0241 : Tree := (.leaf
    [o19x4776,o19x4777,o19x3603,o19x3470,o19x3384])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0242 : Tree := (.split [o19x4771, o19x3365, o19x4765,
    o19x3516, o19x3504, o19x4778, o19x3629, o19x4780] q19x6f0Part0238 q19x6f0Part0239
    q19x6f0Part0240 q19x6f0Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0243 : Tree := (.leaf [o19x3365,
   o19x4822])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0244 : Tree := (.leaf [o19x3365,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0245 : Tree := (.leaf [o19x3364,o19x4822])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0246 : Tree := (.leaf [o19x3365,o19x4822])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0247 : Tree := (.split [o19x4724, o19x4771, o19x4778,
    o19x4740, o19x4832, o19x4691, o19x4833] q19x6f0Part0243 q19x6f0Part0244 q19x6f0Part0245
    q19x6f0Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0248 : Tree := (.leaf [o19x3364, o19x3402, o19x4675,
    o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0249 : Tree := (.leaf [o19x4778,o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0250 : Tree := (.leaf [o19x3364,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0251 : Tree := (.leaf
    [o19x3402,o19x4675,o19x3368,o19x4678,o19x4737])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0252 : Tree := (.split [o19x4771, o19x3365, o19x4776,
    o19x4777, o19x3603, o19x3470, o19x3504, o19x3384,
   o19x4740, o19x4780, o19x3611] q19x6f0Part0248 q19x6f0Part0249 q19x6f0Part0250
    q19x6f0Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0253 : Tree := (.split [o19x4736, o19x4732, o19x3568,
    o19x3513, o19x3468, o19x4676, o19x4718, o19x4719,
   o19x4698, o19x3686, o19x4677, o19x4726, o19x3573, o19x4804, o19x4704, o19x4727, o19x3385,
   o19x3592, o19x3486] q19x6f0Part0237 q19x6f0Part0242 q19x6f0Part0247 q19x6f0Part0252)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0254 : Tree := (.split [o19x3401, o19x3467, o19x4716,
    o19x3366, o19x4720, o19x3451, o19x3571, o19x4803,
   o19x4751, o19x3507, o19x4700, o19x4815, o19x4786, o19x4773, o19x4752, o19x3497, o19x4816,
   o19x4680, o19x3457, o19x3378, o19x3478, o19x4682, o19x4817, o19x4733, o19x3419, o19x4818,
   o19x3684, o19x4775, o19x3685, o19x4688, o19x3460, o19x4711, o19x4805, o19x4819] q19x6f0Part0190
    q19x6f0Part0211 q19x6f0Part0232 q19x6f0Part0253)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0255 : Tree := (.leaf [o19x3401, o19x4764, o19x3441])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0256 : Tree := (.leaf [o19x4764,o19x4787,o19x3740,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0257 : Tree := (.leaf [o19x3401,o19x3465])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0258 : Tree := (.leaf [o19x4764,o19x4787,o19x3740,o19x4849])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0259 : Tree := (.split [o19x3364, o19x4676, o19x3984,
    o19x4761,
   o19x4763, o19x4757, o19x3415, o19x4054, o19x4129, o19x4690, o19x4848, o19x4692, o19x4039]
    q19x6f0Part0255 q19x6f0Part0256 q19x6f0Part0257 q19x6f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0260 : Tree := (.leaf [o19x3364, o19x3984, o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0261 : Tree := (.leaf
    [o19x3571,o19x4765,o19x3497,o19x4690,o19x3742])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0262 : Tree := (.leaf [o19x3364,o19x3497,o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0263 : Tree := (.leaf [o19x3891,o19x3497,o19x4850])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0264 : Tree := (.split [o19x4732, o19x3738, o19x3624,
    o19x4676, o19x4757, o19x4787, o19x3740, o19x4733,
   o19x4746] q19x6f0Part0260 q19x6f0Part0261 q19x6f0Part0262 q19x6f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0265 : Tree := (.leaf [o19x3363, o19x4756, o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0266 : Tree := (.leaf
    [o19x4732,o19x4761,o19x4787,o19x3740,o19x4733])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0267 : Tree := (.leaf
    [o19x4732,o19x3363,o19x3984,o19x4733,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0268 : Tree := (.leaf [o19x3738,o19x3984,o19x4787,o19x3740])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0269 : Tree := (.split [o19x3364, o19x4676, o19x4757,
    o19x3457, o19x4734, o19x4690, o19x4746, o19x4691,
   o19x4039] q19x6f0Part0265 q19x6f0Part0266 q19x6f0Part0267 q19x6f0Part0268)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0270 : Tree := (.leaf [o19x4763, o19x4039])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0271 : Tree := (.leaf [o19x4851])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0272 : Tree := (.leaf [o19x4676,o19x4690,o19x4691,o19x4039])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0273 : Tree := (.leaf [o19x3751,o19x4763,o19x4039])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0274 : Tree := (.split [o19x4764, o19x3364, o19x3738,
    o19x3624, o19x3984, o19x4757, o19x4787, o19x3740,
   o19x4849, o19x4848] q19x6f0Part0270 q19x6f0Part0271 q19x6f0Part0272 q19x6f0Part0273)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0275 : Tree := (.split [o19x4736, o19x3568, o19x4716,
    o19x4675, o19x3365,
   o19x3366, o19x4698, o19x4821, o19x3664, o19x4717, o19x3453, o19x3409, o19x4108, o19x4702,
   o19x3537, o19x4703, o19x3474, o19x3514, o19x3435, o19x3579, o19x4681, o19x3379, o19x4845,
   o19x4689, o19x4846, o19x4745, o19x4847] q19x6f0Part0259 q19x6f0Part0264 q19x6f0Part0269
    q19x6f0Part0274)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0277 : Tree := (.leaf [o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0278 : Tree := (.leaf [o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0279 : Tree := (.leaf [o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0280 : Tree := (.split [o19x4716, o19x4675, o19x3366,
    o19x4698,
   o19x3453, o19x3537, o19x3435] q19x6f0Part0276 q19x6f0Part0277 q19x6f0Part0278
    q19x6f0Part0279)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0281 : Tree := (.leaf [o19x4716,o19x3453])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0282 : Tree := (.leaf
    [o19x3658,o19x3681,o19x4785,o19x4809,o19x4811])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0283 : Tree := (.leaf
    [o19x4698,o19x3453,o19x4809,o19x3577,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0284 : Tree := (.leaf [o19x3453,o19x3474])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0285 : Tree := (.split [o19x3622,o19x3964,o19x3537,o19x3745]
    q19x6f0Part0281 q19x6f0Part0282 q19x6f0Part0283 q19x6f0Part0284)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0286 : Tree := (.leaf [o19x4675, o19x4676, o19x3537,
    o19x3460,
   o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0287 : Tree := (.leaf [o19x4809,o19x3460,o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0288 : Tree := (.leaf
    [o19x3467,o19x4675,o19x4676,o19x3460,o19x4690])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0289 : Tree := (.leaf [o19x4675,o19x3537])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0290 : Tree := (.split [o19x3622, o19x4716, o19x4698,
    o19x3453] q19x6f0Part0286 q19x6f0Part0287 q19x6f0Part0288 q19x6f0Part0289)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0291 : Tree := (.leaf [o19x4675,o19x3435,o19x4856])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0293 : Tree := (.leaf [o19x4716,o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0294 : Tree := (.leaf [o19x4675,o19x3435,o19x4856])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0295 : Tree := (.split
    [o19x3622,o19x4814,o19x3453,o19x3474,o19x3745] q19x6f0Part0291 q19x6f0Part0292
    q19x6f0Part0293 q19x6f0Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0296 : Tree := (.split [o19x4736, o19x4732, o19x3568,
    o19x3738, o19x3624, o19x3365, o19x4717, o19x3571,
   o19x4851, o19x4700, o19x3370, o19x4702, o19x4852, o19x3500, o19x4765, o19x3497, o19x4787,
   o19x3579, o19x3740, o19x4733, o19x4774, o19x4853, o19x3960, o19x4812, o19x4745, o19x4746,
   o19x4854, o19x4855, o19x4769, o19x3742] q19x6f0Part0280 q19x6f0Part0285 q19x6f0Part0290
    q19x6f0Part0295)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0297 : Tree := (.leaf [o19x3363, o19x3364, o19x4687,
    o19x4691, o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0298 : Tree := (.leaf
    [o19x4736,o19x3363,o19x3497,o19x4787,o19x4858])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0299 : Tree := (.leaf
    [o19x3363,o19x3364,o19x4688,o19x4691,o19x4692])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0300 : Tree := (.leaf
    [o19x4736,o19x3364,o19x4787,o19x3740,o19x4845])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0301 : Tree := (.split [o19x3467,
   o19x3409, o19x3375, o19x3457, o19x4707, o19x3419, o19x3381, o19x4744, o19x4760, o19x3460,
   o19x4745, o19x4728, o19x4731] q19x6f0Part0297 q19x6f0Part0298 q19x6f0Part0299
    q19x6f0Part0300)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0302 : Tree := (.leaf [o19x4717, o19x3457, o19x3505])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0303 : Tree := (.leaf [o19x4771,o19x4810,o19x4226])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0304 : Tree := (.leaf [o19x4771,o19x3457,o19x3505,o19x4859])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0305 : Tree := (.leaf [o19x3738,o19x4717,o19x4860])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0306 : Tree := (.split [o19x4736, o19x3467, o19x4144,
    o19x4700, o19x4765, o19x3497, o19x4787, o19x3460,
   o19x4745, o19x4858] q19x6f0Part0302 q19x6f0Part0303 q19x6f0Part0304 q19x6f0Part0305)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0307 : Tree := (.leaf [o19x3364,
   o19x4744, o19x4745, o19x4692, o19x3488])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0308 : Tree := (.leaf [o19x3401,o19x4771,o19x3497,o19x4858])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0309 : Tree := (.leaf [o19x3401,o19x3497,o19x3611])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0310 : Tree := (.leaf
    [o19x4717,o19x3497,o19x4787,o19x4745,o19x4858])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0311 : Tree := (.split [o19x4736, o19x3363, o19x3467,
    o19x4700, o19x3457, o19x3460, o19x4740] q19x6f0Part0307 q19x6f0Part0308 q19x6f0Part0309
    q19x6f0Part0310)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0312 : Tree := (.leaf [o19x3738, o19x3409, o19x4757,
    o19x3537])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0313 : Tree := (.leaf [o19x3467,o19x3738,o19x4700])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0314 : Tree := (.leaf [o19x3467,o19x4700,o19x3457,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0315 : Tree := (.leaf [o19x3738,o19x3409,o19x3537,o19x3742])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0316 : Tree := (.split [o19x4736, o19x3624, o19x4144,
    o19x4717, o19x4702, o19x4765, o19x3497, o19x4787,
   o19x3740, o19x4744, o19x4745] q19x6f0Part0312 q19x6f0Part0313 q19x6f0Part0314
    q19x6f0Part0315)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0317 : Tree := (.split [o19x4732, o19x3568, o19x4716,
    o19x4675, o19x4676, o19x3365, o19x3366, o19x4698,
   o19x3571, o19x3453, o19x4677, o19x3370, o19x4703, o19x3474, o19x3504, o19x4857, o19x4733,
   o19x4774, o19x3525, o19x3387, o19x4739, o19x4734, o19x4690, o19x4746] q19x6f0Part0301
    q19x6f0Part0306 q19x6f0Part0311 q19x6f0Part0316)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0318 : Tree := (.leaf [o19x4763, o19x4757, o19x3379,
   o19x4863])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0319 : Tree := (.leaf [o19x4732])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0320 : Tree := (.leaf [o19x4732])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0321 : Tree := (.leaf
    [o19x4864,o19x4757,o19x3379,o19x4865,o19x4863])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0322 : Tree := (.split [o19x3751, o19x3568,
   o19x3891, o19x4698, o19x3409, o19x4786, o19x4681] q19x6f0Part0318 q19x6f0Part0319
    q19x6f0Part0320 q19x6f0Part0321)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0323 : Tree := (.leaf [o19x3751, o19x3891, o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0324 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0325 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0326 : Tree := (.leaf [o19x3751,o19x3622,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0327 : Tree := (.split [o19x4732, o19x3365, o19x4814,
    o19x4866, o19x4867, o19x4852, o19x4765, o19x3848,
   o19x4856] q19x6f0Part0323 q19x6f0Part0324 q19x6f0Part0325 q19x6f0Part0326)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0328 : Tree := (.leaf [o19x3891, o19x4757])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0329 : Tree := (.leaf [o19x3571,o19x4856])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0330 : Tree := (.leaf [o19x3571])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0331 : Tree := (.leaf [o19x3751,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0332 : Tree := (.split [o19x4732, o19x3568, o19x3365,
    o19x3366, o19x4698, o19x3409, o19x4765, o19x4733] q19x6f0Part0328 q19x6f0Part0329
    q19x6f0Part0330 q19x6f0Part0331)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0333 : Tree := (.leaf [o19x4865,o19x4863])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0334 : Tree := (.leaf [o19x4866])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0335 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0336 : Tree := (.leaf [o19x4866,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0337 : Tree := (.split
    [o19x3751,o19x4732,o19x3568,o19x3891,o19x4864,o19x3409] q19x6f0Part0333 q19x6f0Part0334
    q19x6f0Part0335 q19x6f0Part0336)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0338 : Tree := (.split [o19x4736, o19x4716, o19x4675,
    o19x3738, o19x3624, o19x4717, o19x3453, o19x4815,
   o19x4702, o19x3537, o19x4810, o19x4703, o19x3474, o19x4861, o19x3500, o19x3497, o19x3435,
   o19x4825, o19x4787, o19x3985, o19x3579, o19x3740, o19x4076, o19x3523, o19x4862, o19x4774,
   o19x3960, o19x4689, o19x4745, o19x4746, o19x4073, o19x3742] q19x6f0Part0322 q19x6f0Part0327
    q19x6f0Part0332 q19x6f0Part0337)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0339 : Tree := (.split [o19x4738, o19x4735, o19x3402,
    o19x3468, o19x4718, o19x4719, o19x3451, o19x3368,
   o19x4781, o19x4678, o19x4727, o19x4743, o19x3519, o19x4766, o19x3477, o19x4843, o19x3480,
   o19x4844, o19x3605, o19x3723, o19x3384, o19x3385, o19x3530, o19x4748, o19x3696, o19x3558,
   o19x4725, o19x3426, o19x4768, o19x4747, o19x4694, o19x3727, o19x4695, o19x3728, o19x3535,
   o19x3967, o19x3719, o19x4729] q19x6f0Part0275 q19x6f0Part0296 q19x6f0Part0317
    q19x6f0Part0338)
/-- Generated certificate helper. -/
noncomputable def q19x6f0Part0340 : Tree := (.split [] q19x6f0Part0084 q19x6f0Part0169
    q19x6f0Part0254 q19x6f0Part0339)

/-- Generated certificate tree. -/
noncomputable def q19x6f0 : Tree := q19x6f0Part0340
theorem okq19x6f0 : (covered 19 dirs19 (3, 0, 1) (1, 0, 0) (0, 1, 1) q19x6f0 |||
  (sunMask% [
      "2z93/90080000000048c002000000010180000c001z75/2z71/108000ez283/305200002004009",
      "z15/2001z17/8z13/28z17/1z145/2210000108420842848412105080003128446420130804189",
      "8z13/226009800c00000006000002z15/100020022z22/200008z352/8080022z10/8000000020",
      "000000140000484288428000000010az11/28000004z61/2320064z11/9004000002z21/ca1z16",
      "/94000004z17/1z11/8cz11/1800004c200000ez35/c08z15/400000008z44/8z91/cz28/8z97/",
      "1z109/12z29/1z191/4z18/620004z11/300000000030804z66/104z20/4z27/4z34/430800000",
      "000184z11/10808000001z68/14z24/1z23/638z12/4030000008z113/800002z49/40a0000000",
      "5z10/4z61/11200a4009000004800004z31/1z15/4800000001z16/1019800000ccz18/44z68/2",
      "4z14/4z25/8000001z14/20000001z10/10084004210420000021z15/2z18/108z26/8z25/24z1",
      "4/4z25/8z25/240001z109/42z26/2z103/400012z11/24z76/402z11/862028z11/3000000400",
      "1108000018z15/4z20/2z15/1808080820904z12/100000004z72/1z267/2z139/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
