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


/-- Subdivision tree `q19x6f2` for the tripleq19x6face2 case. -/
noncomputable def q19x6f2_part_0000 : Tree := (.leaf [o19x4716, o19x4717])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0001 : Tree := (.leaf [o19x4717,o19x3385])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0002 : Tree := (.leaf [o19x3385,o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0003 : Tree := (.leaf [o19x4716,o19x4717])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0004 : Tree := (.split [o19x4714, o19x4715, o19x3467,
    o19x3402, o19x3819, o19x3474, o19x3970] q19x6f2_part_0000 q19x6f2_part_0001 q19x6f2_part_0002
    q19x6f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0005 : Tree := (.leaf [o19x4715,o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0006 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0008 : Tree := (.leaf [o19x4715,o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0009 : Tree := (.split
    [o19x4714,o19x4724,o19x3467,o19x3474,o19x4680,o19x3486] q19x6f2_part_0005 q19x6f2_part_0006
    q19x6f2_part_0007 q19x6f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0010 : Tree := (.leaf [o19x3474])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0011 : Tree := (.leaf [o19x3474])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0012 : Tree := (.leaf [o19x3976,o19x3474])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0013 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0014 : Tree := (.split [o19x4714,o19x4724,o19x4715,o19x3467]
    q19x6f2_part_0010 q19x6f2_part_0011 q19x6f2_part_0012 q19x6f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0015 : Tree := (.leaf [o19x4753, o19x4680])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0016 : Tree := (.leaf [o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0017 : Tree := (.leaf [o19x4753,o19x4680])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0018 : Tree := (.leaf [o19x4753,o19x4680])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0019 : Tree := (.split [o19x4714, o19x4715, o19x3972,
    o19x3819, o19x3474, o19x3590, o19x3970, o19x3927] q19x6f2_part_0015 q19x6f2_part_0016
    q19x6f2_part_0017 q19x6f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0020 : Tree := (.split [o19x3401, o19x3364, o19x3365,
    o19x3432,
    o19x4698, o19x3367, o19x3368, o19x3964, o19x4699, o19x4700, o19x3370, o19x4702, o19x3537,
    o19x4703, o19x4704, o19x3414, o19x3416, o19x3706, o19x4705, o19x3378, o19x3934, o19x4906,
    o19x4707, o19x3381, o19x4684, o19x3384, o19x4687, o19x4688, o19x3437, o19x4710, o19x4907,
    o19x4712, o19x4691, o19x4908, o19x4692, o19x4695] q19x6f2_part_0004 q19x6f2_part_0009
    q19x6f2_part_0014 q19x6f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0021 : Tree := (.leaf [o19x4718, o19x3432, o19x4720,
    o19x4699, o19x3474, o19x4907])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0022 : Tree := (.leaf [o19x4716,o19x4718,o19x4720])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0023 : Tree := (.leaf [o19x3813,o19x3432])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0024 : Tree := (.leaf
    [o19x3813,o19x3432,o19x3819,o19x4699,o19x3474])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0025 : Tree := (.split [o19x3365, o19x4698, o19x4703,
   o19x3497, o19x4705, o19x3378, o19x3934, o19x3977, o19x4707, o19x3437, o19x4712, o19x4908]
    q19x6f2_part_0021 q19x6f2_part_0022 q19x6f2_part_0023 q19x6f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0026 : Tree := (.leaf [o19x4718, o19x4698])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0027 : Tree := (.leaf [o19x4718,o19x3546,o19x3669,o19x4755])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0028 : Tree := (.leaf [o19x3546,o19x3669,o19x4755])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0029 : Tree := (.leaf [o19x3813,o19x4718,o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0030 : Tree := (.split [o19x4716, o19x4753, o19x3365,
    o19x4720, o19x4803, o19x3497, o19x4727, o19x3378,
   o19x3460] q19x6f2_part_0026 q19x6f2_part_0027 q19x6f2_part_0028 q19x6f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0031 : Tree := (.leaf [o19x4911, o19x4703, o19x3497,
   o19x3934, o19x3977])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0032 : Tree := (.leaf
    [o19x4716,o19x3546,o19x3669,o19x4803,o19x3497,o19x4755])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0033 : Tree := (.leaf
    [o19x4911,o19x3546,o19x3669,o19x3992,o19x4755,o19x4791])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0034 : Tree := (.leaf
    [o19x3432,o19x3669,o19x4703,o19x3934,o19x3977,o19x4707,o19x3439])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0035 : Tree := (.split [o19x3813, o19x4753, o19x3976,
    o19x4910, o19x3979] q19x6f2_part_0031 q19x6f2_part_0032 q19x6f2_part_0033 q19x6f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0036 : Tree := (.leaf [o19x4714, o19x4699, o19x4705,
    o19x4908])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0037 : Tree := (.leaf [o19x4753,o19x4705])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0038 : Tree := (.leaf [o19x4753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0039 : Tree := (.leaf
    [o19x4714,o19x3976,o19x4699,o19x4705,o19x4908])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0040 : Tree := (.split [o19x3813, o19x3432, o19x3819,
    o19x4703, o19x3934, o19x3977, o19x4707, o19x3437,
   o19x3979] q19x6f2_part_0036 q19x6f2_part_0037 q19x6f2_part_0038 q19x6f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0041 : Tree := (.split [o19x4724, o19x3401, o19x3467,
    o19x3364, o19x4678, o19x4700, o19x4815, o19x4909,
   o19x4704, o19x4825, o19x3706, o19x4680, o19x3478, o19x4682, o19x4906, o19x4749, o19x4818,
   o19x4691, o19x4692, o19x3486, o19x3398, o19x3719] q19x6f2_part_0025 q19x6f2_part_0030
    q19x6f2_part_0035 q19x6f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0042 : Tree := (.leaf [o19x4714, o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0043 : Tree := (.leaf [o19x3968])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0044 : Tree := (.leaf [o19x4714,o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0045 : Tree := (.leaf [o19x4714,o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0046 : Tree := (.split [o19x3401,
   o19x4915, o19x3706, o19x3934, o19x4707, o19x4818, o19x3970] q19x6f2_part_0042 q19x6f2_part_0043
    q19x6f2_part_0044 q19x6f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0047 : Tree := (.leaf [o19x3934,o19x4818])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0048 : Tree := (.leaf [o19x4205,o19x4818,o19x4791])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0049 : Tree := (.leaf [o19x3934])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0050 : Tree := (.leaf [o19x3934,o19x4818,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0051 : Tree := (.split [o19x3401,o19x3669,o19x4916,o19x3992]
    q19x6f2_part_0047 q19x6f2_part_0048 q19x6f2_part_0049 q19x6f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0052 : Tree := (.leaf [o19x3401, o19x3968])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0053 : Tree := (.leaf [o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0054 : Tree := (.leaf [o19x3791])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0055 : Tree := (.leaf [o19x4714])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0056 : Tree := (.split [o19x4881, o19x4915, o19x3669,
    o19x4916, o19x3992, o19x3937, o19x3934, o19x4046,
   o19x3970, o19x3995] q19x6f2_part_0052 q19x6f2_part_0053 q19x6f2_part_0054 q19x6f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0057 : Tree := (.leaf [o19x4714,o19x3401,o19x4715])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0058 : Tree := (.split [o19x4724, o19x3813, o19x3467,
    o19x4753, o19x3364, o19x4911, o19x3976, o19x3878,
   o19x3819, o19x4884, o19x4825, o19x3985, o19x4886, o19x4167, o19x3977, o19x3883, o19x4749,
   o19x3449, o19x4912, o19x4913, o19x4914, o19x3391, o19x3979, o19x3439] q19x6f2_part_0046
    q19x6f2_part_0051 q19x6f2_part_0056 q19x6f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0059 : Tree := (.leaf [o19x4919])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0060 : Tree := (.leaf [o19x4688])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0061 : Tree := (.leaf [o19x4836,o19x4919])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0062 : Tree := (.leaf [o19x4919])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0063 : Tree := (.split [o19x3364, o19x4776, o19x3368,
   o19x4705, o19x4684, o19x3384, o19x4687, o19x3927] q19x6f2_part_0059 q19x6f2_part_0060
    q19x6f2_part_0061 q19x6f2_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0064 : Tree := (.leaf [o19x3467,
   o19x3964, o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0065 : Tree := (.leaf [o19x4724,o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0066 : Tree := (.leaf [o19x4724,o19x3467])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0067 : Tree := (.leaf [o19x3927])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0068 : Tree := (.split [o19x3364, o19x4776, o19x4836,
    o19x3368, o19x4684, o19x4687, o19x4920] q19x6f2_part_0064 q19x6f2_part_0065 q19x6f2_part_0066
    q19x6f2_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0069 : Tree := (.leaf [o19x3368, o19x4919, o19x4684,
   o19x4687])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0070 : Tree := (.leaf [o19x4724,o19x4921])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0071 : Tree := (.leaf [o19x4724,o19x4921])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0072 : Tree := (.leaf [o19x3368,o19x4919,o19x4710])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0073 : Tree := (.split [o19x4776, o19x4836, o19x4005,
    o19x4920, o19x3927] q19x6f2_part_0069 q19x6f2_part_0070 q19x6f2_part_0071 q19x6f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0074 : Tree := (.leaf [o19x4705, o19x4775, o19x4687,
   o19x4922])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0075 : Tree := (.leaf [o19x4776,o19x4836,o19x4705,o19x4687])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0076 : Tree := (.leaf [o19x4836,o19x4922,o19x4923])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0077 : Tree := (.leaf [o19x4775,o19x4922,o19x4923])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0078 : Tree := (.split [o19x3368, o19x4919, o19x4005,
    o19x4684, o19x3927] q19x6f2_part_0074 q19x6f2_part_0075 q19x6f2_part_0076 q19x6f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0079 : Tree := (.split [o19x4714, o19x3401, o19x4715,
    o19x4753, o19x3365, o19x3432, o19x3972, o19x3976,
   o19x3878, o19x3819, o19x3537, o19x4703, o19x3414, o19x3968, o19x3706, o19x4917, o19x3971,
   o19x4048, o19x4712, o19x4692, o19x3439, o19x4918] q19x6f2_part_0063 q19x6f2_part_0068
    q19x6f2_part_0073 q19x6f2_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0080 : Tree := (.split [o19x4696, o19x4697, o19x4675,
    o19x4754, o19x4676, o19x3543, o19x3434,
    o19x3409, o19x3518, o19x4679, o19x4893, o19x4894, o19x4895, o19x4750, o19x4896, o19x3699,
    o19x3419, o19x4897, o19x3684, o19x3436, o19x3712, o19x4898, o19x4722, o19x4709, o19x3673,
    o19x4899, o19x3960, o19x4900, o19x4901, o19x4723, o19x4826, o19x4711, o19x4902, o19x4903,
    o19x4904, o19x3962, o19x4833, o19x4905] q19x6f2_part_0020 q19x6f2_part_0041 q19x6f2_part_0058
    q19x6f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0081 : Tree := (.leaf [o19x3365, o19x4678])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0083 : Tree := (.leaf [o19x3976,o19x3992,o19x4884])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0084 : Tree := (.leaf [o19x3976,o19x4678,o19x4884])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0085 : Tree := (.split [o19x4803, o19x4815, o19x4786,
    o19x3497, o19x4679, o19x4893,
   o19x4680, o19x3460, o19x4826, o19x4931] q19x6f2_part_0081 q19x6f2_part_0082 q19x6f2_part_0083
    q19x6f2_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0086 : Tree := (.leaf [o19x4786,o19x4773,o19x4826])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0087 : Tree := (.leaf [o19x3648,o19x3976,o19x4884,o19x4773])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0088 : Tree := (.leaf [o19x3648,o19x3976,o19x4884,o19x4773])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0089 : Tree := (.leaf [o19x3976,o19x4884,o19x4826])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0090 : Tree := (.split
    [o19x3676,o19x4803,o19x4815,o19x3497,o19x4027] q19x6f2_part_0086 q19x6f2_part_0087
    q19x6f2_part_0088 q19x6f2_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0092 : Tree := (.leaf [o19x3648,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0093 : Tree := (.leaf [o19x3716,o19x4932,o19x3717])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0094 : Tree := (.leaf [o19x4932])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0095 : Tree := (.split
    [o19x3676,o19x3976,o19x4803,o19x4884,o19x3497,o19x3640,o19x4826,o19x4027] q19x6f2_part_0091
    q19x6f2_part_0092 q19x6f2_part_0093 q19x6f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0096 : Tree := (.leaf [o19x4803, o19x3497, o19x3979])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0097 : Tree := (.leaf [o19x4803,o19x3497])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0098 : Tree := (.leaf [o19x4803,o19x3497,o19x3979])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0099 : Tree := (.leaf [o19x3878,o19x3497,o19x3979])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0100 : Tree := (.split [o19x3976, o19x3992, o19x4884,
    o19x4815, o19x4679, o19x4893, o19x4680, o19x3460,
   o19x4826] q19x6f2_part_0096 q19x6f2_part_0097 q19x6f2_part_0098 q19x6f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0101 : Tree := (.split [o19x3401,
   o19x4716, o19x4696, o19x4754, o19x4676, o19x3546, o19x3434, o19x4822, o19x4700, o19x4755,
   o19x4823, o19x3378, o19x4749, o19x4928, o19x3419, o19x4818, o19x3960, o19x4711, o19x4838,
   o19x4929, o19x4930] q19x6f2_part_0085 q19x6f2_part_0090 q19x6f2_part_0095 q19x6f2_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0103 : Tree := (.leaf
    [o19x3671,o19x4842,o19x3697,o19x4834,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0104 : Tree := (.leaf
    [o19x3671,o19x4842,o19x3697,o19x4834,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0105 : Tree := (.leaf [o19x3434,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0106 : Tree := (.split [o19x4716,
   o19x3976, o19x4773, o19x4935] q19x6f2_part_0102 q19x6f2_part_0103 q19x6f2_part_0104
    q19x6f2_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0111 : Tree := (.split [o19x4716, o19x3671, o19x4842,
    o19x3697, o19x4778, o19x4834, o19x3716, o19x4935,
   o19x4806] q19x6f2_part_0107 q19x6f2_part_0108 q19x6f2_part_0109 q19x6f2_part_0110)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0112 : Tree := (.leaf [o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0113 : Tree := (.leaf [o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0115 : Tree := (.leaf [o19x4720])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0116 : Tree := (.split [o19x3976, o19x3671, o19x4842,
    o19x3697, o19x4936, o19x4834, o19x3716, o19x4806] q19x6f2_part_0112 q19x6f2_part_0113
    q19x6f2_part_0114 q19x6f2_part_0115)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0118 : Tree := (.leaf [o19x3671,o19x4842,o19x4834])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0119 : Tree := (.leaf [o19x3671,o19x4842,o19x4834])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0121 : Tree := (.split
    [o19x4716,o19x3976,o19x3434,o19x3716,o19x4806] q19x6f2_part_0117 q19x6f2_part_0118
    q19x6f2_part_0119 q19x6f2_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0122 : Tree := (.split [o19x3401, o19x3676, o19x3513,
    o19x3648, o19x4719, o19x3678, o19x4803, o19x3715,
   o19x4800, o19x3992, o19x3507, o19x4835, o19x4933, o19x3497, o19x4934, o19x4906, o19x3640,
   o19x3629, o19x4790, o19x4791, o19x4900, o19x4711, o19x4838, o19x4027] q19x6f2_part_0106
    q19x6f2_part_0111 q19x6f2_part_0116 q19x6f2_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0123 : Tree := (.leaf [o19x3401, o19x4716, o19x4754,
    o19x3497, o19x4888, o19x3640])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0124 : Tree := (.leaf
    [o19x3401,o19x4720,o19x3507,o19x4939,o19x3671,o19x3497,o19x3640,o19x4790])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0125 : Tree := (.leaf [o19x3754,o19x3791,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0126 : Tree := (.leaf
    [o19x3754,o19x3791,o19x4754,o19x4790,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0127 : Tree := (.split [o19x3648, o19x4719, o19x4021,
    o19x4842, o19x4834,
   o19x4711, o19x4728] q19x6f2_part_0123 q19x6f2_part_0124 q19x6f2_part_0125 q19x6f2_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0128 : Tree := (.leaf [o19x3507,o19x4790])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0129 : Tree := (.leaf [o19x3507,o19x4790])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0132 : Tree := (.split
    [o19x3754,o19x3791,o19x3363,o19x3648,o19x4719] q19x6f2_part_0128 q19x6f2_part_0129
    q19x6f2_part_0130 q19x6f2_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0133 : Tree := (.leaf [o19x4728])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0135 : Tree := (.leaf [o19x3829,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0136 : Tree := (.leaf [o19x4941,o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0137 : Tree := (.split
    [o19x3754,o19x3791,o19x3648,o19x4188,o19x3839] q19x6f2_part_0133 q19x6f2_part_0134
    q19x6f2_part_0135 q19x6f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0138 : Tree := (.leaf [o19x3648,
   o19x4941, o19x3391])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0139 : Tree := (.leaf [o19x3648,o19x3391])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0140 : Tree := (.leaf [o19x3648,o19x4941])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0141 : Tree := (.leaf [o19x4941,o19x3391])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0142 : Tree := (.split [o19x3754, o19x3791, o19x4046,
    o19x3839, o19x3979, o19x4728, o19x4940] q19x6f2_part_0138 q19x6f2_part_0139 q19x6f2_part_0140
    q19x6f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0143 : Tree := (.split [o19x3676, o19x4783, o19x4676,
    o19x3976, o19x4803, o19x3715, o19x3434, o19x4800,
   o19x3992, o19x4884, o19x4792, o19x4937, o19x3708, o19x4704, o19x4938, o19x4936, o19x3883,
   o19x4859, o19x4189, o19x3716, o19x3629, o19x4791, o19x3588, o19x3994, o19x4839, o19x4027,
   o19x4806, o19x4932, o19x3717] q19x6f2_part_0127 q19x6f2_part_0132 q19x6f2_part_0137
    q19x6f2_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0144 : Tree := (.leaf [o19x3813,
   o19x4818, o19x4897, o19x4912])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0145 : Tree := (.leaf
    [o19x4716,o19x4944,o19x4803,o19x4818,o19x3460,o19x4945])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0146 : Tree := (.leaf
    [o19x3813,o19x4944,o19x4803,o19x4939,o19x3414,o19x3970])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0147 : Tree := (.leaf [o19x3813,o19x4911,o19x4944,o19x3414])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0148 : Tree := (.split [o19x3401,
   o19x4696, o19x3878, o19x3409, o19x3819, o19x4700, o19x4943, o19x4205, o19x4823, o19x4679,
   o19x4893, o19x3378, o19x4682, o19x4906, o19x4749, o19x4723, o19x4711] q19x6f2_part_0144
    q19x6f2_part_0145 q19x6f2_part_0146 q19x6f2_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0149 : Tree := (.leaf [o19x4716, o19x3960])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0150 : Tree := (.leaf [o19x4716,o19x3640,o19x4806])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0151 : Tree := (.leaf [o19x3754,o19x3791,o19x4939,o19x4790])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0152 : Tree := (.leaf [o19x4716,o19x4939])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0153 : Tree := (.split [o19x3401, o19x3676, o19x4696,
    o19x4944, o19x4803, o19x4800, o19x4682, o19x4906,
   o19x3716, o19x4723, o19x4711, o19x4027, o19x4930] q19x6f2_part_0149 q19x6f2_part_0150
    q19x6f2_part_0151 q19x6f2_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0154 : Tree := (.leaf [o19x3813, o19x3807])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0155 : Tree := (.leaf [o19x4046,o19x3839])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0156 : Tree := (.leaf [o19x3813,o19x4046,o19x3807])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0157 : Tree := (.leaf [o19x3813,o19x4046,o19x3807])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0158 : Tree := (.split [o19x3754, o19x3791, o19x3676,
    o19x4696, o19x4783, o19x4941, o19x4881, o19x4803,
   o19x3819, o19x4939, o19x3414, o19x4946, o19x4679, o19x3588] q19x6f2_part_0154 q19x6f2_part_0155
    q19x6f2_part_0156 q19x6f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0159 : Tree := (.leaf [o19x3401, o19x4823])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0160 : Tree := (.leaf [o19x4823,o19x4749])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0161 : Tree := (.leaf [o19x3754,o19x4839])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0162 : Tree := (.leaf [o19x3403,o19x4046])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0163 : Tree := (.split [o19x3813, o19x4696, o19x4947,
    o19x4941, o19x4911, o19x4944, o19x4881, o19x4803,
   o19x3819, o19x3414, o19x4679, o19x4893, o19x3484] q19x6f2_part_0159 q19x6f2_part_0160
    q19x6f2_part_0161 q19x6f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0164 : Tree := (.split [o19x4754, o19x4676, o19x3976,
    o19x3434, o19x3992, o19x4016, o19x4884, o19x4704,
   o19x4154, o19x4938, o19x4886, o19x4936, o19x4000, o19x3883, o19x4859, o19x4928, o19x4942,
   o19x4791, o19x4826, o19x3994, o19x3391, o19x3979, o19x4932, o19x3439] q19x6f2_part_0148
    q19x6f2_part_0153 q19x6f2_part_0158 q19x6f2_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0165 : Tree := (.split [o19x4724, o19x3467, o19x4753,
    o19x3364, o19x4697, o19x4820, o19x3669, o19x4916,
   o19x4909, o19x3518, o19x4924, o19x3505, o19x3478, o19x3689, o19x4841, o19x4896, o19x3699,
   o19x3389, o19x4910, o19x4902, o19x4827, o19x4913, o19x4925, o19x4926, o19x4914, o19x4832,
   o19x4691, o19x4828, o19x4905, o19x3487, o19x3988, o19x4742, o19x4927] q19x6f2_part_0101
    q19x6f2_part_0122 q19x6f2_part_0143 q19x6f2_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0166 : Tree := (.leaf [o19x3403, o19x3934])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0167 : Tree := (.leaf [o19x4944,o19x4791,o19x4905])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0168 : Tree := (.leaf [o19x4944,o19x4791])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0169 : Tree := (.leaf [o19x3403,o19x3934])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0170 : Tree := (.split [o19x4724, o19x4696, o19x4676,
    o19x4915, o19x4756,
   o19x4893, o19x4913, o19x4956] q19x6f2_part_0166 q19x6f2_part_0167 q19x6f2_part_0168
    q19x6f2_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0171 : Tree := (.leaf [o19x4724,o19x3819,o19x4905])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0172 : Tree := (.leaf [o19x4724,o19x4839])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0173 : Tree := (.leaf [o19x4722])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0174 : Tree := (.leaf [o19x4724,o19x3819])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0175 : Tree := (.split
    [o19x3676,o19x4697,o19x4783,o19x4791,o19x3588] q19x6f2_part_0171 q19x6f2_part_0172
    q19x6f2_part_0173 q19x6f2_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0176 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0177 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0178 : Tree := (.split [o19x3813, o19x4753, o19x4754,
    o19x4941, o19x3433, o19x3976,
   o19x3878, o19x4803, o19x4916, o19x4016, o19x3414, o19x4679, o19x4859, o19x4896, o19x3807,
   o19x4910, o19x3391, o19x3439] q19x6f2_part_0170 q19x6f2_part_0175 q19x6f2_part_0176
    q19x6f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0179 : Tree := (.leaf [o19x4724, o19x3391])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0180 : Tree := (.leaf [o19x4724,o19x3648,o19x3829])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0181 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0182 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0183 : Tree := (.split [o19x4820, o19x4016, o19x4722,
    o19x3389, o19x4791, o19x3588, o19x4959,
   o19x4839] q19x6f2_part_0179 q19x6f2_part_0180 q19x6f2_part_0181 q19x6f2_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0185 : Tree := (.leaf [o19x3816])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0186 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0187 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0188 : Tree := (.split
    [o19x4724,o19x3648,o19x3829,o19x4820,o19x4021,o19x3588] q19x6f2_part_0184 q19x6f2_part_0185
    q19x6f2_part_0186 q19x6f2_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0189 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0190 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0191 : Tree := (.split [o19x3676, o19x4753, o19x4697,
    o19x4783, o19x4941, o19x4957, o19x3433, o19x3976,
   o19x4803, o19x3715, o19x4916, o19x4933, o19x4958, o19x3629, o19x3839, o19x4925, o19x4027,
   o19x3487] q19x6f2_part_0183 q19x6f2_part_0188 q19x6f2_part_0189 q19x6f2_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0192 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0193 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0194 : Tree := (.split [o19x3754, o19x3791, o19x4948,
    o19x4949, o19x4947, o19x4881, o19x4950, o19x3367,
   o19x4882, o19x3669, o19x3434, o19x4939, o19x4804, o19x4938, o19x4946, o19x4951, o19x4936,
   o19x4887, o19x4032, o19x4952, o19x4046, o19x3883, o19x3884, o19x4953, o19x4708, o19x4954,
   o19x4143, o19x4025, o19x4035, o19x3994, o19x3970, o19x4026, o19x4955, o19x3988, o19x4940,
   o19x4036, o19x3991] q19x6f2_part_0178 q19x6f2_part_0191 q19x6f2_part_0192 q19x6f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0195 : Tree := (.leaf [o19x3401, o19x3537, o19x4684])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0196 : Tree := (.leaf [o19x3401,o19x4932])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0197 : Tree := (.leaf [o19x3932,o19x4932,o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0198 : Tree := (.leaf [o19x3751,o19x3401])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0199 : Tree := (.split [o19x4964, o19x4965, o19x4966,
    o19x4816, o19x4744, o19x4922, o19x4923, o19x4833,
   o19x4918] q19x6f2_part_0195 q19x6f2_part_0196 q19x6f2_part_0197 q19x6f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0200 : Tree := (.leaf [o19x3401,
   o19x4676, o19x3537, o19x4923, o19x4918])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0201 : Tree := (.leaf [o19x3401,o19x4921,o19x4676,o19x3367])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0202 : Tree := (.leaf [o19x3812,o19x4921,o19x4676])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0203 : Tree := (.leaf [o19x4816,o19x3805])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0204 : Tree := (.split [o19x4744, o19x4826, o19x4712,
    o19x4932, o19x4967, o19x4833, o19x4905] q19x6f2_part_0200 q19x6f2_part_0201 q19x6f2_part_0202
    q19x6f2_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0205 : Tree := (.leaf [o19x3932,o19x3805,o19x4968])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0206 : Tree := (.leaf [o19x4921,o19x4833])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0207 : Tree := (.leaf [o19x3932,o19x4968])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0208 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0209 : Tree := (.split [o19x3812,o19x4826,o19x4932,o19x4967]
    q19x6f2_part_0205 q19x6f2_part_0206 q19x6f2_part_0207 q19x6f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0210 : Tree := (.leaf
    [o19x3751,o19x4965,o19x3932,o19x4744,o19x4833,o19x3988])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0211 : Tree := (.split [o19x4714, o19x4715,
   o19x4697, o19x3972, o19x3878, o19x4730, o19x3434, o19x4919, o19x3819, o19x4699, o19x4963,
   o19x3968, o19x4679, o19x4893, o19x3673, o19x3484, o19x4690, o19x4904, o19x3927, o19x4692]
    q19x6f2_part_0199 q19x6f2_part_0204 q19x6f2_part_0209 q19x6f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0216 : Tree := (.split [o19x4714, o19x4724, o19x4715,
    o19x4696, o19x4697,
   o19x4676, o19x3484, o19x4833, o19x4905] q19x6f2_part_0212 q19x6f2_part_0213 q19x6f2_part_0214
    q19x6f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0217 : Tree := (.leaf [o19x4714])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0218 : Tree := (.leaf [o19x4803,o19x4956])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0219 : Tree := (.leaf [o19x4803,o19x4956])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0220 : Tree := (.leaf [o19x4714])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0221 : Tree := (.split [o19x4724, o19x3754, o19x3791,
    o19x4696, o19x4676, o19x3669, o19x4756, o19x3434,
   o19x3992, o19x4896, o19x3884, o19x4912] q19x6f2_part_0217 q19x6f2_part_0218 q19x6f2_part_0219
    q19x6f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0222 : Tree := (.leaf [o19x4973, o19x4756, o19x4963])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0223 : Tree := (.leaf [o19x4756,o19x4896])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0224 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0225 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0226 : Tree := (.split [o19x3812, o19x3754, o19x3791,
    o19x4715, o19x4676, o19x3869, o19x4972, o19x4803,
   o19x4036] q19x6f2_part_0222 q19x6f2_part_0223 q19x6f2_part_0224 q19x6f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0227 : Tree := (.leaf [o19x4714, o19x4697])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0228 : Tree := (.leaf [o19x3791,o19x3363,o19x4756])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0229 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0230 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0231 : Tree := (.split [o19x3812, o19x4973, o19x4715,
    o19x4882, o19x4703, o19x4963, o19x3968, o19x4974,
   o19x3484, o19x4690] q19x6f2_part_0227 q19x6f2_part_0228 q19x6f2_part_0229 q19x6f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0232 : Tree := (.split [o19x4921, o19x4881, o19x4821,
    o19x3367, o19x3972, o19x3878, o19x3819, o19x4804,
   o19x3516, o19x4679, o19x4969, o19x4893, o19x4167, o19x4007, o19x4970, o19x3934, o19x4750,
   o19x4887, o19x4054, o19x4055, o19x3883, o19x4897, o19x3684, o19x4826, o19x4904, o19x4971,
   o19x4932, o19x4967, o19x3988] q19x6f2_part_0216 q19x6f2_part_0221 q19x6f2_part_0226
    q19x6f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0233 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0234 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0235 : Tree := (.split [o19x3813, o19x4753, o19x3403,
    o19x4754, o19x4947, o19x4941, o19x4911, o19x4915,
   o19x3543, o19x4836, o19x3850, o19x3976, o19x3984, o19x4757, o19x3490, o19x4758, o19x3414,
   o19x3415, o19x4005, o19x3937, o19x4951, o19x4000, o19x4001, o19x4046, o19x4960, o19x3971,
   o19x3712, o19x4961, o19x3807, o19x4048, o19x4903, o19x3391, o19x3979, o19x3928, o19x4049,
   o19x4962, o19x4039, o19x3439, o19x3811, o19x3517, o19x4148] q19x6f2_part_0211 q19x6f2_part_0232
    q19x6f2_part_0233 q19x6f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x6f2_part_0236 : Tree := (.split [] q19x6f2_part_0080 q19x6f2_part_0165
    q19x6f2_part_0194 q19x6f2_part_0235)

/-- Generated certificate tree. -/
noncomputable def q19x6f2 : Tree := q19x6f2_part_0236
theorem okq19x6f2 : (covered 19 dirs19 (3, 0, 1) (0, 1, 0) (1, 0, 1) q19x6f2 |||
  (sunMask% [
      "c008000000809012z12/2000000000108430843z13/22581400000018011z35/48000000000200",
      "0000000100020023z27/801z204/2414z13/20a00000100000008z17/2z28/8000000000200000",
      "41z22/1z64/414381438z17/70003800000d00000008z11/8002z38/23208441z10/9044000000",
      "1z20/8z119/1z16/400000008z44/804z15/2z124/118z25/4z263/2z294/2z91/1z80/4z70/1z",
      "114/4z22/8z101/8z64/1z172/8z34/4z45/2z237/1z57/4z116/220044008z11/2z88/1z28/18",
      "0848082412e0000044z13/40004z124/104000000001z21/81040188z18/48z114/2020004z63/",
      "1z26/4z20/4z28/860800000040000000104040000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
