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


/-- Subdivision tree `q19x6f3` for the tripleq19x6face3 case. -/
noncomputable def q19x6f3_part_0000 : Tree := (.leaf [o19x3568, o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0001 : Tree := (.leaf [o19x3409,o19x4694])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0002 : Tree := (.leaf [o19x4863,o19x4694])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0003 : Tree := (.leaf [o19x4981,o19x3409])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0004 : Tree := (.split [o19x3751, o19x4732, o19x3891,
    o19x4675, o19x4980, o19x4703, o19x4865] q19x6f3_part_0000 q19x6f3_part_0001 q19x6f3_part_0002
    q19x6f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0005 : Tree := (.leaf [o19x3891,o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0006 : Tree := (.leaf [o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0008 : Tree := (.leaf [o19x3891,o19x4675])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0009 : Tree := (.split
    [o19x3751,o19x3622,o19x4732,o19x4703,o19x4766,o19x4774] q19x6f3_part_0005 q19x6f3_part_0006
    q19x6f3_part_0007 q19x6f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0010 : Tree := (.leaf [o19x4703])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0011 : Tree := (.leaf [o19x4703])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0012 : Tree := (.leaf [o19x4982,o19x4703])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0013 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0014 : Tree := (.split [o19x3751,o19x3622,o19x4732,o19x3891]
    q19x6f3_part_0010 q19x6f3_part_0011 q19x6f3_part_0012 q19x6f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0015 : Tree := (.leaf [o19x3658, o19x4766])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0016 : Tree := (.leaf [o19x4732])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0017 : Tree := (.leaf [o19x3658,o19x4766])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0018 : Tree := (.leaf [o19x3658,o19x4766])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0019 : Tree := (.split [o19x3751, o19x3891, o19x4980,
    o19x4981, o19x4703, o19x4983, o19x4865, o19x4863] q19x6f3_part_0015 q19x6f3_part_0016
    q19x6f3_part_0017 q19x6f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0020 : Tree := (.split [o19x4736, o19x4738, o19x3792,
    o19x4718,
    o19x3453, o19x4781, o19x4678, o19x4751, o19x4815, o19x4702, o19x3537, o19x3474, o19x4861,
    o19x3500, o19x3497, o19x3435, o19x4727, o19x4787, o19x3985, o19x4076, o19x4077, o19x3523,
    o19x4856, o19x3605, o19x3384, o19x4979, o19x3530, o19x4922, o19x3515, o19x4768, o19x4745,
    o19x4747, o19x3727, o19x4695, o19x3728, o19x3535] q19x6f3_part_0004 q19x6f3_part_0009
    q19x6f3_part_0014 q19x6f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0021 : Tree := (.leaf [o19x3792, o19x3365, o19x3571,
    o19x4703, o19x3435, o19x4077])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0022 : Tree := (.leaf [o19x3568,o19x3365,o19x3571])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0023 : Tree := (.leaf [o19x4985,o19x3792])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0024 : Tree := (.leaf
    [o19x4985,o19x3792,o19x4980,o19x4703,o19x3435])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0025 : Tree := (.split [o19x4718, o19x3453, o19x4700,
   o19x3474, o19x3985, o19x4076, o19x4856, o19x4979, o19x4922, o19x4984, o19x4768, o19x4745]
    q19x6f3_part_0021 q19x6f3_part_0022 q19x6f3_part_0023 q19x6f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0026 : Tree := (.leaf [o19x3365, o19x3453])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0027 : Tree := (.leaf [o19x3365,o19x4785,o19x4809,o19x4811])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0028 : Tree := (.leaf [o19x4785,o19x4809,o19x4811])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0029 : Tree := (.leaf [o19x4985,o19x3365,o19x4856])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0030 : Tree := (.split [o19x3568, o19x3658, o19x4718,
    o19x3569, o19x3571, o19x4700, o19x3370, o19x4733,
   o19x4768] q19x6f3_part_0026 q19x6f3_part_0027 q19x6f3_part_0028 q19x6f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0031 : Tree := (.leaf [o19x3792, o19x4700, o19x3474,
   o19x4922, o19x4984])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0032 : Tree := (.leaf
    [o19x3568,o19x4785,o19x3569,o19x4809,o19x4700,o19x4811])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0033 : Tree := (.leaf
    [o19x3792,o19x4785,o19x4798,o19x4809,o19x4811,o19x4186])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0034 : Tree := (.leaf
    [o19x3792,o19x4785,o19x3474,o19x4076,o19x4849,o19x4922,o19x4745])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0035 : Tree := (.split [o19x3658, o19x4985, o19x4982,
    o19x4082, o19x4986] q19x6f3_part_0031 q19x6f3_part_0032 q19x6f3_part_0033 q19x6f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0036 : Tree := (.leaf [o19x3751, o19x3435, o19x3985,
    o19x4979])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0037 : Tree := (.leaf [o19x3658,o19x3985])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0038 : Tree := (.leaf [o19x3658])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0039 : Tree := (.leaf
    [o19x3751,o19x4982,o19x3435,o19x3985,o19x4979])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0040 : Tree := (.split [o19x4985, o19x3792, o19x4980,
    o19x3474, o19x4076, o19x4856, o19x4986, o19x4922,
   o19x4745] q19x6f3_part_0036 q19x6f3_part_0037 q19x6f3_part_0038 q19x6f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0041 : Tree := (.split [o19x3622, o19x4736, o19x3623,
    o19x4738, o19x3368, o19x4701, o19x3496, o19x3500,
   o19x3497, o19x3416, o19x4787, o19x4766, o19x3605, o19x4862, o19x4774, o19x3530, o19x4748,
   o19x4686, o19x3426, o19x3515, o19x4812, o19x3533] q19x6f3_part_0025 q19x6f3_part_0030
    q19x6f3_part_0035 q19x6f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0042 : Tree := (.leaf [o19x3751, o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0043 : Tree := (.leaf [o19x4989])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0044 : Tree := (.leaf [o19x3751,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0045 : Tree := (.leaf [o19x3751,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0046 : Tree := (.split [o19x4736,
   o19x4095, o19x4787, o19x4865, o19x4922, o19x4745, o19x3533] q19x6f3_part_0042 q19x6f3_part_0043
    q19x6f3_part_0044 q19x6f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0047 : Tree := (.leaf [o19x4922,o19x3533])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0048 : Tree := (.leaf [o19x4990,o19x4186,o19x3533])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0049 : Tree := (.leaf [o19x4186])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0050 : Tree := (.leaf [o19x4865,o19x4922,o19x3533])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0051 : Tree := (.split [o19x4736,o19x4785,o19x3858,o19x4798]
    q19x6f3_part_0047 q19x6f3_part_0048 q19x6f3_part_0049 q19x6f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0052 : Tree := (.leaf [o19x4736, o19x4989])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0053 : Tree := (.leaf [o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0054 : Tree := (.leaf [o19x4994])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0055 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0056 : Tree := (.split [o19x3858, o19x4798, o19x3760,
    o19x4095, o19x4991, o19x4865, o19x4992, o19x4922,
   o19x4993] q19x6f3_part_0052 q19x6f3_part_0053 q19x6f3_part_0054 q19x6f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0057 : Tree := (.leaf [o19x3751,o19x4736,o19x3891])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0058 : Tree := (.split [o19x3622, o19x3623, o19x4738,
    o19x3658, o19x4985, o19x3792, o19x4982, o19x4870,
   o19x4980, o19x4701, o19x3764, o19x3766, o19x4705, o19x4079, o19x4987, o19x4078, o19x4084,
   o19x4844, o19x4986, o19x4849, o19x4988, o19x4984, o19x4812, o19x4878] q19x6f3_part_0046
    q19x6f3_part_0051 q19x6f3_part_0056 q19x6f3_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0059 : Tree := (.leaf [o19x3916])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0060 : Tree := (.leaf [o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0061 : Tree := (.leaf [o19x3916,o19x3646])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0062 : Tree := (.leaf [o19x3916])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0063 : Tree := (.split [o19x4738, o19x3470, o19x4678,
   o19x3985, o19x3523, o19x4863, o19x4695, o19x3728] q19x6f3_part_0059 q19x6f3_part_0060
    q19x6f3_part_0061 q19x6f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0064 : Tree := (.leaf [o19x4732,
   o19x4751, o19x4863])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0065 : Tree := (.leaf [o19x3622,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0066 : Tree := (.leaf [o19x3622,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0067 : Tree := (.leaf [o19x4863])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0068 : Tree := (.split [o19x4738, o19x3470, o19x3646,
    o19x4678, o19x3523, o19x3709, o19x3728] q19x6f3_part_0064 q19x6f3_part_0065 q19x6f3_part_0066
    q19x6f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0069 : Tree := (.leaf [o19x3916, o19x4678, o19x3523,
   o19x3728])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0070 : Tree := (.leaf [o19x3622,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0071 : Tree := (.leaf [o19x3622,o19x3623])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0072 : Tree := (.leaf [o19x3916,o19x4678,o19x3523])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0073 : Tree := (.split [o19x3470, o19x3646, o19x4997,
    o19x3709, o19x4863] q19x6f3_part_0069 q19x6f3_part_0070 q19x6f3_part_0071 q19x6f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0074 : Tree := (.leaf [o19x3985, o19x3417, o19x3934,
   o19x3592])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0075 : Tree := (.leaf [o19x3470,o19x3646,o19x3985,o19x3728])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0076 : Tree := (.leaf [o19x3646,o19x3417,o19x3934])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0077 : Tree := (.leaf [o19x3417,o19x3934,o19x3592])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0078 : Tree := (.split [o19x3916, o19x4678, o19x4997,
    o19x3523, o19x4863] q19x6f3_part_0074 q19x6f3_part_0075 q19x6f3_part_0076 q19x6f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0079 : Tree := (.split [o19x3751, o19x4736, o19x3891,
    o19x3658, o19x3792, o19x4718, o19x4982, o19x4870,
   o19x4980, o19x4981, o19x4989, o19x4702, o19x3474, o19x4861, o19x4787, o19x3804, o19x4076,
   o19x4995, o19x3605, o19x4849, o19x3901, o19x4996] q19x6f3_part_0063 q19x6f3_part_0068
    q19x6f3_part_0073 q19x6f3_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0080 : Tree := (.split [o19x3681, o19x3402, o19x3738,
    o19x3624, o19x3468, o19x4814, o19x4717,
    o19x4866, o19x4810, o19x3519, o19x3521, o19x3579, o19x3740, o19x3655, o19x3848, o19x3871,
    o19x4072, o19x4706, o19x3645, o19x3746, o19x3626, o19x4975, o19x4153, o19x4176, o19x3745,
    o19x4094, o19x4846, o19x4976, o19x4746, o19x3743, o19x4802, o19x4977, o19x4074, o19x4075,
    o19x4770, o19x4850, o19x4978, o19x4124] q19x6f3_part_0020 q19x6f3_part_0041 q19x6f3_part_0058
    q19x6f3_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0081 : Tree := (.leaf [o19x4718, o19x3368])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0083 : Tree := (.leaf [o19x4982,o19x4798,o19x3764])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0084 : Tree := (.leaf [o19x4982,o19x3368,o19x3764])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0085 : Tree := (.split [o19x3569, o19x4700, o19x3555,
    o19x3416, o19x3519, o19x4766,
   o19x3521, o19x3740, o19x4733, o19x4130] q19x6f3_part_0081 q19x6f3_part_0082 q19x6f3_part_0083
    q19x6f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0086 : Tree := (.leaf [o19x3573,o19x3555,o19x3740])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0087 : Tree := (.leaf [o19x4783,o19x4982,o19x3573,o19x3555])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0088 : Tree := (.leaf [o19x4783,o19x4982,o19x3573,o19x3764])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0089 : Tree := (.leaf [o19x4982,o19x3555,o19x3740])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0090 : Tree := (.split
    [o19x4782,o19x3569,o19x4700,o19x3416,o19x4796] q19x6f3_part_0086 q19x6f3_part_0087
    q19x6f3_part_0088 q19x6f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0092 : Tree := (.leaf [o19x4783,o19x4795])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0093 : Tree := (.leaf [o19x4795,o19x5003,o19x5004])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0094 : Tree := (.leaf [o19x5003])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0095 : Tree := (.split
    [o19x4782,o19x3569,o19x4982,o19x4700,o19x3764,o19x3740,o19x4796,o19x4801] q19x6f3_part_0091
    q19x6f3_part_0092 q19x6f3_part_0093 q19x6f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0096 : Tree := (.leaf [o19x3569, o19x4700, o19x4986])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0097 : Tree := (.leaf [o19x3569,o19x4700])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0098 : Tree := (.leaf [o19x3569,o19x4700,o19x4986])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0099 : Tree := (.leaf [o19x4870,o19x4700,o19x4986])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0100 : Tree := (.split [o19x4982, o19x4798, o19x3416,
    o19x3764, o19x3519, o19x4766, o19x3521, o19x3740,
   o19x4733] q19x6f3_part_0096 q19x6f3_part_0097 q19x6f3_part_0098 q19x6f3_part_0099)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0101 : Tree := (.split [o19x4736,
   o19x3568, o19x3681, o19x3738, o19x3468, o19x4814, o19x4809, o19x3633, o19x3497, o19x4149,
   o19x4811, o19x3579, o19x3654, o19x4706, o19x4230, o19x5001, o19x4768, o19x4812, o19x5002,
   o19x4746, o19x3533] q19x6f3_part_0085 q19x6f3_part_0090 q19x6f3_part_0095 q19x6f3_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0103 : Tree := (.leaf
    [o19x4792,o19x4795,o19x3660,o19x4208,o19x4793])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0104 : Tree := (.leaf
    [o19x4792,o19x4795,o19x3660,o19x4208,o19x4793])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0105 : Tree := (.leaf [o19x4814,o19x4795])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0106 : Tree := (.split [o19x3568, o19x4982, o19x3573,
    o19x3741] q19x6f3_part_0102 q19x6f3_part_0103 q19x6f3_part_0104 q19x6f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0111 : Tree := (.split
    [o19x3568,o19x4792,o19x4795,o19x3741,o19x3674,o19x3660,o19x4208,o19x4793] q19x6f3_part_0107
    q19x6f3_part_0108 q19x6f3_part_0109 q19x6f3_part_0110)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0112 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0113 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0115 : Tree := (.leaf [o19x3571])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0116 : Tree := (.split [o19x4982, o19x4792, o19x4795,
    o19x3674, o19x3660, o19x4208, o19x4793, o19x4100] q19x6f3_part_0112 q19x6f3_part_0113
    q19x6f3_part_0114 q19x6f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0118 : Tree := (.leaf [o19x4792,o19x3660,o19x4208])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0119 : Tree := (.leaf [o19x4792,o19x3660,o19x4208])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0121 : Tree := (.split
    [o19x3568,o19x4982,o19x4814,o19x4795,o19x3674] q19x6f3_part_0117 q19x6f3_part_0118
    q19x6f3_part_0119 q19x6f3_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0122 : Tree := (.split [o19x4736, o19x4782, o19x4783,
    o19x4771, o19x3366, o19x4784, o19x3569, o19x4794,
   o19x3665, o19x4798, o19x4700, o19x3672, o19x4087, o19x4765, o19x3579, o19x3654, o19x4837,
   o19x4186, o19x4072, o19x4817, o19x4778, o19x4796, o19x5005, o19x4801, o19x4088] q19x6f3_part_0106
    q19x6f3_part_0111 q19x6f3_part_0116 q19x6f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0123 : Tree := (.leaf [o19x4736, o19x3568, o19x3681,
    o19x4700, o19x4801, o19x4098])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0124 : Tree := (.leaf
    [o19x4736,o19x3571,o19x4700,o19x4792,o19x4765,o19x3921,o19x4837,o19x4801])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0125 : Tree := (.leaf [o19x4994,o19x5008,o19x5009])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0126 : Tree := (.leaf
    [o19x4994,o19x5008,o19x3681,o19x4837,o19x5009])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0127 : Tree := (.split [o19x4783, o19x3366, o19x4829,
    o19x3579, o19x3525,
   o19x3660, o19x4208] q19x6f3_part_0123 q19x6f3_part_0124 q19x6f3_part_0125 q19x6f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0128 : Tree := (.leaf [o19x4765,o19x4837])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0129 : Tree := (.leaf [o19x4765,o19x4837])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0132 : Tree := (.split
    [o19x4994,o19x5008,o19x4735,o19x4783,o19x3366] q19x6f3_part_0128 q19x6f3_part_0129
    q19x6f3_part_0130 q19x6f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0133 : Tree := (.leaf [o19x3525])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0135 : Tree := (.leaf [o19x5010,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0136 : Tree := (.leaf [o19x3826,o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0137 : Tree := (.split
    [o19x4994,o19x5008,o19x4783,o19x5009,o19x3628] q19x6f3_part_0133 q19x6f3_part_0134
    q19x6f3_part_0135 q19x6f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0138 : Tree := (.leaf [o19x4783,
   o19x3826, o19x4844])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0139 : Tree := (.leaf [o19x4783,o19x4844])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0140 : Tree := (.leaf [o19x4783,o19x3826])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0141 : Tree := (.leaf [o19x3826,o19x4844])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0142 : Tree := (.split [o19x4994, o19x5008, o19x5009,
    o19x4986, o19x3525, o19x3852, o19x4993] q19x6f3_part_0138 q19x6f3_part_0139 q19x6f3_part_0140
    q19x6f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0143 : Tree := (.split [o19x4782, o19x3648, o19x3468,
    o19x3569, o19x4982, o19x4794, o19x4814, o19x3665,
   o19x4798, o19x3919, o19x3671, o19x5006, o19x3500, o19x3764, o19x4096, o19x4186, o19x4817,
   o19x4778, o19x4795, o19x4188, o19x4796, o19x5007, o19x5003, o19x3674, o19x5004, o19x4100,
   o19x3512, o19x4878, o19x4741] q19x6f3_part_0127 q19x6f3_part_0132 q19x6f3_part_0137
    q19x6f3_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0144 : Tree := (.leaf [o19x4985,
   o19x4079, o19x4976, o19x3533])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0145 : Tree := (.leaf
    [o19x3568,o19x3569,o19x3720,o19x4733,o19x3479,o19x3533])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0146 : Tree := (.leaf
    [o19x4985,o19x3569,o19x3720,o19x4861,o19x3921,o19x4865])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0147 : Tree := (.leaf [o19x4985,o19x3792,o19x3720,o19x4861])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0148 : Tree := (.split [o19x4736,
   o19x3738, o19x4870, o19x4717, o19x4980, o19x3637, o19x3497, o19x4149, o19x4990, o19x3519,
   o19x3521, o19x3579, o19x3848, o19x4706, o19x3426, o19x4768, o19x4812] q19x6f3_part_0144
    q19x6f3_part_0145 q19x6f3_part_0146 q19x6f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0149 : Tree := (.leaf [o19x3568, o19x4706])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0150 : Tree := (.leaf [o19x3568,o19x3674,o19x4801])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0151 : Tree := (.leaf [o19x4994,o19x5008,o19x3921,o19x4837])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0152 : Tree := (.leaf [o19x3568,o19x3921])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0153 : Tree := (.split [o19x4736, o19x4782, o19x3738,
    o19x3569, o19x3665, o19x3720, o19x3579, o19x3848,
   o19x4817, o19x4795, o19x4796, o19x5001, o19x3426] q19x6f3_part_0149 q19x6f3_part_0150
    q19x6f3_part_0151 q19x6f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0154 : Tree := (.leaf [o19x4985, o19x5014])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0155 : Tree := (.leaf [o19x5009,o19x4993])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0156 : Tree := (.leaf [o19x4985,o19x5014,o19x5009])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0157 : Tree := (.leaf [o19x4985,o19x5014,o19x4993])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0158 : Tree := (.split [o19x4994, o19x5008, o19x4782,
    o19x3648, o19x3738, o19x3826, o19x3569, o19x4980,
   o19x3760, o19x4861, o19x3921, o19x3519, o19x3861, o19x4817] q19x6f3_part_0154 q19x6f3_part_0155
    q19x6f3_part_0156 q19x6f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0159 : Tree := (.leaf [o19x4736, o19x4149])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0160 : Tree := (.leaf [o19x4149,o19x4812])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0161 : Tree := (.leaf [o19x5008,o19x4188])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0162 : Tree := (.leaf [o19x5015,o19x4993])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0163 : Tree := (.split [o19x4985, o19x3738, o19x3826,
    o19x3792, o19x3857, o19x3569, o19x4980, o19x3720,
   o19x3760, o19x4861, o19x3519, o19x3521, o19x4857] q19x6f3_part_0159 q19x6f3_part_0160
    q19x6f3_part_0161 q19x6f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0164 : Tree := (.split [o19x3681, o19x3468, o19x4982,
    o19x4814, o19x4798, o19x5011, o19x3500, o19x5012,
   o19x3764, o19x3766, o19x4096, o19x3740, o19x4186, o19x5007, o19x4844, o19x5003, o19x4986,
   o19x4849, o19x5013, o19x4100, o19x5002, o19x4089, o19x4878, o19x4741] q19x6f3_part_0148
    q19x6f3_part_0153 q19x6f3_part_0158 q19x6f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0165 : Tree := (.split [o19x3622, o19x3623, o19x4738,
    o19x3658, o19x3624, o19x4785, o19x3858, o19x3651,
   o19x3918, o19x4810, o19x3496, o19x4813, o19x3655, o19x4843, o19x4082, o19x4078, o19x4084,
   o19x3873, o19x3584, o19x4217, o19x3627, o19x3530, o19x4226, o19x3481, o19x4153, o19x4998,
   o19x4999, o19x5000, o19x4797, o19x4106, o19x4740, o19x4846, o19x3743] q19x6f3_part_0101
    q19x6f3_part_0122 q19x6f3_part_0143 q19x6f3_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0166 : Tree := (.leaf [o19x5015, o19x4186])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0167 : Tree := (.leaf [o19x3720,o19x4186,o19x4153])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0168 : Tree := (.leaf [o19x3720,o19x4186])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0169 : Tree := (.leaf [o19x5015,o19x4922])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0170 : Tree := (.split [o19x3622, o19x3738, o19x3468,
    o19x3664, o19x4095,
   o19x3521, o19x5024, o19x4078] q19x6f3_part_0166 q19x6f3_part_0167 q19x6f3_part_0168
    q19x6f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0171 : Tree := (.leaf [o19x3622,o19x4980,o19x4153])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0172 : Tree := (.leaf [o19x3622,o19x4188])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0173 : Tree := (.leaf [o19x4075])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0174 : Tree := (.leaf [o19x3622,o19x4980])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0175 : Tree := (.split
    [o19x4782,o19x3648,o19x3624,o19x4186,o19x4817] q19x6f3_part_0171 q19x6f3_part_0172
    q19x6f3_part_0173 q19x6f3_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0176 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0177 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0178 : Tree := (.split [o19x3658, o19x4985, o19x3681,
    o19x3826, o19x3569, o19x4982,
   o19x4870, o19x3858, o19x4851, o19x4861, o19x5012, o19x3519, o19x4082, o19x5014, o19x4844,
   o19x4849, o19x4760, o19x3743] q19x6f3_part_0170 q19x6f3_part_0175 q19x6f3_part_0176
    q19x6f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0179 : Tree := (.leaf [o19x3622, o19x4844])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0180 : Tree := (.leaf [o19x3622,o19x4783,o19x5010])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0181 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0182 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0183 : Tree := (.split [o19x3651, o19x5012, o19x4843,
    o19x4186, o19x4817, o19x4188, o19x3896,
   o19x4075] q19x6f3_part_0179 q19x6f3_part_0180 q19x6f3_part_0181 q19x6f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0185 : Tree := (.leaf [o19x4869])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0186 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0187 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0188 : Tree := (.split
    [o19x3622,o19x4783,o19x5010,o19x3651,o19x4829,o19x4817] q19x6f3_part_0184 q19x6f3_part_0185
    q19x6f3_part_0186 q19x6f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0189 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0190 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0191 : Tree := (.split [o19x3658, o19x4782, o19x3648,
    o19x3624, o19x3826, o19x3569, o19x4982, o19x3858,
   o19x4794, o19x3859, o19x4851, o19x4087, o19x4224, o19x4778, o19x4796, o19x5009, o19x3584,
   o19x4998] q19x6f3_part_0183 q19x6f3_part_0188 q19x6f3_part_0189 q19x6f3_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0192 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0193 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0194 : Tree := (.split [o19x4994, o19x5008, o19x3868,
    o19x3594, o19x3857, o19x3758, o19x4785, o19x4814,
   o19x4093, o19x3760, o19x4781, o19x3503, o19x3921, o19x3867, o19x4096, o19x3861, o19x5016,
   o19x5017, o19x4865, o19x5007, o19x3925, o19x5018, o19x5019, o19x5020, o19x3852, o19x4999,
   o19x4100, o19x5021, o19x3780, o19x4993, o19x3632, o19x4877, o19x4878, o19x4854, o19x5022,
   o19x5023, o19x3742] q19x6f3_part_0178 q19x6f3_part_0191 q19x6f3_part_0192 q19x6f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0195 : Tree := (.leaf [o19x4736, o19x4702, o19x3727])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0196 : Tree := (.leaf [o19x4736,o19x5003])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0197 : Tree := (.leaf [o19x5033,o19x5003,o19x4999])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0198 : Tree := (.leaf [o19x4714,o19x4736])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0199 : Tree := (.split [o19x4973, o19x3915, o19x3459,
    o19x4120, o19x3417, o19x3934, o19x3626, o19x3901,
   o19x4731] q19x6f3_part_0195 q19x6f3_part_0196 q19x6f3_part_0197 q19x6f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0200 : Tree := (.leaf [o19x4736,
   o19x3468, o19x4702, o19x3417, o19x3901])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0201 : Tree := (.leaf [o19x4736,o19x3623,o19x3468,o19x4781])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0202 : Tree := (.leaf [o19x4868,o19x3623,o19x3468])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0203 : Tree := (.leaf [o19x4120,o19x5034])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0204 : Tree := (.split [o19x3740, o19x4076, o19x3626,
    o19x5003, o19x3502, o19x4153, o19x4731] q19x6f3_part_0200 q19x6f3_part_0201 q19x6f3_part_0202
    q19x6f3_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0205 : Tree := (.leaf [o19x5033,o19x5034,o19x5035])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0206 : Tree := (.leaf [o19x3623,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0207 : Tree := (.leaf [o19x5033,o19x5035])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0208 : Tree := (.leaf [o19x4714])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0209 : Tree := (.split [o19x4868,o19x3740,o19x5003,o19x3502]
    q19x6f3_part_0205 q19x6f3_part_0206 q19x6f3_part_0207 q19x6f3_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0210 : Tree := (.leaf
    [o19x4714,o19x5033,o19x3459,o19x3626,o19x4999,o19x4731])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0211 : Tree := (.split [o19x3751, o19x3891,
   o19x3624, o19x4870, o19x4144, o19x4814, o19x4980, o19x3916, o19x4981, o19x4989, o19x4172,
   o19x3435, o19x3519, o19x3521, o19x4857, o19x4129, o19x3746, o19x3605, o19x4863, o19x4978]
    q19x6f3_part_0199 q19x6f3_part_0204 q19x6f3_part_0209 q19x6f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0216 : Tree := (.split [o19x3751, o19x3622, o19x3891,
    o19x3738, o19x3624,
   o19x3468, o19x4857, o19x3626, o19x4153] q19x6f3_part_0212 q19x6f3_part_0213 q19x6f3_part_0214
    q19x6f3_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0217 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0218 : Tree := (.leaf [o19x3569,o19x5024])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0219 : Tree := (.leaf [o19x3569,o19x5024])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0220 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0221 : Tree := (.split [o19x3622, o19x4994, o19x5008,
    o19x3738, o19x3468, o19x4785, o19x3664, o19x4814,
   o19x4798, o19x4079, o19x4877, o19x3743] q19x6f3_part_0217 q19x6f3_part_0218 q19x6f3_part_0219
    q19x6f3_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0222 : Tree := (.leaf [o19x4964, o19x3664, o19x4172])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0223 : Tree := (.leaf [o19x3664,o19x3743])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0224 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0225 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0226 : Tree := (.split [o19x4868, o19x4994, o19x5008,
    o19x3891, o19x3468, o19x5038, o19x3569, o19x4798,
   o19x5019] q19x6f3_part_0222 q19x6f3_part_0223 q19x6f3_part_0224 q19x6f3_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0227 : Tree := (.leaf [o19x3751, o19x3624])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0228 : Tree := (.leaf [o19x4994,o19x4735,o19x3664])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0229 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0230 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0231 : Tree := (.split [o19x4868, o19x3891, o19x4964,
    o19x3758, o19x4989, o19x4172, o19x4857, o19x3480,
   o19x5039] q19x6f3_part_0227 q19x6f3_part_0228 q19x6f3_part_0229 q19x6f3_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0232 : Tree := (.split [o19x3623, o19x4870, o19x4980,
    o19x3760, o19x3454, o19x4781, o19x4981, o19x4779,
   o19x3503, o19x3519, o19x3854, o19x3521, o19x3740, o19x3746, o19x5003, o19x3502, o19x3511,
   o19x4999, o19x4988, o19x4106, o19x5036, o19x4922, o19x3745, o19x3780, o19x4976, o19x4762,
   o19x5037, o19x4878, o19x4770] q19x6f3_part_0216 q19x6f3_part_0221 q19x6f3_part_0226
    q19x6f3_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0233 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0234 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0235 : Tree := (.split [o19x3658, o19x4985, o19x3681,
    o19x5015, o19x3826, o19x3792, o19x3857, o19x4982,
   o19x4095, o19x4866, o19x5025, o19x3646, o19x4761, o19x4997, o19x4108, o19x5026, o19x3514,
   o19x4861, o19x4759, o19x3867, o19x4991, o19x4995, o19x5014, o19x3645, o19x4844, o19x5027,
   o19x5028, o19x3849, o19x4986, o19x4849, o19x5029, o19x4860, o19x5030, o19x4760, o19x5031,
   o19x5013, o19x3906, o19x4993, o19x4977, o19x5032, o19x4996] q19x6f3_part_0211 q19x6f3_part_0232
    q19x6f3_part_0233 q19x6f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x6f3_part_0236 : Tree := (.split [] q19x6f3_part_0080 q19x6f3_part_0165
    q19x6f3_part_0194 q19x6f3_part_0235)

/-- Generated certificate tree. -/
noncomputable def q19x6f3 : Tree := q19x6f3_part_0236
theorem okq19x6f3 : (covered 19 dirs19 (3, 0, 1) (0, -1, 0) (1, 0, 1) q19x6f3 |||
  (sunMask% [
      "2000000002z47/8z120/402a0000000021z11/4z10/1000000021z26/1z22/421000000000108z",
      "12/1z19/1002z10/1z71/400220000301e40002014009z18/1001000008z46/2000004308z18/8",
      "401z82/c60000000001100c000001z21/84a4129z11/1d2c0809008z18/22f00bcz10/70003830",
      "4z246/101480084z23/240008z15/8z11/21z11/4z16/1z36/8z23/808002az18/az42/2408z16",
      "/10001z13/4z87/2z91/8z14/2z98/1z113/8z168/2z413/44z13/8z19/4248000000001a4z11/",
      "14808004z27/c4z18/4z73/4z137/800002z59/8z26/4z40/1z106/1z62/4z17/2z84/2z49/2z5",
      "4/1z1038/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
