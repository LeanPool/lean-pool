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


/-- Subdivision tree `q19x6f5` for the tripleq19x6face5 case. -/
noncomputable def q19x6f5_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0004 : Tree := (.split [o19x4716, o19x4753, o19x3364,
    o19x4841] q19x6f5_part_0000 q19x6f5_part_0001 q19x6f5_part_0002 q19x6f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0005 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0006 : Tree := (.leaf [o19x4785])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0007 : Tree := (.leaf [o19x3364])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0009 : Tree := (.split [o19x4716,o19x4720] q19x6f5_part_0005
    q19x6f5_part_0006 q19x6f5_part_0007 q19x6f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0010 : Tree := (.leaf [o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0011 : Tree := (.leaf [o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0014 : Tree := (.split [o19x4753,o19x3364,o19x5089,o19x4900]
    q19x6f5_part_0010 q19x6f5_part_0011 q19x6f5_part_0012 q19x6f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0015 : Tree := (.leaf [o19x4716,o19x3364,o19x5089])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0016 : Tree := (.leaf [o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0017 : Tree := (.leaf [o19x3364,o19x5089])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0018 : Tree := (.leaf [o19x5089,o19x4916])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0019 : Tree := (.split [] q19x6f5_part_0015 q19x6f5_part_0016
    q19x6f5_part_0017 q19x6f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0020 : Tree := (.split [o19x3401, o19x4921, o19x4697,
    o19x4719, o19x3669, o19x4803, o19x3715, o19x4800,
    o19x3992, o19x3507, o19x4700, o19x4835, o19x4852, o19x4773, o19x4752, o19x3497, o19x3706,
    o19x4813, o19x5088, o19x4906, o19x4778, o19x3640, o19x3716, o19x4791, o19x4910, o19x4734,
    o19x4711, o19x4902, o19x4839, o19x4027, o19x3512, o19x4691, o19x3393, o19x4819, o19x4840,
    o19x4742, o19x3719, o19x3717] q19x6f5_part_0004 q19x6f5_part_0009 q19x6f5_part_0014
    q19x6f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0021 : Tree := (.leaf [o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0022 : Tree := (.leaf [o19x4704,o19x3500,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0023 : Tree := (.leaf [o19x4933,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0024 : Tree := (.leaf [o19x3500,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0025 : Tree := (.split [o19x4921, o19x4716, o19x4720,
    o19x3715, o19x3992] q19x6f5_part_0021 q19x6f5_part_0022 q19x6f5_part_0023 q19x6f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0026 : Tree := (.leaf [o19x3569,
   o19x3992, o19x4704])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0027 : Tree := (.leaf [o19x3569,o19x4704])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0028 : Tree := (.leaf [o19x3992])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0029 : Tree := (.leaf [o19x3622,o19x3569])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0030 : Tree := (.split [o19x4716, o19x4720, o19x3715,
    o19x3500, o19x3460, o19x4711, o19x4770] q19x6f5_part_0026 q19x6f5_part_0027 q19x6f5_part_0028
    q19x6f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0031 : Tree := (.leaf [o19x4921,o19x4716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0032 : Tree := (.leaf [o19x4779,o19x3460,o19x4770])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0033 : Tree := (.leaf [o19x5090,o19x4910])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0034 : Tree := (.leaf [o19x4779,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0035 : Tree := (.split
    [o19x3715,o19x3992,o19x4933,o19x3716,o19x4711] q19x6f5_part_0031 q19x6f5_part_0032
    q19x6f5_part_0033 q19x6f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0036 : Tree := (.leaf [o19x3500,o19x4711])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0037 : Tree := (.leaf [o19x3622,o19x3569,o19x3654])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0038 : Tree := (.leaf [o19x5091,o19x4933,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0039 : Tree := (.leaf [o19x3622,o19x3569,o19x3654])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0040 : Tree := (.split
    [o19x3715,o19x3992,o19x4779,o19x3460,o19x5090,o19x4802] q19x6f5_part_0036 q19x6f5_part_0037
    q19x6f5_part_0038 q19x6f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0041 : Tree := (.split [o19x3401, o19x3594, o19x3366,
    o19x4719, o19x4785, o19x3669, o19x4803, o19x4800,
   o19x3507, o19x4700, o19x3573, o19x4773, o19x4752, o19x3497, o19x5088, o19x4778, o19x3640,
   o19x4791, o19x4734, o19x3393] q19x6f5_part_0025 q19x6f5_part_0030 q19x6f5_part_0035
    q19x6f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0042 : Tree := (.leaf [o19x3507, o19x3497,
   o19x4936, o19x4778, o19x4790])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0043 : Tree := (.leaf [o19x3507,o19x4752,o19x3497,o19x4778])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0044 : Tree := (.leaf [o19x3791,o19x3434,o19x4025])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0045 : Tree := (.leaf [o19x3507,o19x4936,o19x4778,o19x4025])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0046 : Tree := (.split [o19x3754, o19x3363, o19x4753,
    o19x3364, o19x4719,
   o19x3505, o19x3640, o19x4910, o19x4711, o19x4691, o19x3719] q19x6f5_part_0042 q19x6f5_part_0043
    q19x6f5_part_0044 q19x6f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0047 : Tree := (.leaf [o19x3467, o19x3497, o19x3689,
    o19x4691])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0048 : Tree := (.leaf [o19x5090,o19x4691,o19x5094])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0049 : Tree := (.leaf
    [o19x3754,o19x4753,o19x4947,o19x3759,o19x3689,o19x4691])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0050 : Tree := (.leaf
    [o19x4947,o19x3759,o19x5090,o19x4691,o19x5094])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0051 : Tree := (.split [o19x3363, o19x4719, o19x3507,
    o19x5091, o19x4835, o19x4773, o19x4752, o19x4813,
   o19x4906, o19x4778, o19x3640, o19x4910, o19x4711, o19x3512, o19x4967, o19x4819, o19x5093,
   o19x3719] q19x6f5_part_0047 q19x6f5_part_0048 q19x6f5_part_0049 q19x6f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0052 : Tree := (.leaf [o19x3363, o19x3505])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0053 : Tree := (.leaf [o19x3363,o19x3505])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0054 : Tree := (.leaf [o19x4940])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0055 : Tree := (.leaf [o19x4784,o19x3816])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0056 : Tree := (.split [o19x3754, o19x3791, o19x4753,
    o19x4947, o19x3759, o19x3434, o19x4025, o19x4910] q19x6f5_part_0052 q19x6f5_part_0053
    q19x6f5_part_0054 q19x6f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0057 : Tree := (.leaf [o19x3754, o19x3363, o19x4753,
    o19x3689, o19x3640, o19x4910,
   o19x4691])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0058 : Tree := (.leaf [o19x3363, o19x4719, o19x4957,
    o19x3816, o19x4835, o19x4752, o19x4778, o19x3640,
   o19x4910, o19x3512, o19x5094])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0059 : Tree := (.leaf
    [o19x3754,o19x3791,o19x3363,o19x4753,o19x3829,o19x4910])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0060 : Tree := (.leaf
    [o19x3829,o19x4957,o19x4224,o19x3640,o19x5096,o19x5097])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0061 : Tree := (.split [o19x4947, o19x4784, o19x3759,
    o19x5091, o19x4773, o19x4874, o19x5090, o19x5023,
   o19x5095, o19x5093] q19x6f5_part_0057 q19x6f5_part_0058 q19x6f5_part_0059 q19x6f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0062 : Tree := (.split [o19x4697, o19x5089, o19x3669,
    o19x4803, o19x3715, o19x4916, o19x4800, o19x3992,
   o19x3573, o19x4933, o19x4938, o19x4958, o19x4859, o19x3716, o19x5092, o19x4791, o19x4734,
   o19x4902, o19x3839, o19x4925, o19x4926, o19x4839, o19x4027, o19x3393, o19x4828, o19x3487,
   o19x4742, o19x3991, o19x3717] q19x6f5_part_0046 q19x6f5_part_0051 q19x6f5_part_0056
    q19x6f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0063 : Tree := (.leaf [o19x5089, o19x5101, o19x4835,
    o19x4910, o19x4711])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0064 : Tree := (.leaf
    [o19x3401,o19x3366,o19x4779,o19x3798,o19x4835])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0065 : Tree := (.leaf [o19x5089,o19x3816,o19x4835])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0066 : Tree := (.leaf
    [o19x3651,o19x3816,o19x3798,o19x5101,o19x4828])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0067 : Tree := (.split [o19x3363, o19x4719, o19x4785,
    o19x4803, o19x3715, o19x3507, o19x4958, o19x4813, o19x4734,
   o19x4925, o19x3632, o19x3719] q19x6f5_part_0063 q19x6f5_part_0064 q19x6f5_part_0065
    q19x6f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0069 : Tree := (.leaf [o19x3654])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0071 : Tree := (.leaf [o19x4087,o19x4795])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0072 : Tree := (.split
    [o19x3622,o19x3366,o19x4719,o19x4785,o19x3651,o19x3816,o19x4803,o19x4925] q19x6f5_part_0068
    q19x6f5_part_0069 q19x6f5_part_0070 q19x6f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0073 : Tree := (.leaf [o19x3363, o19x4719, o19x4957,
   o19x3507, o19x4813, o19x4925])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0074 : Tree := (.leaf
    [o19x4719,o19x3651,o19x3507,o19x3798,o19x4087,o19x4813,o19x4925,o19x5102])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0075 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0076 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0077 : Tree := (.split [o19x4947, o19x3759, o19x3816,
    o19x4803, o19x3715, o19x4916, o19x4958, o19x4203,
   o19x4796, o19x4859, o19x4734, o19x4828, o19x3717] q19x6f5_part_0073 q19x6f5_part_0074
    q19x6f5_part_0075 q19x6f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0078 : Tree := (.leaf [o19x4719, o19x4803, o19x5101,
    o19x4859])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0079 : Tree := (.leaf [o19x3366,o19x4719,o19x3654])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0080 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0081 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0082 : Tree := (.split [o19x3622, o19x3651, o19x3816,
    o19x3798, o19x4087, o19x3803, o19x4958, o19x5103,
   o19x4795] q19x6f5_part_0078 q19x6f5_part_0079 q19x6f5_part_0080 q19x6f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0083 : Tree := (.split [o19x4869, o19x4784, o19x4800,
    o19x3992, o19x5091, o19x3573, o19x4773, o19x4752,
   o19x4933, o19x4871, o19x5098, o19x4778, o19x3640, o19x4808, o19x3716, o19x3449, o19x5099,
   o19x5092, o19x5090, o19x4791, o19x3839, o19x4011, o19x4839, o19x3783, o19x4027, o19x3512,
   o19x5023, o19x5100, o19x5095, o19x5094, o19x5097, o19x5093, o19x4742, o19x3991] q19x6f5_part_0067
    q19x6f5_part_0072 q19x6f5_part_0077 q19x6f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0084 : Tree := (.split [o19x4724, o19x3676, o19x4783,
    o19x3648, o19x4820, o19x3571, o19x3678,
    o19x3671, o19x4792, o19x3708, o19x3577, o19x3516, o19x4184, o19x4021, o19x5083, o19x3578,
    o19x4842, o19x3697, o19x4228, o19x4186, o19x3711, o19x4834, o19x4733, o19x4188, o19x4189,
    o19x3629, o19x4801, o19x4191, o19x4192, o19x4920, o19x3588, o19x4838, o19x4019, o19x4914,
    o19x4026, o19x4832, o19x5084, o19x4806, o19x5085, o19x3707, o19x5086, o19x5087, o19x3995]
    q19x6f5_part_0020 q19x6f5_part_0041 q19x6f5_part_0062 q19x6f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0085 : Tree := (.leaf [o19x4803, o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0086 : Tree := (.leaf [o19x4798,o19x4803,o19x3500])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0087 : Tree := (.leaf [o19x4724,o19x4803])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0088 : Tree := (.leaf [o19x4798])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0089 : Tree := (.split [o19x3568, o19x4794, o19x3571,
    o19x4704, o19x3579, o19x4733,
   o19x3684] q19x6f5_part_0085 q19x6f5_part_0086 q19x6f5_part_0087 q19x6f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0090 : Tree := (.leaf [o19x4704,o19x3500,o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0091 : Tree := (.leaf [o19x4704])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0092 : Tree := (.leaf [o19x4704,o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0093 : Tree := (.leaf [o19x4087,o19x4795])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0094 : Tree := (.split
    [o19x3623,o19x3568,o19x4794,o19x4798,o19x3571] q19x6f5_part_0090 q19x6f5_part_0091
    q19x6f5_part_0092 q19x6f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0095 : Tree := (.leaf [o19x4724, o19x4803,
   o19x4838])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0096 : Tree := (.leaf [o19x4704,o19x3579])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0097 : Tree := (.leaf [o19x4724,o19x4803,o19x4838])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0098 : Tree := (.leaf [o19x4196,o19x4087,o19x4795])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0099 : Tree := (.split [o19x4794, o19x4798, o19x3516,
    o19x4197, o19x4733, o19x3684] q19x6f5_part_0095 q19x6f5_part_0096 q19x6f5_part_0097
    q19x6f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0100 : Tree := (.leaf [o19x3516,o19x4733,o19x3684])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0101 : Tree := (.leaf [o19x3623,o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0102 : Tree := (.leaf [o19x3516,o19x4733])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0103 : Tree := (.leaf [o19x4197,o19x4082])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0104 : Tree := (.split
    [o19x4794,o19x4798,o19x4087,o19x3579,o19x4795] q19x6f5_part_0100 q19x6f5_part_0101
    q19x6f5_part_0102 q19x6f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0105 : Tree := (.split [o19x4736, o19x4948, o19x3366,
    o19x4719, o19x4785, o19x3569, o19x3665, o19x3669, o19x4700,
   o19x3573, o19x4773, o19x3577, o19x4765, o19x3497, o19x3457, o19x4186, o19x4789, o19x3629,
   o19x4801, o19x5107] q19x6f5_part_0089 q19x6f5_part_0094 q19x6f5_part_0099 q19x6f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0106 : Tree := (.leaf [o19x3669])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0107 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0109 : Tree := (.leaf [o19x4738])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0110 : Tree := (.split [o19x3568, o19x3571] q19x6f5_part_0106
    q19x6f5_part_0107 q19x6f5_part_0108 q19x6f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0115 : Tree := (.split [o19x3568,o19x4738,o19x3658,o19x4797]
    q19x6f5_part_0111 q19x6f5_part_0112 q19x6f5_part_0113 q19x6f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0116 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0117 : Tree := (.leaf [o19x3568,o19x4738,o19x3831])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0118 : Tree := (.leaf [o19x3858,o19x3831])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0119 : Tree := (.leaf [o19x4738,o19x3831])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0120 : Tree := (.split [] q19x6f5_part_0116 q19x6f5_part_0117
    q19x6f5_part_0118 q19x6f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0121 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0122 : Tree := (.leaf [o19x3568])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0125 : Tree := (.split [o19x4738,o19x3658,o19x3831,o19x4072]
    q19x6f5_part_0121 q19x6f5_part_0122 q19x6f5_part_0123 q19x6f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0126 : Tree := (.split [o19x4736, o19x3623, o19x3624,
    o19x3366, o19x4785, o19x3569, o19x4794, o19x3665,
   o19x4798, o19x4700, o19x3672, o19x3573, o19x4721, o19x3577, o19x4765, o19x3497, o19x4787,
   o19x3457, o19x3579, o19x3655, o19x4186, o19x4082, o19x4795, o19x4188, o19x4796, o19x4788,
   o19x4789, o19x3421, o19x3656, o19x3530, o19x4226, o19x5004, o19x4686, o19x3629, o19x4801,
   o19x5107, o19x3515, o19x4827] q19x6f5_part_0110 q19x6f5_part_0115 q19x6f5_part_0120
    q19x6f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0127 : Tree := (.leaf [o19x4838])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0129 : Tree := (.leaf [o19x4933,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0131 : Tree := (.split [o19x4724, o19x3366, o19x4719,
    o19x4820, o19x4869, o19x3569, o19x3669, o19x4942] q19x6f5_part_0127 q19x6f5_part_0128
    q19x6f5_part_0129 q19x6f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0132 : Tree := (.leaf [o19x4736, o19x4719,
   o19x3672, o19x3516, o19x4871])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0133 : Tree := (.leaf
    [o19x3831,o19x3672,o19x4184,o19x3579,o19x4082])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0134 : Tree := (.leaf
    [o19x4820,o19x4869,o19x4871,o19x4184,o19x4217])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0135 : Tree := (.leaf [o19x4869,o19x3831,o19x3672])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0136 : Tree := (.split [o19x4735, o19x3366, o19x3569,
    o19x4794, o19x3669, o19x4765, o19x4224, o19x3457,
   o19x3655, o19x4952, o19x3584, o19x5004, o19x4686, o19x4827] q19x6f5_part_0132 q19x6f5_part_0133
    q19x6f5_part_0134 q19x6f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0137 : Tree := (.leaf [o19x3366, o19x4719, o19x4942])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0138 : Tree := (.leaf [o19x3366,o19x3569,o19x4184,o19x4942])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0139 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0140 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0141 : Tree := (.split [o19x4724, o19x4820, o19x4869,
    o19x4933, o19x4871, o19x5098, o19x4224, o19x3716,
   o19x4191] q19x6f5_part_0137 q19x6f5_part_0138 q19x6f5_part_0139 q19x6f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0142 : Tree := (.leaf [o19x3366, o19x4820, o19x4933,
   o19x4765, o19x4871, o19x3584, o19x5110, o19x4827])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0143 : Tree := (.leaf
    [o19x4735,o19x3366,o19x3859,o19x4765,o19x3584,o19x4827])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0144 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0145 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0146 : Tree := (.split [o19x3857, o19x4869, o19x3569,
    o19x3858, o19x4794, o19x4883, o19x4224, o19x3457,
   o19x4217, o19x5004, o19x4998, o19x5099, o19x4741] q19x6f5_part_0142 q19x6f5_part_0143
    q19x6f5_part_0144 q19x6f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0147 : Tree := (.split [o19x3665, o19x4798, o19x3816,
    o19x3678, o19x3798, o19x4196, o19x3573, o19x4773,
   o19x3577, o19x4087, o19x3803, o19x4018, o19x4203, o19x4197, o19x4186, o19x4795, o19x3711,
   o19x4987, o19x4889, o19x4188, o19x4796, o19x4788, o19x5009, o19x5108, o19x5109, o19x4190,
   o19x4034, o19x4213, o19x4226, o19x5020, o19x3675, o19x3553, o19x3629, o19x4801] q19x6f5_part_0131
    q19x6f5_part_0136 q19x6f5_part_0141 q19x6f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0148 : Tree := (.leaf [o19x4197, o19x3530, o19x3553])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0149 : Tree := (.leaf [o19x3623,o19x4700,o19x3530,o19x5000])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0150 : Tree := (.leaf
    [o19x3857,o19x4883,o19x4197,o19x3530,o19x3553])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0151 : Tree := (.leaf
    [o19x5008,o19x3658,o19x3857,o19x4883,o19x3530,o19x5000])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0152 : Tree := (.split [o19x4735, o19x3366, o19x4196,
    o19x3672, o19x3573,
   o19x3577, o19x4765, o19x3579, o19x4082, o19x4788, o19x3502, o19x3421, o19x4213, o19x4686,
   o19x3629, o19x4801, o19x3515, o19x4827] q19x6f5_part_0148 q19x6f5_part_0149 q19x6f5_part_0150
    q19x6f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0153 : Tree := (.leaf [o19x4700, o19x3577, o19x4765,
    o19x3629])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0154 : Tree := (.leaf
    [o19x4700,o19x4765,o19x4837,o19x3629,o19x4100])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0155 : Tree := (.leaf [o19x4765,o19x5017,o19x3629,o19x4100])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0156 : Tree := (.leaf [o19x4994,o19x4814,o19x5017])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0157 : Tree := (.split [o19x5008, o19x4738, o19x3658,
    o19x4735, o19x3366, o19x3579, o19x4082, o19x3530,
   o19x4686, o19x4801, o19x4740] q19x6f5_part_0153 q19x6f5_part_0154 q19x6f5_part_0155
    q19x6f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0158 : Tree := (.leaf [o19x4735, o19x3366, o19x4869,
    o19x3859, o19x3672, o19x3577,
   o19x4082, o19x4788, o19x3553, o19x3629, o19x4801])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0159 : Tree := (.leaf
    [o19x5008,o19x3658,o19x4735,o19x4082,o19x3530,o19x5000,o19x4801])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0160 : Tree := (.leaf
    [o19x5010,o19x3859,o19x4958,o19x3893,o19x3675,o19x4801])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0161 : Tree := (.leaf
    [o19x4994,o19x5008,o19x3658,o19x4735,o19x5010,o19x4082])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0162 : Tree := (.split [o19x3857, o19x3678, o19x4883,
    o19x4196, o19x3573, o19x4197, o19x4091, o19x4190,
   o19x4034, o19x4213] q19x6f5_part_0158 q19x6f5_part_0159 q19x6f5_part_0160 q19x6f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0163 : Tree := (.leaf [o19x4735, o19x4740])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0164 : Tree := (.leaf [o19x4735,o19x4843])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0165 : Tree := (.leaf [o19x4869,o19x3678])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0166 : Tree := (.leaf [o19x3852])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0167 : Tree := (.split [o19x4994, o19x5008, o19x3658,
    o19x3857, o19x4814, o19x4883, o19x4082, o19x5017] q19x6f5_part_0163 q19x6f5_part_0164
    q19x6f5_part_0165 q19x6f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0168 : Tree := (.split [o19x3624, o19x4785, o19x3569,
    o19x3858, o19x4794, o19x3665, o19x4798, o19x3831,
   o19x4773, o19x4087, o19x4096, o19x4224, o19x3457, o19x3655, o19x4018, o19x4186, o19x4795,
   o19x4188, o19x4796, o19x5009, o19x3873, o19x3584, o19x4789, o19x4217, o19x4226, o19x5004,
   o19x5020, o19x4998, o19x4741] q19x6f5_part_0152 q19x6f5_part_0157 q19x6f5_part_0162
    q19x6f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0169 : Tree := (.split [o19x3622, o19x4782, o19x4783,
    o19x3648, o19x4720, o19x4784, o19x3651, o19x4779,
   o19x5101, o19x3671, o19x4792, o19x5006, o19x4752, o19x5083, o19x4829, o19x3578, o19x3654,
   o19x5103, o19x5104, o19x3709, o19x4817, o19x4778, o19x3640, o19x4830, o19x4084, o19x4799,
   o19x5105, o19x4207, o19x3627, o19x5018, o19x3674, o19x3838, o19x3628, o19x4992, o19x4808,
   o19x3460, o19x3660, o19x4208, o19x4793, o19x5106, o19x4791, o19x4839, o19x3512] q19x6f5_part_0105
    q19x6f5_part_0126 q19x6f5_part_0147 q19x6f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0170 : Tree := (.leaf [o19x3753])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0171 : Tree := (.leaf [o19x4879])
/-- Generated certificate helper. -/
noncomputable def q19x6f5_part_0172 : Tree := (.split [] q19x6f5_part_0084 q19x6f5_part_0169
    q19x6f5_part_0170 q19x6f5_part_0171)

/-- Generated certificate tree. -/
noncomputable def q19x6f5 : Tree := q19x6f5_part_0172
theorem okq19x6f5 : (covered 19 dirs19 (3, 0, 1) (0, 0, -1) (1, 1, 0) q19x6f5 |||
  (sunMask% [
      "4z32/123z13/2000030004z22/40cz11/41818000001z86/1z45/1z46/4440400001z98/108z19",
      "/3z12/1000000000400004z45/28z38/8000000022z40/1000088z34/1z11/2z89/4z14/101b80",
      "00000580b849012000000005ce07400000008z22/80008400420131804z27/9z18/2z141/4z96/",
      "805a0014900001010000001ccz11/24002b6c601z27/24z18/80012z37/8z55/12z37/8z90/440",
      "000001z15/24e5z10/4000000400000c9z20/az17/14038003248z29/404z11/1z261/2z11/388",
      "000840000c9108z29/1z264/27z14/8z14/10800c80dz22/40400000008700000080002834z175",
      "/88z11/4z97/802z18/27cz14/1000080dz51/2z93/82z31/8z802/20882z10/4z16/180000000",
      "0801000002000000004z19/86z14/2300c0000001z30/401000000008z37/44z17/4z34/2z44/2",
      "z125/2188z14/8000000000442z30/cz18/1z26/4z56/4z86/4z19/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
