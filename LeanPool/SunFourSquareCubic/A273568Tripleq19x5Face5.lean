/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x5f5` for the tripleq19x5face5 case. -/
noncomputable def q19x5f5_part_0000 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0001 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0002 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0003 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0004 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0005 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0006 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0007 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0008 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0009 : Tree := (.leaf [o19x2904,o19x4570,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0010 : Tree := (.split [o19x2889, o19x2885, o19x2861,
    o19x2892, o19x2699, o19x4237, o19x4371, o19x4594,
   o19x4546, o19x4372, o19x4377, o19x2879, o19x3203, o19x4287, o19x2855] q19x5f5_part_0006
    q19x5f5_part_0007 q19x5f5_part_0008 q19x5f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0011 : Tree := (.split [o19x2693, o19x4433, o19x2566,
    o19x2662, o19x4271, o19x2824, o19x2659, o19x2869,
   o19x2828, o19x4657, o19x2655, o19x3094, o19x4519, o19x4279, o19x4526, o19x4658, o19x3099,
   o19x4659, o19x4660, o19x4434, o19x4450, o19x4576] q19x5f5_part_0003 q19x5f5_part_0004
    q19x5f5_part_0005 q19x5f5_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0012 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0013 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0014 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0015 : Tree := (.leaf [o19x4658])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0016 : Tree := (.leaf [o19x3181])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0017 : Tree := (.split [o19x4399, o19x4348, o19x4557,
    o19x2892, o19x4279, o19x3178, o19x4577, o19x4298] q19x5f5_part_0013 q19x5f5_part_0014
    q19x5f5_part_0015 q19x5f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0018 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0019 : Tree := (.leaf [o19x3178,o19x4577])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0020 : Tree := (.leaf [o19x4546,o19x4372,o19x4526])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0021 : Tree := (.leaf [o19x4372,o19x4526,o19x3178,o19x4577])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0022 : Tree := (.split
    [o19x4348,o19x2861,o19x2892,o19x4377,o19x4658,o19x3203,o19x4570] q19x5f5_part_0018
    q19x5f5_part_0019 q19x5f5_part_0020 q19x5f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0023 : Tree := (.leaf [o19x4658])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0024 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0025 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0026 : Tree := (.leaf [o19x4411])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0027 : Tree := (.split [o19x2861, o19x2892, o19x3178,
    o19x3203, o19x2707, o19x2709, o19x4577, o19x4570,
   o19x4574] q19x5f5_part_0023 q19x5f5_part_0024 q19x5f5_part_0025 q19x5f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0028 : Tree := (.split [o19x2693, o19x2889, o19x4433,
    o19x2885, o19x4268, o19x4271, o19x2699, o19x4237,
   o19x4371, o19x2824, o19x2659, o19x4594, o19x2828, o19x2681, o19x3174, o19x3094, o19x2904,
   o19x4420, o19x3190, o19x4287, o19x4434, o19x2783, o19x2645, o19x4576, o19x2855, o19x4571]
    q19x5f5_part_0012 q19x5f5_part_0017 q19x5f5_part_0022 q19x5f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0029 : Tree := (.split [o19x4392, o19x2750, o19x4266,
    o19x2661, o19x4281, o19x4400, o19x4437, o19x2571,
   o19x2766, o19x4272, o19x2572, o19x2867, o19x4566, o19x4654, o19x2719, o19x4655, o19x2667,
   o19x2678, o19x4600, o19x4567, o19x4572, o19x2735, o19x2672, o19x4568, o19x4393, o19x2588,
   o19x2591, o19x2883, o19x4407, o19x4603, o19x4447, o19x4656, o19x4543] q19x5f5_part_0001
    q19x5f5_part_0002 q19x5f5_part_0011 q19x5f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0032 : Tree := (.leaf [o19x4300])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0033 : Tree := (.leaf [o19x4300])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0034 : Tree := (.split [o19x4253,
   o19x4233, o19x4432, o19x2715, o19x4482, o19x4536, o19x4288] q19x5f5_part_0030 q19x5f5_part_0031
    q19x5f5_part_0032 q19x5f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0035 : Tree := (.leaf [o19x4253, o19x4233,
   o19x4300, o19x4266, o19x2715])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0036 : Tree := (.leaf [o19x2875,o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0037 : Tree := (.leaf
    [o19x4233,o19x4300,o19x2715,o19x2573,o19x4538])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0038 : Tree := (.leaf [o19x2875,o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0039 : Tree := (.split [o19x3344, o19x3102, o19x4238,
    o19x2584, o19x3094, o19x3210] q19x5f5_part_0035 q19x5f5_part_0036 q19x5f5_part_0037
    q19x5f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0040 : Tree := (.leaf [o19x4432,o19x2715,o19x4482])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0041 : Tree := (.leaf [o19x2715])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0042 : Tree := (.leaf [o19x4432,o19x2715,o19x4482])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0043 : Tree := (.leaf [o19x2573,o19x4420])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0044 : Tree := (.split [o19x4233,o19x4299,o19x4300,o19x4536]
    q19x5f5_part_0040 q19x5f5_part_0041 q19x5f5_part_0042 q19x5f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0045 : Tree := (.leaf [o19x4233,
   o19x4538])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0046 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0047 : Tree := (.leaf [o19x4331,o19x2828,o19x4376,o19x4538])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0048 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0049 : Tree := (.split [o19x4300, o19x3344, o19x3102,
    o19x2573, o19x4420, o19x3136, o19x3210] q19x5f5_part_0045 q19x5f5_part_0046 q19x5f5_part_0047
    q19x5f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0050 : Tree := (.split [o19x2711, o19x2693, o19x2697,
    o19x2604, o19x4280, o19x4449, o19x4394, o19x3077,
   o19x4372, o19x3143, o19x4347, o19x4527, o19x3091, o19x4337, o19x4506, o19x4257, o19x4531,
   o19x4519, o19x2672, o19x4539, o19x3106, o19x3135, o19x4533, o19x4518] q19x5f5_part_0034
    q19x5f5_part_0039 q19x5f5_part_0044 q19x5f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0051 : Tree := (.leaf [o19x4259, o19x2697, o19x3106])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0052 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0053 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0054 : Tree := (.leaf [o19x4259,o19x4238,o19x2995,o19x3054])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0055 : Tree := (.leaf [o19x4301,o19x4394,o19x3055])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0056 : Tree := (.split [o19x2571, o19x2754, o19x4278,
    o19x4284, o19x4256, o19x2735, o19x2591, o19x3106] q19x5f5_part_0052 q19x5f5_part_0053
    q19x5f5_part_0054 q19x5f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0057 : Tree := (.leaf [o19x4259])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0058 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0059 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0060 : Tree := (.leaf [o19x4314,o19x3054])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0061 : Tree := (.split [o19x4300, o19x4394, o19x2863,
    o19x2754, o19x4370, o19x4278, o19x3077, o19x3143,
   o19x4465, o19x3350, o19x2995] q19x5f5_part_0057 q19x5f5_part_0058 q19x5f5_part_0059
    q19x5f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0062 : Tree := (.leaf [o19x2863, o19x2754, o19x4278,
    o19x3143, o19x4465, o19x2995])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0063 : Tree := (.leaf [o19x3172,o19x4567,o19x2735,o19x3203])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0064 : Tree := (.leaf
    [o19x4314,o19x2863,o19x3143,o19x4465,o19x3135])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0065 : Tree := (.leaf [o19x3172,o19x4465,o19x3203])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0066 : Tree := (.split [o19x4301, o19x4281, o19x4394,
    o19x4284, o19x2844, o19x3350, o19x3054, o19x3055] q19x5f5_part_0062 q19x5f5_part_0063
    q19x5f5_part_0064 q19x5f5_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0067 : Tree := (.split [o19x2875, o19x2693, o19x2750,
    o19x2604, o19x2573, o19x4655, o19x4372, o19x2828,
   o19x3094, o19x4665, o19x4531, o19x4519, o19x4248, o19x4420, o19x4526, o19x4415, o19x4660,
   o19x3211] q19x5f5_part_0051 q19x5f5_part_0056 q19x5f5_part_0061 q19x5f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0068 : Tree := (.leaf [o19x2693, o19x4322, o19x4446])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0069 : Tree := (.leaf [o19x2693,o19x4322,o19x4446])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0070 : Tree := (.leaf [o19x2693,o19x4446,o19x4427])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0071 : Tree := (.leaf [o19x2828,o19x4446])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0072 : Tree := (.split [o19x2711, o19x4299, o19x4331,
    o19x2697, o19x4539] q19x5f5_part_0068 q19x5f5_part_0069 q19x5f5_part_0070 q19x5f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0073 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0074 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0075 : Tree := (.leaf [o19x4345])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0076 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0077 : Tree := (.split
    [o19x2875,o19x2711,o19x2697,o19x2828,o19x4446] q19x5f5_part_0073 q19x5f5_part_0074
    q19x5f5_part_0075 q19x5f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0078 : Tree := (.leaf [o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0079 : Tree := (.leaf [o19x4345])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0080 : Tree := (.leaf [o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0081 : Tree := (.leaf [o19x4340,o19x4345])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0082 : Tree := (.split
    [o19x2711,o19x4299,o19x4331,o19x2697,o19x2828,o19x4446,o19x4427] q19x5f5_part_0078
    q19x5f5_part_0079 q19x5f5_part_0080 q19x5f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0083 : Tree := (.leaf [o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0084 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0085 : Tree := (.leaf [o19x2697])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0086 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0087 : Tree := (.split
    [o19x2875,o19x2711,o19x2828,o19x4446,o19x4345] q19x5f5_part_0083 q19x5f5_part_0084
    q19x5f5_part_0085 q19x5f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0088 : Tree := (.split [o19x4314, o19x2604, o19x3344,
    o19x4280, o19x4449, o19x4394, o19x2863, o19x4370,
   o19x4346, o19x2868, o19x3077, o19x2827, o19x4470, o19x3052, o19x2829, o19x4347, o19x3153,
   o19x4389, o19x3057, o19x2839, o19x4257, o19x3348, o19x4420, o19x3350, o19x3130, o19x2852,
   o19x3135, o19x3136, o19x4313] q19x5f5_part_0072 q19x5f5_part_0077 q19x5f5_part_0082
    q19x5f5_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0089 : Tree := (.leaf [o19x2711,
   o19x3077, o19x2995])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0090 : Tree := (.leaf [o19x2693,o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0091 : Tree := (.leaf [o19x2711,o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0092 : Tree := (.leaf [o19x2693,o19x3348,o19x4341])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0093 : Tree := (.split [o19x2604, o19x2863, o19x2807,
    o19x3130, o19x4660, o19x3135] q19x5f5_part_0089 q19x5f5_part_0090 q19x5f5_part_0091
    q19x5f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0094 : Tree := (.leaf [o19x2604, o19x4336, o19x4347,
    o19x3094,
   o19x3135])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0095 : Tree := (.leaf [o19x2604,o19x4281,o19x4404,o19x3203])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0096 : Tree := (.leaf
    [o19x2604,o19x4336,o19x4439,o19x4347,o19x4404])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0097 : Tree := (.leaf [o19x2816,o19x4336,o19x2824])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0098 : Tree := (.split [o19x2693, o19x4333, o19x4341,
    o19x4660] q19x5f5_part_0094 q19x5f5_part_0095 q19x5f5_part_0096 q19x5f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0099 : Tree := (.leaf [o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0100 : Tree := (.leaf [o19x4439,o19x4341])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0101 : Tree := (.leaf [o19x3077,o19x4439])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0102 : Tree := (.leaf [o19x2816,o19x4341])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0103 : Tree := (.split
    [o19x4336,o19x4333,o19x4352,o19x4347,o19x3348,o19x3130,o19x3135] q19x5f5_part_0099
    q19x5f5_part_0100 q19x5f5_part_0101 q19x5f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0104 : Tree := (.leaf [o19x4347,
   o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0106 : Tree := (.leaf [o19x4347,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0107 : Tree := (.leaf [o19x4418])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0108 : Tree := (.split [o19x2693, o19x2816, o19x4336,
    o19x4439, o19x4373, o19x4333, o19x4341] q19x5f5_part_0104 q19x5f5_part_0105 q19x5f5_part_0106
    q19x5f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0109 : Tree := (.split [o19x2875, o19x4314, o19x2750,
    o19x4301, o19x4394, o19x2794, o19x4346, o19x2827,
   o19x4372, o19x2828, o19x4420, o19x2844, o19x3350, o19x4526, o19x4415, o19x4447, o19x2852]
    q19x5f5_part_0093 q19x5f5_part_0098 q19x5f5_part_0103 q19x5f5_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0110 : Tree := (.split [o19x4263, o19x2762, o19x2889,
    o19x4433, o19x3032, o19x2566, o19x2861, o19x4355,
   o19x4437, o19x4401, o19x4445, o19x4438, o19x4410, o19x4451, o19x4546, o19x3323, o19x3146,
   o19x4377, o19x3148, o19x3116, o19x4661, o19x4444, o19x3110, o19x3326, o19x4380, o19x2880,
   o19x4662, o19x4572, o19x3111, o19x3080, o19x3084, o19x4658, o19x3099, o19x4659, o19x4663,
   o19x3150, o19x4664, o19x4434, o19x4543, o19x4450, o19x4436, o19x3097, o19x2737, o19x4547]
    q19x5f5_part_0050 q19x5f5_part_0067 q19x5f5_part_0088 q19x5f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0111 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0112 : Tree := (.leaf [o19x4271,o19x4371,o19x4570])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0113 : Tree := (.leaf
    [o19x4301,o19x4394,o19x3053,o19x3055,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0114 : Tree := (.leaf
    [o19x4301,o19x4394,o19x4371,o19x3053,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0115 : Tree := (.split [o19x3032, o19x2662, o19x2604,
    o19x2571, o19x2887, o19x4445,
   o19x2824, o19x2908, o19x4546, o19x4600, o19x3323, o19x3146, o19x4567, o19x4662, o19x2672,
   o19x2591] q19x5f5_part_0111 q19x5f5_part_0112 q19x5f5_part_0113 q19x5f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0116 : Tree := (.leaf [o19x4271,
   o19x4237, o19x2908, o19x4662, o19x4287])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0117 : Tree := (.leaf
    [o19x4271,o19x4237,o19x4594,o19x4287,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0118 : Tree := (.leaf
    [o19x4301,o19x4394,o19x2908,o19x4415,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0119 : Tree := (.leaf
    [o19x4301,o19x4394,o19x4271,o19x2830,o19x4571])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0120 : Tree := (.split [o19x4396, o19x3032, o19x2885,
    o19x4268, o19x4371, o19x2824, o19x4546, o19x2667,
   o19x4600, o19x3323, o19x4567, o19x2672, o19x4413, o19x2591, o19x4570] q19x5f5_part_0116
    q19x5f5_part_0117 q19x5f5_part_0118 q19x5f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0121 : Tree := (.leaf [o19x4263, o19x2604, o19x4567,
    o19x4384])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0122 : Tree := (.leaf
    [o19x4396,o19x2891,o19x2824,o19x2667,o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0123 : Tree := (.leaf [o19x4263,o19x2830,o19x3054,o19x4384])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0124 : Tree := (.leaf
    [o19x2816,o19x4396,o19x2824,o19x2830,o19x4600,o19x3200,o19x3054])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0125 : Tree := (.split [o19x3032, o19x4301, o19x4394,
    o19x4445, o19x4371, o19x4410, o19x2908, o19x4546,
   o19x4670, o19x3053, o19x3323, o19x3146, o19x2844, o19x4415, o19x4664, o19x3055, o19x4547,
   o19x4571] q19x5f5_part_0121 q19x5f5_part_0122 q19x5f5_part_0123 q19x5f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0126 : Tree := (.leaf [o19x2816, o19x4546, o19x3323,
    o19x4413])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0127 : Tree := (.leaf [o19x3323,o19x4413,o19x2974])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0128 : Tree := (.leaf [o19x2816,o19x4546,o19x3323])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0129 : Tree := (.leaf [o19x2816,o19x4328,o19x2846,o19x4413])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0130 : Tree := (.split [o19x4396, o19x3032, o19x4301,
    o19x4394, o19x2891, o19x2887, o19x4371, o19x2824,
   o19x2908, o19x2830, o19x2667, o19x3053, o19x4600, o19x4567, o19x3358, o19x2844, o19x4415,
   o19x4664, o19x4571] q19x5f5_part_0126 q19x5f5_part_0127 q19x5f5_part_0128 q19x5f5_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0131 : Tree := (.split [o19x2566,
   o19x2861, o19x4281, o19x4437, o19x4401, o19x2868, o19x4451, o19x2573, o19x4566, o19x4655,
   o19x4372, o19x3172, o19x3094, o19x4572, o19x2735, o19x4342, o19x4519, o19x2683, o19x4526,
   o19x4658, o19x4407, o19x4659, o19x4669, o19x3190, o19x3203, o19x4660, o19x4434, o19x4656,
   o19x4543, o19x4576] q19x5f5_part_0115 q19x5f5_part_0120 q19x5f5_part_0125 q19x5f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0132 : Tree := (.leaf [o19x4348,
   o19x4271, o19x3323])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0133 : Tree := (.leaf
    [o19x4411,o19x4271,o19x2830,o19x3323,o19x4560])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0134 : Tree := (.leaf
    [o19x4301,o19x4271,o19x4430,o19x2830,o19x3323,o19x4577])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0135 : Tree := (.leaf [o19x4411,o19x4430,o19x2830])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0136 : Tree := (.split [o19x4268, o19x4437, o19x4237,
    o19x4594, o19x4372,
   o19x2672, o19x4671, o19x4526, o19x2591, o19x4658, o19x4287, o19x4656] q19x5f5_part_0132
    q19x5f5_part_0133 q19x5f5_part_0134 q19x5f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0137 : Tree := (.leaf [o19x4271, o19x2699, o19x4237])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0138 : Tree := (.leaf [o19x4271,o19x2699,o19x4237])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0139 : Tree := (.leaf [o19x4237])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0140 : Tree := (.leaf [o19x4399])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0141 : Tree := (.split [o19x4411, o19x4268, o19x4594,
    o19x2776, o19x2830, o19x4560, o19x4581, o19x2591,
   o19x3178, o19x4287, o19x4672, o19x4656, o19x4577] q19x5f5_part_0137 q19x5f5_part_0138
    q19x5f5_part_0139 q19x5f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0142 : Tree := (.leaf [o19x4268, o19x4594, o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0143 : Tree := (.leaf [o19x4411,o19x4268,o19x4594])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0144 : Tree := (.leaf [o19x2816,o19x2908,o19x4415,o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0145 : Tree := (.leaf [o19x4599,o19x2974])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0146 : Tree := (.split [o19x4301, o19x2792, o19x4430,
    o19x4451, o19x4372, o19x2899, o19x2830, o19x4404,
   o19x4328, o19x2846, o19x4656] q19x5f5_part_0142 q19x5f5_part_0143 q19x5f5_part_0144
    q19x5f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0147 : Tree := (.leaf [o19x4268, o19x4560, o19x3096])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0148 : Tree := (.leaf [o19x4268,o19x4560])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0149 : Tree := (.leaf [o19x4363])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0150 : Tree := (.leaf [o19x4240,o19x4560,o19x4465])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0151 : Tree := (.split [o19x4411, o19x4399, o19x4301,
    o19x2792, o19x4594, o19x4372, o19x2899, o19x2830,
   o19x3356] q19x5f5_part_0147 q19x5f5_part_0148 q19x5f5_part_0149 q19x5f5_part_0150)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0152 : Tree := (.split [o19x4396, o19x2885, o19x2861,
    o19x2891, o19x4401, o19x4371, o19x2824, o19x2868,
   o19x2573, o19x4566, o19x2721, o19x3172, o19x4600, o19x4567, o19x3094, o19x4572, o19x2735,
   o19x2683, o19x4413, o19x4407, o19x2965, o19x3190, o19x3203, o19x4434, o19x4543, o19x4576,
   o19x4570, o19x4571, o19x4408] q19x5f5_part_0136 q19x5f5_part_0141 q19x5f5_part_0146
    q19x5f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0153 : Tree := (.leaf [o19x4314, o19x4263, o19x4281,
    o19x4418, o19x4445])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0154 : Tree := (.leaf
    [o19x4396,o19x2824,o19x4566,o19x3172,o19x4407])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0155 : Tree := (.leaf [o19x4314,o19x4263,o19x4418,o19x4445])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0156 : Tree := (.leaf
    [o19x4314,o19x4263,o19x4281,o19x4418,o19x4328])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0157 : Tree := (.split [o19x4437, o19x2827, o19x4546,
    o19x4333,
   o19x3323, o19x3146, o19x3094, o19x4572, o19x4526, o19x4658, o19x4660, o19x4656, o19x4543,
   o19x2737, o19x4547] q19x5f5_part_0153 q19x5f5_part_0154 q19x5f5_part_0155 q19x5f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0158 : Tree := (.leaf [o19x4437, o19x2887, o19x2827,
    o19x3172,
   o19x3323])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0159 : Tree := (.leaf
    [o19x2792,o19x4437,o19x3172,o19x2667,o19x4413])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0160 : Tree := (.leaf
    [o19x4437,o19x2827,o19x2846,o19x4660,o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0161 : Tree := (.leaf [o19x4315,o19x4399,o19x2792,o19x3172])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0162 : Tree := (.split [o19x4396, o19x2891, o19x2824,
    o19x4566, o19x3094, o19x4572, o19x4673, o19x4328,
   o19x4407, o19x4656, o19x4543, o19x4674] q19x5f5_part_0158 q19x5f5_part_0159 q19x5f5_part_0160
    q19x5f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0163 : Tree := (.leaf
    [o19x4314,o19x4331,o19x4315,o19x4263,o19x4418,o19x3046,o19x4328,o19x4658])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0164 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0165 : Tree := (.leaf [o19x2891,o19x4566])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0166 : Tree := (.leaf [o19x4314,o19x4374])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0167 : Tree := (.leaf [o19x4314,o19x2891,o19x4374])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0168 : Tree := (.split
    [o19x4331,o19x4315,o19x4399,o19x4396,o19x4673,o19x4328] q19x5f5_part_0164 q19x5f5_part_0165
    q19x5f5_part_0166 q19x5f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0169 : Tree := (.split [o19x2816, o19x3032, o19x2566,
    o19x2861, o19x4301, o19x4394, o19x4401, o19x4371,
   o19x2908, o19x2826, o19x4372, o19x4670, o19x2830, o19x3053, o19x4306, o19x4404, o19x3200,
   o19x2880, o19x4326, o19x2671, o19x4342, o19x3358, o19x4415, o19x4659, o19x3355, o19x4434,
   o19x4436, o19x4384, o19x4571, o19x4408] q19x5f5_part_0157 q19x5f5_part_0162 q19x5f5_part_0163
    q19x5f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0170 : Tree := (.leaf [o19x2908, o19x4415,
   o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0172 : Tree := (.leaf [o19x4315,o19x4415,o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0173 : Tree := (.leaf [o19x4315,o19x4415,o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0174 : Tree := (.split [o19x2816,
   o19x4430, o19x3172, o19x4600, o19x4572, o19x2735, o19x4381] q19x5f5_part_0170 q19x5f5_part_0171
    q19x5f5_part_0172 q19x5f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0176 : Tree := (.leaf [o19x4242,o19x4560])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0177 : Tree := (.leaf [o19x2816,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0178 : Tree := (.leaf [o19x2816,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0179 : Tree := (.split
    [o19x4411,o19x4558,o19x4374,o19x3172,o19x4600,o19x4599,o19x2683] q19x5f5_part_0175
    q19x5f5_part_0176 q19x5f5_part_0177 q19x5f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0181 : Tree := (.leaf [o19x3172])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0182 : Tree := (.leaf [o19x4394])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0184 : Tree := (.split
    [o19x2816,o19x4315,o19x4374,o19x4415,o19x3355] q19x5f5_part_0180 q19x5f5_part_0181
    q19x5f5_part_0182 q19x5f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0185 : Tree := (.leaf [o19x3172,o19x4600])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0186 : Tree := (.leaf [o19x3172,o19x4600,o19x4599])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0187 : Tree := (.leaf [o19x4415,o19x3355])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0188 : Tree := (.leaf [o19x3172,o19x4414])
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0189 : Tree := (.split
    [o19x4411,o19x2816,o19x4315,o19x3207,o19x4374] q19x5f5_part_0185 q19x5f5_part_0186
    q19x5f5_part_0187 q19x5f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0190 : Tree := (.split [o19x4399, o19x4396, o19x2885,
    o19x4301, o19x2792, o19x2891, o19x4401, o19x4371,
   o19x2824, o19x4346, o19x2826, o19x4402, o19x4372, o19x3112, o19x2899, o19x4375, o19x2830,
   o19x2831, o19x2841, o19x4404, o19x3094, o19x4363, o19x4328, o19x4406, o19x4413, o19x4598,
   o19x4407, o19x3190, o19x3203, o19x4434, o19x4576, o19x4570, o19x4408] q19x5f5_part_0174
    q19x5f5_part_0179 q19x5f5_part_0184 q19x5f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0191 : Tree := (.split [o19x4392, o19x2693, o19x2750,
    o19x2889, o19x4433, o19x4400, o19x2892, o19x4654,
   o19x2719, o19x2828, o19x4403, o19x4377, o19x2879, o19x4666, o19x3353, o19x4341, o19x3111,
   o19x4405, o19x2904, o19x4420, o19x3349, o19x4667, o19x4668, o19x3327, o19x3099, o19x4261,
   o19x4596, o19x3151, o19x3328, o19x2855, o19x2685, o19x3211, o19x4585] q19x5f5_part_0131
    q19x5f5_part_0152 q19x5f5_part_0169 q19x5f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x5f5_part_0192 : Tree := (.split [] q19x5f5_part_0000 q19x5f5_part_0029
    q19x5f5_part_0110 q19x5f5_part_0191)

/-- Generated certificate tree. -/
noncomputable def q19x5f5 : Tree := q19x5f5_part_0192
theorem okq19x5f5 : (covered 19 dirs19 (2, 5, 5) (0, 0, -1) (1, 1, 0) q19x5f5 |||
  (sunMask% [
      "6844z275/2e001c0188z948/4z322/1z149/1z365/2462c000119800480000001z26/8c9400000",
      "080000cz31/2800000088a0000az31/100000004000002z32/8022z53/22z37/4z13/8z43/8500",
      "080000004z41/4z35/100000080001002048z24/24z13/4z51/204z25/2z150/6000000004z69/",
      "202000008000008z29/90000000002z99/8z50/8z51/4z86/1z15/1z26/9100000044z10/1cz28",
      "/c0102z81/804000c0400003z40/8z19/4406z20/2010000000001c000000018z53/813z20/26z",
      "13/401z29/21z11/8z83/20100ez10/7z172/1z17/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
