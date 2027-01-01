/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x5f3` for the tripleq23x5face3 case. -/
noncomputable def q23x5f3_part_0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0002 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0003 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0004 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0005 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0006 : Tree := (.leaf [o23x5405,o23x5406])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0007 : Tree := (.leaf [o23x5407,o23x5406])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0008 : Tree := (.split [o23x3237, o23x3134, o23x5128,
    o23x2959, o23x5174, o23x4970, o23x3012, o23x3016,
   o23x3348, o23x3091, o23x5191, o23x3919, o23x5403, o23x2985, o23x5404, o23x4985, o23x2999]
    q23x5f3_part_0004 q23x5f3_part_0005 q23x5f3_part_0006 q23x5f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0009 : Tree := (.leaf [o23x3237, o23x4970, o23x3012,
    o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0010 : Tree := (.leaf [o23x3159,o23x3237,o23x4970])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0011 : Tree := (.leaf
    [o23x3159,o23x3237,o23x5129,o23x5188,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0012 : Tree := (.leaf
    [o23x3159,o23x5129,o23x5188,o23x3743,o23x5167])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0013 : Tree := (.split [o23x3335, o23x3134, o23x3438,
    o23x5174, o23x5202, o23x5228, o23x3348, o23x3402,
   o23x2977, o23x3744, o23x3919, o23x3736, o23x5193, o23x5171, o23x5285, o23x5405, o23x5369,
   o23x3445, o23x5406] q23x5f3_part_0009 q23x5f3_part_0010 q23x5f3_part_0011 q23x5f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0014 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0015 : Tree := (.leaf
    [o23x3134,o23x2959,o23x4970,o23x3348,o23x3919,o23x5369])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0016 : Tree := (.leaf
    [o23x5129,o23x3134,o23x3348,o23x3430,o23x5369,o23x3156,o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0017 : Tree := (.leaf [o23x3743,o23x3502,o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0018 : Tree := (.split [o23x5407, o23x3438, o23x5174,
    o23x3012, o23x5408, o23x5228, o23x3402, o23x5409,
   o23x5296, o23x2977, o23x3744, o23x3736, o23x5116, o23x5193, o23x3378, o23x5285, o23x5046,
   o23x5405, o23x3747] q23x5f3_part_0014 q23x5f3_part_0015 q23x5f3_part_0016 q23x5f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0019 : Tree := (.split [o23x5197, o23x3334, o23x5398,
    o23x4991, o23x5370, o23x3390, o23x5155, o23x5010,
   o23x3007, o23x3067, o23x5399, o23x5201, o23x3109, o23x5212, o23x5400, o23x5001, o23x3069,
   o23x5002, o23x3071, o23x3349, o23x3365, o23x3725, o23x3368, o23x3939, o23x3077, o23x3727,
   o23x5203, o23x3467, o23x5401, o23x3047, o23x4982, o23x3730, o23x3746, o23x3755, o23x5402,
   o23x2996, o23x4987, o23x3748] q23x5f3_part_0003 q23x5f3_part_0008 q23x5f3_part_0013
    q23x5f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0020 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0021 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0022 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0023 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0024 : Tree := (.leaf
    [o23x5174,o23x5010,o23x3743,o23x5228,o23x5409,o23x5193,o23x3730])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0025 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0026 : Tree := (.split [o23x3438, o23x3067, o23x5212,
    o23x3069, o23x5002, o23x3751, o23x3071, o23x3349,
   o23x3402, o23x3365, o23x5116, o23x3077, o23x3378, o23x5401, o23x3047, o23x4982, o23x5405,
   o23x5412, o23x3748] q23x5f3_part_0022 q23x5f3_part_0023 q23x5f3_part_0024 q23x5f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0027 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0028 : Tree := (.split [o23x5197, o23x3334, o23x5398,
    o23x5407, o23x5182, o23x4991, o23x3390, o23x5155,
   o23x3012, o23x3052, o23x3475, o23x5012, o23x2964, o23x3109, o23x5408, o23x5296, o23x3744,
   o23x3736, o23x3738, o23x3816, o23x5410, o23x5411, o23x5285, o23x3746, o23x3502, o23x5046,
   o23x3755, o23x5402, o23x3756, o23x3156, o23x5406] q23x5f3_part_0020 q23x5f3_part_0021
    q23x5f3_part_0026 q23x5f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0029 : Tree := (.split [o23x3412, o23x5187, o23x4999,
    o23x3064, o23x3164, o23x3104, o23x4971, o23x5011,
   o23x5386, o23x3708, o23x3709, o23x3416, o23x3345, o23x5387, o23x3710, o23x3242, o23x5388,
   o23x5016, o23x5160, o23x5003, o23x3713, o23x5389, o23x5390, o23x3714, o23x5391, o23x4978,
   o23x5392, o23x5393, o23x3715, o23x5291, o23x3716, o23x5394, o23x3922, o23x5198, o23x5395,
   o23x5396, o23x5397, o23x3718, o23x4984, o23x5018] q23x5f3_part_0001 q23x5f3_part_0002
    q23x5f3_part_0019 q23x5f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0030 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0031 : Tree := (.leaf [o23x5006, o23x5174, o23x5011,
    o23x3067, o23x3052, o23x5012, o23x3069, o23x5002,
   o23x3398, o23x5003, o23x3766, o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0032 : Tree := (.leaf [o23x5129, o23x5006, o23x5174,
    o23x5011, o23x3340, o23x3067, o23x3069, o23x5002,
   o23x3398, o23x5003, o23x3379, o23x3866])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0033 : Tree := (.leaf
    [o23x5129,o23x5154,o23x5174,o23x3340,o23x3398,o23x5261,o23x3766,o23x3379,o23x3866])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0034 : Tree := (.split [o23x5407,
   o23x3772, o23x5421, o23x3475, o23x3393, o23x5408, o23x5228, o23x2974, o23x5125, o23x3714,
   o23x3455, o23x3788, o23x5193, o23x5410, o23x5249, o23x5397, o23x3718, o23x4984, o23x5018]
    q23x5f3_part_0030 q23x5f3_part_0031 q23x5f3_part_0032 q23x5f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0035 : Tree := (.leaf [o23x5407,
   o23x5421, o23x3052, o23x5012, o23x4984, o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0036 : Tree := (.leaf
    [o23x5407,o23x5010,o23x3007,o23x3153,o23x3047,o23x4984,o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0037 : Tree := (.leaf [o23x3335,o23x3296,o23x5010,o23x5423])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0038 : Tree := (.leaf
    [o23x3296,o23x5421,o23x5103,o23x3455,o23x4984])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0039 : Tree := (.split [o23x5129, o23x5006, o23x5174,
    o23x5011, o23x3067, o23x3475, o23x3393, o23x5408,
   o23x5228, o23x3069, o23x5002, o23x3398, o23x3071, o23x5003, o23x2974, o23x3900, o23x3714,
   o23x3939, o23x5422, o23x3467, o23x5193, o23x5008, o23x3447, o23x5018] q23x5f3_part_0035
    q23x5f3_part_0036 q23x5f3_part_0037 q23x5f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0040 : Tree := (.leaf [o23x5089, o23x3340, o23x3475,
   o23x5408, o23x5002, o23x2974, o23x5125, o23x3788])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0041 : Tree := (.leaf
    [o23x5010,o23x3475,o23x3348,o23x5002,o23x3447,o23x5219])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0042 : Tree := (.leaf
    [o23x5089,o23x3340,o23x3348,o23x5002,o23x2977,o23x5219])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0043 : Tree := (.leaf
    [o23x5089,o23x5057,o23x3340,o23x3475,o23x5125,o23x3788])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0044 : Tree := (.split [o23x5129, o23x5006, o23x5174,
    o23x3296, o23x5011, o23x3776, o23x3067, o23x5421,
   o23x5103, o23x3393, o23x5228, o23x3069, o23x3398, o23x5424, o23x5003, o23x3714, o23x3939,
   o23x3455, o23x5170, o23x5193, o23x5223, o23x5018] q23x5f3_part_0040 q23x5f3_part_0041
    q23x5f3_part_0042 q23x5f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0045 : Tree := (.leaf [o23x3049, o23x5154, o23x5408,
   o23x3823, o23x2974])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0046 : Tree := (.leaf
    [o23x3067,o23x5408,o23x3069,o23x5003,o23x2974,o23x3714,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0047 : Tree := (.leaf
    [o23x5089,o23x5154,o23x5057,o23x3067,o23x3424,o23x5003,o23x3374,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0048 : Tree := (.leaf
    [o23x3049,o23x5154,o23x5057,o23x3424,o23x3823])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0049 : Tree := (.split [o23x5129, o23x5174, o23x3296,
    o23x5011, o23x3340, o23x3776, o23x5421, o23x3475,
   o23x5103, o23x3393, o23x5228, o23x3398, o23x5424, o23x5125, o23x5261, o23x3939, o23x3455,
   o23x3788, o23x5193, o23x5410, o23x3866, o23x3763] q23x5f3_part_0045 q23x5f3_part_0046
    q23x5f3_part_0047 q23x5f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0050 : Tree := (.split [o23x3051, o23x5182, o23x4991,
    o23x3390, o23x4971, o23x3417, o23x5417,
   o23x5388, o23x5016, o23x3751, o23x5160, o23x5418, o23x3713, o23x3936, o23x3430, o23x3715,
   o23x5198, o23x5419, o23x5420, o23x3755, o23x5402, o23x3756, o23x5412] q23x5f3_part_0034
    q23x5f3_part_0039 q23x5f3_part_0044 q23x5f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0051 : Tree := (.leaf [o23x5408, o23x3077, o23x3047,
    o23x4984])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0052 : Tree := (.leaf [o23x3159,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0053 : Tree := (.leaf [o23x3159,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0054 : Tree := (.leaf [o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0055 : Tree := (.split [o23x5182, o23x3007,
   o23x5016, o23x3713, o23x3153, o23x3714] q23x5f3_part_0051 q23x5f3_part_0052 q23x5f3_part_0053
    q23x5f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0056 : Tree := (.leaf [o23x5001,
   o23x3713, o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0057 : Tree := (.leaf [o23x5001,o23x3713,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0058 : Tree := (.leaf [o23x3237,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0059 : Tree := (.leaf [o23x3713,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0060 : Tree := (.split [o23x3159, o23x3134, o23x3007,
    o23x5016, o23x3919, o23x3714, o23x5395] q23x5f3_part_0056 q23x5f3_part_0057 q23x5f3_part_0058
    q23x5f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0061 : Tree := (.leaf [o23x5182, o23x5016,
   o23x3714])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0062 : Tree := (.leaf [o23x3338,o23x5016])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0063 : Tree := (.leaf [o23x5182,o23x5001])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0064 : Tree := (.leaf [o23x5182,o23x5016])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0065 : Tree := (.split [o23x3159, o23x3237, o23x3134,
    o23x3713, o23x5216, o23x3382] q23x5f3_part_0061 q23x5f3_part_0062 q23x5f3_part_0063
    q23x5f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0066 : Tree := (.leaf [o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0067 : Tree := (.leaf [o23x3159,o23x3007,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0068 : Tree := (.leaf [o23x3237,o23x3153,o23x3374,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0069 : Tree := (.leaf [o23x5089,o23x3340,o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0070 : Tree := (.split
    [o23x5182,o23x5016,o23x3713,o23x3714,o23x5219] q23x5f3_part_0066 q23x5f3_part_0067
    q23x5f3_part_0068 q23x5f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0071 : Tree := (.split [o23x4999, o23x5398, o23x5129,
    o23x3335, o23x4991, o23x3390, o23x5174, o23x3296,
   o23x5010, o23x5011, o23x3067, o23x3709, o23x3448, o23x5228, o23x5400, o23x3348, o23x3069,
   o23x5002, o23x3398, o23x3751, o23x3071, o23x5160, o23x5003, o23x5167, o23x3725, o23x2977,
   o23x3939, o23x3430, o23x3727, o23x5170, o23x3467, o23x5193, o23x3715, o23x5198, o23x5425,
   o23x3447, o23x5402, o23x5223, o23x5426, o23x5018, o23x3445] q23x5f3_part_0055 q23x5f3_part_0060
    q23x5f3_part_0065 q23x5f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0072 : Tree := (.leaf [o23x5128, o23x5010, o23x3424,
   o23x5016, o23x5418, o23x3714, o23x3455])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0073 : Tree := (.leaf
    [o23x5010,o23x5016,o23x3261,o23x5216,o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0074 : Tree := (.leaf
    [o23x3333,o23x5128,o23x5010,o23x3424,o23x3455,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0075 : Tree := (.leaf
    [o23x3333,o23x5128,o23x3424,o23x5016,o23x5418,o23x3455])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0076 : Tree := (.split [o23x4991, o23x5057, o23x3069,
    o23x5002] q23x5f3_part_0072 q23x5f3_part_0073 q23x5f3_part_0074 q23x5f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0077 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0078 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0079 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0080 : Tree := (.leaf [o23x3424])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0081 : Tree := (.split
    [o23x3159,o23x4991,o23x5010,o23x5001,o23x3069,o23x5002,o23x5216] q23x5f3_part_0077
    q23x5f3_part_0078 q23x5f3_part_0079 q23x5f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0082 : Tree := (.leaf [o23x5010, o23x3424,
   o23x3464, o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0083 : Tree := (.leaf [o23x5000,o23x5010,o23x3424,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0084 : Tree := (.leaf [o23x5010,o23x3424,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0085 : Tree := (.leaf [o23x3424,o23x3464,o23x5194])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0086 : Tree := (.split [o23x3159, o23x3333, o23x5057,
    o23x3069, o23x5002, o23x3071] q23x5f3_part_0082 q23x5f3_part_0083 q23x5f3_part_0084
    q23x5f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0087 : Tree := (.leaf [o23x5016, o23x3071, o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0088 : Tree := (.leaf [o23x5002,o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0089 : Tree := (.leaf [o23x5002,o23x3071,o23x5196])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0090 : Tree := (.leaf [o23x3459,o23x5418,o23x3695])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0091 : Tree := (.split [o23x3333, o23x5089, o23x5128,
    o23x5057, o23x3424, o23x3069, o23x5191, o23x3464,
   o23x3455, o23x5194] q23x5f3_part_0087 q23x5f3_part_0088 q23x5f3_part_0089 q23x5f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0092 : Tree := (.split [o23x3237, o23x4999, o23x3051,
    o23x5129, o23x3335, o23x5182, o23x3390, o23x5174,
   o23x3296, o23x5011, o23x5156, o23x3067, o23x3709, o23x3393, o23x3417, o23x5228, o23x3348,
   o23x3398, o23x5190, o23x5160, o23x5003, o23x3713, o23x2977, o23x3239, o23x3939, o23x3430,
   o23x5170, o23x3374, o23x3467, o23x5193, o23x5198, o23x5219, o23x3755, o23x5018, o23x5423]
    q23x5f3_part_0076 q23x5f3_part_0081 q23x5f3_part_0086 q23x5f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0093 : Tree := (.leaf [o23x3386, o23x3049, o23x3866,
   o23x3407, o23x3763])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0094 : Tree := (.leaf
    [o23x4991,o23x5003,o23x3715,o23x3866,o23x5426,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0095 : Tree := (.leaf [o23x3386,o23x3049,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0096 : Tree := (.leaf [o23x3386,o23x3049,o23x3866,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0097 : Tree := (.split [o23x5154, o23x3390, o23x3823,
   o23x3936, o23x3374, o23x5240, o23x5198, o23x5402] q23x5f3_part_0093 q23x5f3_part_0094
    q23x5f3_part_0095 q23x5f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0098 : Tree := (.leaf [o23x3069, o23x3374, o23x5240,
    o23x3715])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0099 : Tree := (.leaf
    [o23x4999,o23x3069,o23x5002,o23x3071,o23x2977,o23x3714,o23x5223])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0100 : Tree := (.leaf
    [o23x3333,o23x3237,o23x4999,o23x5154,o23x3069,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0101 : Tree := (.leaf [o23x5154,o23x3374,o23x5240])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0102 : Tree := (.split [o23x4991, o23x3390, o23x3348,
    o23x5003, o23x3936, o23x5170, o23x5198, o23x5402,
   o23x5426, o23x5018] q23x5f3_part_0098 q23x5f3_part_0099 q23x5f3_part_0100 q23x5f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0103 : Tree := (.leaf [o23x3386, o23x3936, o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0104 : Tree := (.leaf [o23x4999,o23x3936,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0105 : Tree := (.leaf [o23x3386,o23x5126,o23x5115,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0106 : Tree := (.leaf [o23x3386,o23x5126,o23x5115,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0107 : Tree := (.split [o23x3459, o23x3333, o23x3237,
    o23x5154, o23x3390, o23x3341, o23x5157, o23x3344,
   o23x3348, o23x5003, o23x5170] q23x5f3_part_0103 q23x5f3_part_0104 q23x5f3_part_0105
    q23x5f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0109 : Tree := (.leaf [o23x3348])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0110 : Tree := (.leaf [o23x3348,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0112 : Tree := (.split
    [o23x3386,o23x3459,o23x3333,o23x3049,o23x3433,o23x5126,o23x5115,o23x3374] q23x5f3_part_0108
    q23x5f3_part_0109 q23x5f3_part_0110 q23x5f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0113 : Tree := (.split [o23x5089, o23x3051, o23x5129,
    o23x5128, o23x5182, o23x5174, o23x3296, o23x5057,
   o23x5011, o23x3340, o23x3776, o23x5156, o23x3067, o23x5421, o23x5103, o23x3417, o23x5417,
   o23x3424, o23x3398, o23x5016, o23x3751, o23x5424, o23x5160, o23x5418, o23x3471, o23x3464,
   o23x3317, o23x3939, o23x3430, o23x3455, o23x5193] q23x5f3_part_0097 q23x5f3_part_0102
    q23x5f3_part_0107 q23x5f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0114 : Tree := (.split [o23x5183, o23x5197, o23x5187,
    o23x3334, o23x3064, o23x3104, o23x3438, o23x5155,
   o23x5386, o23x5399, o23x3416, o23x5201, o23x3109, o23x3345, o23x3741, o23x5413, o23x3742,
   o23x3743, o23x5189, o23x3349, o23x5414, o23x3402, o23x5409, o23x5390, o23x5296, o23x3365,
   o23x3369, o23x3744, o23x3465, o23x3736, o23x5415, o23x5116, o23x3728, o23x5203, o23x5401,
   o23x5195, o23x5285, o23x3746, o23x3502, o23x5405, o23x5416, o23x3329, o23x5208, o23x3747,
   o23x3748] q23x5f3_part_0050 q23x5f3_part_0071 q23x5f3_part_0092 q23x5f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0115 : Tree := (.leaf [o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0116 : Tree := (.leaf [o23x3814,o23x3025])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0117 : Tree := (.leaf [o23x3814])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0118 : Tree := (.leaf [o23x3814,o23x3025])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0119 : Tree := (.split [o23x3001, o23x2950, o23x3590,
    o23x3769, o23x5150,
   o23x5038, o23x5440, o23x5342, o23x3762, o23x3616, o23x3509, o23x3821, o23x3816, o23x5043]
    q23x5f3_part_0115 q23x5f3_part_0116 q23x5f3_part_0117 q23x5f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0120 : Tree := (.leaf [o23x3001, o23x2950,
   o23x3295, o23x3590, o23x3822, o23x5003, o23x3025, o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0121 : Tree := (.leaf
    [o23x5183,o23x5187,o23x5155,o23x3822,o23x3573,o23x5003])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0122 : Tree := (.leaf [o23x5183,o23x5187,o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0123 : Tree := (.leaf
    [o23x2950,o23x3295,o23x5150,o23x3298,o23x5245,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0124 : Tree := (.split [o23x3772, o23x3814, o23x3769,
    o23x4972, o23x5038, o23x5441, o23x5272, o23x5342,
   o23x3762, o23x5442, o23x3821, o23x3816, o23x5291, o23x5046] q23x5f3_part_0120 q23x5f3_part_0121
    q23x5f3_part_0122 q23x5f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0125 : Tree := (.leaf [o23x2950, o23x5150, o23x5038,
    o23x3762,
   o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0126 : Tree := (.leaf [o23x5183,o23x5187])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0127 : Tree := (.leaf [o23x5183,o23x5187])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0128 : Tree := (.leaf
    [o23x3459,o23x5150,o23x5038,o23x3568,o23x5062,o23x3762,o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0129 : Tree := (.split [o23x3295, o23x3772, o23x3814,
    o23x3769, o23x3298, o23x3741, o23x3819, o23x3713,
   o23x3509, o23x5442, o23x5291, o23x3379] q23x5f3_part_0125 q23x5f3_part_0126 q23x5f3_part_0127
    q23x5f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0130 : Tree := (.leaf [o23x3590, o23x3769, o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0131 : Tree := (.leaf [o23x3590,o23x3769,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0132 : Tree := (.leaf [o23x3769,o23x3568,o23x5062,o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0133 : Tree := (.leaf [o23x3590,o23x5443,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0134 : Tree := (.split [o23x2950, o23x3522, o23x3295,
    o23x3814, o23x5150, o23x3273, o23x5342, o23x3762,
   o23x3616, o23x5334, o23x3509, o23x3821] q23x5f3_part_0130 q23x5f3_part_0131 q23x5f3_part_0132
    q23x5f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0135 : Tree := (.split [o23x5286,
   o23x5197, o23x5034, o23x3702, o23x5270, o23x3477, o23x5152, o23x3520, o23x3571, o23x3794,
   o23x3795, o23x3277, o23x3478, o23x5436, o23x2964, o23x3344, o23x3424, o23x3479, o23x5141,
   o23x3081, o23x5207, o23x5344, o23x3825, o23x5186, o23x5298, o23x3879, o23x5274, o23x3075,
   o23x3886, o23x3807, o23x5437, o23x5410, o23x3407, o23x5438, o23x5439, o23x5278, o23x3812,
   o23x5299, o23x3756, o23x3292] q23x5f3_part_0119 q23x5f3_part_0124 q23x5f3_part_0129
    q23x5f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0136 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0137 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0139 : Tree := (.leaf [o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0140 : Tree := (.split [o23x3035, o23x5034,
   o23x3520, o23x3571, o23x5189, o23x5438] q23x5f3_part_0136 q23x5f3_part_0137 q23x5f3_part_0138
    q23x5f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0141 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0142 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0143 : Tree := (.leaf
    [o23x3104,o23x5408,o23x3365,o23x3714,o23x5203])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0144 : Tree := (.leaf [o23x3035,o23x3807,o23x3812])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0145 : Tree := (.split [o23x3064, o23x4991, o23x3571,
    o23x3393, o23x3416, o23x3743, o23x5189, o23x5160,
   o23x2974, o23x3936, o23x5390, o23x5446, o23x3715, o23x5198, o23x3746, o23x4984, o23x5402,
   o23x3292] q23x5f3_part_0141 q23x5f3_part_0142 q23x5f3_part_0143 q23x5f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0146 : Tree := (.leaf [o23x3702, o23x3433, o23x4991,
    o23x3807, o23x3407, o23x4984, o23x3292])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0147 : Tree := (.leaf
    [o23x4991,o23x3104,o23x5174,o23x3571,o23x5228,o23x5390,o23x3365,o23x3715])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0148 : Tree := (.leaf
    [o23x3433,o23x4991,o23x5174,o23x5057,o23x5228,o23x3365,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0149 : Tree := (.leaf
    [o23x3386,o23x5128,o23x3433,o23x5174,o23x5271,o23x3478,o23x3365,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0150 : Tree := (.split [o23x3064, o23x5447, o23x5448,
    o23x3393, o23x3416, o23x3424, o23x5413, o23x3743,
   o23x5189, o23x5160, o23x3936, o23x3464, o23x3317, o23x5198, o23x5439, o23x3746, o23x3812,
   o23x5402] q23x5f3_part_0146 q23x5f3_part_0147 q23x5f3_part_0148 q23x5f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0151 : Tree := (.leaf [o23x3035, o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0152 : Tree := (.leaf [o23x5286,o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0153 : Tree := (.leaf
    [o23x3386,o23x3064,o23x5127,o23x5174,o23x5189,o23x3313,o23x3746])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0154 : Tree := (.leaf [o23x5286,o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0155 : Tree := (.split [o23x3295, o23x3702, o23x3433,
    o23x5271, o23x3393, o23x3478, o23x3416, o23x3424,
   o23x3743, o23x3464, o23x3317, o23x3865, o23x3807, o23x5437, o23x3407, o23x5438, o23x5439]
    q23x5f3_part_0151 q23x5f3_part_0152 q23x5f3_part_0153 q23x5f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0156 : Tree := (.split [o23x5183, o23x5197, o23x5187,
    o23x3334, o23x3772, o23x3438, o23x5155, o23x3769,
   o23x3822, o23x5103, o23x2964, o23x3345, o23x3741, o23x3823, o23x3402, o23x5279, o23x2979,
   o23x3736, o23x2984, o23x5410, o23x3379, o23x5008, o23x5249, o23x5419, o23x5285, o23x3502,
   o23x3755, o23x5405, o23x3756, o23x5444, o23x5412, o23x5445] q23x5f3_part_0140 q23x5f3_part_0145
    q23x5f3_part_0150 q23x5f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0157 : Tree := (.leaf [o23x5286, o23x5299])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0158 : Tree := (.leaf
    [o23x5197,o23x3064,o23x5189,o23x3746,o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0159 : Tree := (.leaf
    [o23x5197,o23x3064,o23x5189,o23x5166,o23x3365])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0160 : Tree := (.leaf [o23x5286,o23x5263])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0161 : Tree := (.split [o23x5407, o23x3769, o23x3822,
    o23x5271, o23x3301,
   o23x5436, o23x2964, o23x5388, o23x3313, o23x5410, o23x5285] q23x5f3_part_0157 q23x5f3_part_0158
    q23x5f3_part_0159 q23x5f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0162 : Tree := (.leaf [o23x5271, o23x3313, o23x5198,
    o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0163 : Tree := (.leaf [o23x5198,o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0164 : Tree := (.leaf [o23x5089,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0165 : Tree := (.leaf [o23x5271,o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0166 : Tree := (.split [o23x5197, o23x3064, o23x3390,
    o23x3769, o23x2964, o23x5189, o23x5166, o23x3365,
   o23x5410, o23x5285] q23x5f3_part_0162 q23x5f3_part_0163 q23x5f3_part_0164 q23x5f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0167 : Tree := (.leaf [o23x5266])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0168 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0169 : Tree := (.leaf [o23x3459,o23x5055])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0170 : Tree := (.leaf [o23x3459,o23x5266])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0171 : Tree := (.split [o23x5197, o23x5089, o23x5129,
    o23x3064, o23x5126, o23x5111, o23x5189, o23x3313,
   o23x5166, o23x5285] q23x5f3_part_0167 q23x5f3_part_0168 q23x5f3_part_0169 q23x5f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0172 : Tree := (.leaf [o23x3512, o23x5153,
   o23x3822, o23x5143, o23x5108, o23x5201, o23x5449])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0173 : Tree := (.leaf
    [o23x3064,o23x3512,o23x5201,o23x5189,o23x5285])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0174 : Tree := (.leaf [o23x3459,o23x5089,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0175 : Tree := (.leaf
    [o23x3459,o23x5153,o23x5226,o23x3494,o23x5109])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0176 : Tree := (.split [o23x5407, o23x3389, o23x5126,
    o23x5157, o23x3301, o23x3277, o23x5104, o23x5110,
   o23x5111, o23x5144, o23x3313, o23x5166, o23x3365, o23x5266] q23x5f3_part_0172 q23x5f3_part_0173
    q23x5f3_part_0174 q23x5f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0177 : Tree := (.split [o23x5183, o23x3386, o23x5187,
    o23x3334, o23x3433, o23x5127, o23x3438, o23x5174,
   o23x5155, o23x3298, o23x5103, o23x3393, o23x3478, o23x3416, o23x3345, o23x3741, o23x3819,
   o23x3424, o23x3742, o23x3743, o23x5207, o23x3402, o23x5296, o23x3931, o23x3464, o23x3465,
   o23x3317, o23x3370, o23x5437, o23x3374, o23x3519, o23x5082, o23x3379, o23x3407, o23x3502,
   o23x5405, o23x3812, o23x5412] q23x5f3_part_0161 q23x5f3_part_0166 q23x5f3_part_0171
    q23x5f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0178 : Tree := (.leaf [o23x5197, o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0179 : Tree := (.leaf [o23x5197,o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0180 : Tree := (.leaf [o23x5339])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0181 : Tree := (.leaf [o23x5197])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0182 : Tree := (.split [o23x5286, o23x3522, o23x3459,
    o23x5034, o23x5150, o23x5143, o23x5443, o23x5278] q23x5f3_part_0178 q23x5f3_part_0179
    q23x5f3_part_0180 q23x5f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0183 : Tree := (.leaf [o23x5197,
   o23x5143])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0184 : Tree := (.leaf [o23x5187,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0185 : Tree := (.leaf [o23x5187,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0186 : Tree := (.leaf [o23x5143])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0187 : Tree := (.split [o23x5183, o23x5286, o23x5034,
    o23x5150, o23x3321, o23x2987, o23x5410] q23x5f3_part_0183 q23x5f3_part_0184 q23x5f3_part_0185
    q23x5f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0188 : Tree := (.leaf [o23x5034, o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0189 : Tree := (.leaf [o23x5187,o23x5155,o23x5126])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0190 : Tree := (.leaf [o23x3459,o23x5187,o23x5126,o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0191 : Tree := (.leaf
    [o23x3459,o23x5034,o23x5155,o23x5126,o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0192 : Tree := (.split [o23x5183, o23x5286, o23x3334,
    o23x5174, o23x3296, o23x5150, o23x5143, o23x5108] q23x5f3_part_0188 q23x5f3_part_0189
    q23x5f3_part_0190 q23x5f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0193 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0195 : Tree := (.leaf [o23x5126])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0196 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0197 : Tree := (.split [o23x5286, o23x3522, o23x3459,
    o23x5034, o23x5226, o23x5150, o23x3494, o23x5143,
   o23x3417, o23x5443] q23x5f3_part_0193 q23x5f3_part_0194 q23x5f3_part_0195 q23x5f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0198 : Tree := (.split [o23x3386, o23x5407, o23x5182,
    o23x3814, o23x5137, o23x5270, o23x3477, o23x3433,
   o23x5153, o23x5127, o23x3438, o23x3298, o23x5271, o23x3301, o23x3277, o23x3478, o23x3416,
   o23x3496, o23x3344, o23x5280, o23x3568, o23x3819, o23x3424, o23x3479, o23x5281, o23x5141,
   o23x5213, o23x5245, o23x3509, o23x3482, o23x5298, o23x3879, o23x3087, o23x3313, o23x3931,
   o23x5295, o23x3464, o23x3516, o23x5450, o23x3317, o23x3370, o23x3807, o23x5437, o23x5451,
   o23x5291, o23x5082, o23x3379, o23x3407, o23x5293, o23x3810, o23x5284, o23x3812, o23x5299]
    q23x5f3_part_0182 q23x5f3_part_0187 q23x5f3_part_0192 q23x5f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0199 : Tree := (.split [o23x3049, o23x3051, o23x5427,
    o23x3780, o23x5154, o23x5428, o23x3340, o23x5156,
   o23x5421, o23x3475, o23x3492, o23x5399, o23x3497, o23x3781, o23x5417, o23x5158, o23x3761,
   o23x5016, o23x3782, o23x5294, o23x3751, o23x5424, o23x5418, o23x5273, o23x3783, o23x5429,
   o23x5430, o23x5431, o23x5162, o23x5301, o23x3784, o23x5432, o23x3785, o23x5282, o23x5125,
   o23x5184, o23x3744, o23x3455, o23x5433, o23x5434, o23x3728, o23x3788, o23x3442, o23x3474,
   o23x5193, o23x3789, o23x5401, o23x3866, o23x5195, o23x5435, o23x3792] q23x5f3_part_0135
    q23x5f3_part_0156 q23x5f3_part_0177 q23x5f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x5f3_part_0200 : Tree := (.split [] q23x5f3_part_0000 q23x5f3_part_0029
    q23x5f3_part_0114 q23x5f3_part_0199)

/-- Generated certificate tree. -/
noncomputable def q23x5f3 : Tree := q23x5f3_part_0200
theorem okq23x5f3 : (covered 23 dirs23 (2, 5, 5) (0, -1, 0) (1, 0, 1) q23x5f3 |||
  (sunMask% [
      "1z142/1z22/102001z497/8z220/1z39/2z416/1z27/2z675/1z27/801z54/6040020c1081821z",
      "20/4000008z11/1z15/40010a0c188183z21/43881z11/811z15/608002080081001z23/8z78/4",
      "z73/1z165/84z24/22z18/1001z19/84z25/8000000002000000000100604z17/181z31/102z15",
      "/810404400024c20098780000000003z10/43c02z12/18400000000089000640002480009z12/2",
      "z33/b24000c1000448002480009z12/22z10/8z34/41z20/4001000004080001z92/1408282040",
      "08000000801z24/14z12/80000000001000400003z15/140810001000004z29/1100000dz22/4z",
      "133/2042z12/10010800000000200100000001000a0008z26/1000004z27/2040az27/40000000",
      "08z236/108000040008z20/42z35/10908104040040008z13/210200000000408z19/c200010a0",
      "0005z22/4z83/1z13/2z84/24400000000880080000000018z10/112z14/2z18/44z20/11z18/2",
      "4005100000cz15/44z20/9z16/80000001z39/1844z14/2110220000000002z36/804z14/20082",
      "b000000000az148/10402z21/804z19/2z164/40004z59/900104800048z16/280000000002008",
      "z19/4202440000004044z20/13z22/320004c40"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
