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
noncomputable def q23x5f3Part0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0002 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0003 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0004 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0005 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0006 : Tree := (.leaf [o23x5405,o23x5406])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0007 : Tree := (.leaf [o23x5407,o23x5406])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0008 : Tree := (.split [o23x3237, o23x3134, o23x5128,
    o23x2959, o23x5174, o23x4970, o23x3012, o23x3016,
   o23x3348, o23x3091, o23x5191, o23x3919, o23x5403, o23x2985, o23x5404, o23x4985, o23x2999]
    q23x5f3Part0004 q23x5f3Part0005 q23x5f3Part0006 q23x5f3Part0007)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0009 : Tree := (.leaf [o23x3237, o23x4970, o23x3012,
    o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0010 : Tree := (.leaf [o23x3159,o23x3237,o23x4970])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0011 : Tree := (.leaf
    [o23x3159,o23x3237,o23x5129,o23x5188,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0012 : Tree := (.leaf
    [o23x3159,o23x5129,o23x5188,o23x3743,o23x5167])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0013 : Tree := (.split [o23x3335, o23x3134, o23x3438,
    o23x5174, o23x5202, o23x5228, o23x3348, o23x3402,
   o23x2977, o23x3744, o23x3919, o23x3736, o23x5193, o23x5171, o23x5285, o23x5405, o23x5369,
   o23x3445, o23x5406] q23x5f3Part0009 q23x5f3Part0010 q23x5f3Part0011 q23x5f3Part0012)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0014 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0015 : Tree := (.leaf
    [o23x3134,o23x2959,o23x4970,o23x3348,o23x3919,o23x5369])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0016 : Tree := (.leaf
    [o23x5129,o23x3134,o23x3348,o23x3430,o23x5369,o23x3156,o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0017 : Tree := (.leaf [o23x3743,o23x3502,o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0018 : Tree := (.split [o23x5407, o23x3438, o23x5174,
    o23x3012, o23x5408, o23x5228, o23x3402, o23x5409,
   o23x5296, o23x2977, o23x3744, o23x3736, o23x5116, o23x5193, o23x3378, o23x5285, o23x5046,
   o23x5405, o23x3747] q23x5f3Part0014 q23x5f3Part0015 q23x5f3Part0016 q23x5f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0019 : Tree := (.split [o23x5197, o23x3334, o23x5398,
    o23x4991, o23x5370, o23x3390, o23x5155, o23x5010,
   o23x3007, o23x3067, o23x5399, o23x5201, o23x3109, o23x5212, o23x5400, o23x5001, o23x3069,
   o23x5002, o23x3071, o23x3349, o23x3365, o23x3725, o23x3368, o23x3939, o23x3077, o23x3727,
   o23x5203, o23x3467, o23x5401, o23x3047, o23x4982, o23x3730, o23x3746, o23x3755, o23x5402,
   o23x2996, o23x4987, o23x3748] q23x5f3Part0003 q23x5f3Part0008 q23x5f3Part0013
    q23x5f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0020 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0021 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0022 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0023 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0024 : Tree := (.leaf
    [o23x5174,o23x5010,o23x3743,o23x5228,o23x5409,o23x5193,o23x3730])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0025 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0026 : Tree := (.split [o23x3438, o23x3067, o23x5212,
    o23x3069, o23x5002, o23x3751, o23x3071, o23x3349,
   o23x3402, o23x3365, o23x5116, o23x3077, o23x3378, o23x5401, o23x3047, o23x4982, o23x5405,
   o23x5412, o23x3748] q23x5f3Part0022 q23x5f3Part0023 q23x5f3Part0024 q23x5f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0027 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0028 : Tree := (.split [o23x5197, o23x3334, o23x5398,
    o23x5407, o23x5182, o23x4991, o23x3390, o23x5155,
   o23x3012, o23x3052, o23x3475, o23x5012, o23x2964, o23x3109, o23x5408, o23x5296, o23x3744,
   o23x3736, o23x3738, o23x3816, o23x5410, o23x5411, o23x5285, o23x3746, o23x3502, o23x5046,
   o23x3755, o23x5402, o23x3756, o23x3156, o23x5406] q23x5f3Part0020 q23x5f3Part0021
    q23x5f3Part0026 q23x5f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0029 : Tree := (.split [o23x3412, o23x5187, o23x4999,
    o23x3064, o23x3164, o23x3104, o23x4971, o23x5011,
   o23x5386, o23x3708, o23x3709, o23x3416, o23x3345, o23x5387, o23x3710, o23x3242, o23x5388,
   o23x5016, o23x5160, o23x5003, o23x3713, o23x5389, o23x5390, o23x3714, o23x5391, o23x4978,
   o23x5392, o23x5393, o23x3715, o23x5291, o23x3716, o23x5394, o23x3922, o23x5198, o23x5395,
   o23x5396, o23x5397, o23x3718, o23x4984, o23x5018] q23x5f3Part0001 q23x5f3Part0002
    q23x5f3Part0019 q23x5f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0030 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0031 : Tree := (.leaf [o23x5006, o23x5174, o23x5011,
    o23x3067, o23x3052, o23x5012, o23x3069, o23x5002,
   o23x3398, o23x5003, o23x3766, o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0032 : Tree := (.leaf [o23x5129, o23x5006, o23x5174,
    o23x5011, o23x3340, o23x3067, o23x3069, o23x5002,
   o23x3398, o23x5003, o23x3379, o23x3866])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0033 : Tree := (.leaf
    [o23x5129,o23x5154,o23x5174,o23x3340,o23x3398,o23x5261,o23x3766,o23x3379,o23x3866])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0034 : Tree := (.split [o23x5407,
   o23x3772, o23x5421, o23x3475, o23x3393, o23x5408, o23x5228, o23x2974, o23x5125, o23x3714,
   o23x3455, o23x3788, o23x5193, o23x5410, o23x5249, o23x5397, o23x3718, o23x4984, o23x5018]
    q23x5f3Part0030 q23x5f3Part0031 q23x5f3Part0032 q23x5f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0035 : Tree := (.leaf [o23x5407,
   o23x5421, o23x3052, o23x5012, o23x4984, o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0036 : Tree := (.leaf
    [o23x5407,o23x5010,o23x3007,o23x3153,o23x3047,o23x4984,o23x3156])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0037 : Tree := (.leaf [o23x3335,o23x3296,o23x5010,o23x5423])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0038 : Tree := (.leaf
    [o23x3296,o23x5421,o23x5103,o23x3455,o23x4984])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0039 : Tree := (.split [o23x5129, o23x5006, o23x5174,
    o23x5011, o23x3067, o23x3475, o23x3393, o23x5408,
   o23x5228, o23x3069, o23x5002, o23x3398, o23x3071, o23x5003, o23x2974, o23x3900, o23x3714,
   o23x3939, o23x5422, o23x3467, o23x5193, o23x5008, o23x3447, o23x5018] q23x5f3Part0035
    q23x5f3Part0036 q23x5f3Part0037 q23x5f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0040 : Tree := (.leaf [o23x5089, o23x3340, o23x3475,
   o23x5408, o23x5002, o23x2974, o23x5125, o23x3788])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0041 : Tree := (.leaf
    [o23x5010,o23x3475,o23x3348,o23x5002,o23x3447,o23x5219])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0042 : Tree := (.leaf
    [o23x5089,o23x3340,o23x3348,o23x5002,o23x2977,o23x5219])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0043 : Tree := (.leaf
    [o23x5089,o23x5057,o23x3340,o23x3475,o23x5125,o23x3788])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0044 : Tree := (.split [o23x5129, o23x5006, o23x5174,
    o23x3296, o23x5011, o23x3776, o23x3067, o23x5421,
   o23x5103, o23x3393, o23x5228, o23x3069, o23x3398, o23x5424, o23x5003, o23x3714, o23x3939,
   o23x3455, o23x5170, o23x5193, o23x5223, o23x5018] q23x5f3Part0040 q23x5f3Part0041
    q23x5f3Part0042 q23x5f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0045 : Tree := (.leaf [o23x3049, o23x5154, o23x5408,
   o23x3823, o23x2974])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0046 : Tree := (.leaf
    [o23x3067,o23x5408,o23x3069,o23x5003,o23x2974,o23x3714,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0047 : Tree := (.leaf
    [o23x5089,o23x5154,o23x5057,o23x3067,o23x3424,o23x5003,o23x3374,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0048 : Tree := (.leaf
    [o23x3049,o23x5154,o23x5057,o23x3424,o23x3823])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0049 : Tree := (.split [o23x5129, o23x5174, o23x3296,
    o23x5011, o23x3340, o23x3776, o23x5421, o23x3475,
   o23x5103, o23x3393, o23x5228, o23x3398, o23x5424, o23x5125, o23x5261, o23x3939, o23x3455,
   o23x3788, o23x5193, o23x5410, o23x3866, o23x3763] q23x5f3Part0045 q23x5f3Part0046
    q23x5f3Part0047 q23x5f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0050 : Tree := (.split [o23x3051, o23x5182, o23x4991,
    o23x3390, o23x4971, o23x3417, o23x5417,
   o23x5388, o23x5016, o23x3751, o23x5160, o23x5418, o23x3713, o23x3936, o23x3430, o23x3715,
   o23x5198, o23x5419, o23x5420, o23x3755, o23x5402, o23x3756, o23x5412] q23x5f3Part0034
    q23x5f3Part0039 q23x5f3Part0044 q23x5f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0051 : Tree := (.leaf [o23x5408, o23x3077, o23x3047,
    o23x4984])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0052 : Tree := (.leaf [o23x3159,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0053 : Tree := (.leaf [o23x3159,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0054 : Tree := (.leaf [o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0055 : Tree := (.split [o23x5182, o23x3007,
   o23x5016, o23x3713, o23x3153, o23x3714] q23x5f3Part0051 q23x5f3Part0052 q23x5f3Part0053
    q23x5f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0056 : Tree := (.leaf [o23x5001,
   o23x3713, o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0057 : Tree := (.leaf [o23x5001,o23x3713,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0058 : Tree := (.leaf [o23x3237,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0059 : Tree := (.leaf [o23x3713,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0060 : Tree := (.split [o23x3159, o23x3134, o23x3007,
    o23x5016, o23x3919, o23x3714, o23x5395] q23x5f3Part0056 q23x5f3Part0057 q23x5f3Part0058
    q23x5f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0061 : Tree := (.leaf [o23x5182, o23x5016,
   o23x3714])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0062 : Tree := (.leaf [o23x3338,o23x5016])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0063 : Tree := (.leaf [o23x5182,o23x5001])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0064 : Tree := (.leaf [o23x5182,o23x5016])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0065 : Tree := (.split [o23x3159, o23x3237, o23x3134,
    o23x3713, o23x5216, o23x3382] q23x5f3Part0061 q23x5f3Part0062 q23x5f3Part0063
    q23x5f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0066 : Tree := (.leaf [o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0067 : Tree := (.leaf [o23x3159,o23x3007,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0068 : Tree := (.leaf [o23x3237,o23x3153,o23x3374,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0069 : Tree := (.leaf [o23x5089,o23x3340,o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0070 : Tree := (.split
    [o23x5182,o23x5016,o23x3713,o23x3714,o23x5219] q23x5f3Part0066 q23x5f3Part0067
    q23x5f3Part0068 q23x5f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0071 : Tree := (.split [o23x4999, o23x5398, o23x5129,
    o23x3335, o23x4991, o23x3390, o23x5174, o23x3296,
   o23x5010, o23x5011, o23x3067, o23x3709, o23x3448, o23x5228, o23x5400, o23x3348, o23x3069,
   o23x5002, o23x3398, o23x3751, o23x3071, o23x5160, o23x5003, o23x5167, o23x3725, o23x2977,
   o23x3939, o23x3430, o23x3727, o23x5170, o23x3467, o23x5193, o23x3715, o23x5198, o23x5425,
   o23x3447, o23x5402, o23x5223, o23x5426, o23x5018, o23x3445] q23x5f3Part0055 q23x5f3Part0060
    q23x5f3Part0065 q23x5f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0072 : Tree := (.leaf [o23x5128, o23x5010, o23x3424,
   o23x5016, o23x5418, o23x3714, o23x3455])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0073 : Tree := (.leaf
    [o23x5010,o23x5016,o23x3261,o23x5216,o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0074 : Tree := (.leaf
    [o23x3333,o23x5128,o23x5010,o23x3424,o23x3455,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0075 : Tree := (.leaf
    [o23x3333,o23x5128,o23x3424,o23x5016,o23x5418,o23x3455])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0076 : Tree := (.split [o23x4991, o23x5057, o23x3069,
    o23x5002] q23x5f3Part0072 q23x5f3Part0073 q23x5f3Part0074 q23x5f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0077 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0078 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0079 : Tree := (.leaf [o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0080 : Tree := (.leaf [o23x3424])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0081 : Tree := (.split
    [o23x3159,o23x4991,o23x5010,o23x5001,o23x3069,o23x5002,o23x5216] q23x5f3Part0077
    q23x5f3Part0078 q23x5f3Part0079 q23x5f3Part0080)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0082 : Tree := (.leaf [o23x5010, o23x3424,
   o23x3464, o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0083 : Tree := (.leaf [o23x5000,o23x5010,o23x3424,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0084 : Tree := (.leaf [o23x5010,o23x3424,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0085 : Tree := (.leaf [o23x3424,o23x3464,o23x5194])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0086 : Tree := (.split [o23x3159, o23x3333, o23x5057,
    o23x3069, o23x5002, o23x3071] q23x5f3Part0082 q23x5f3Part0083 q23x5f3Part0084
    q23x5f3Part0085)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0087 : Tree := (.leaf [o23x5016, o23x3071, o23x5418])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0088 : Tree := (.leaf [o23x5002,o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0089 : Tree := (.leaf [o23x5002,o23x3071,o23x5196])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0090 : Tree := (.leaf [o23x3459,o23x5418,o23x3695])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0091 : Tree := (.split [o23x3333, o23x5089, o23x5128,
    o23x5057, o23x3424, o23x3069, o23x5191, o23x3464,
   o23x3455, o23x5194] q23x5f3Part0087 q23x5f3Part0088 q23x5f3Part0089 q23x5f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0092 : Tree := (.split [o23x3237, o23x4999, o23x3051,
    o23x5129, o23x3335, o23x5182, o23x3390, o23x5174,
   o23x3296, o23x5011, o23x5156, o23x3067, o23x3709, o23x3393, o23x3417, o23x5228, o23x3348,
   o23x3398, o23x5190, o23x5160, o23x5003, o23x3713, o23x2977, o23x3239, o23x3939, o23x3430,
   o23x5170, o23x3374, o23x3467, o23x5193, o23x5198, o23x5219, o23x3755, o23x5018, o23x5423]
    q23x5f3Part0076 q23x5f3Part0081 q23x5f3Part0086 q23x5f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0093 : Tree := (.leaf [o23x3386, o23x3049, o23x3866,
   o23x3407, o23x3763])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0094 : Tree := (.leaf
    [o23x4991,o23x5003,o23x3715,o23x3866,o23x5426,o23x5018])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0095 : Tree := (.leaf [o23x3386,o23x3049,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0096 : Tree := (.leaf [o23x3386,o23x3049,o23x3866,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0097 : Tree := (.split [o23x5154, o23x3390, o23x3823,
   o23x3936, o23x3374, o23x5240, o23x5198, o23x5402] q23x5f3Part0093 q23x5f3Part0094
    q23x5f3Part0095 q23x5f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0098 : Tree := (.leaf [o23x3069, o23x3374, o23x5240,
    o23x3715])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0099 : Tree := (.leaf
    [o23x4999,o23x3069,o23x5002,o23x3071,o23x2977,o23x3714,o23x5223])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0100 : Tree := (.leaf
    [o23x3333,o23x3237,o23x4999,o23x5154,o23x3069,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0101 : Tree := (.leaf [o23x5154,o23x3374,o23x5240])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0102 : Tree := (.split [o23x4991, o23x3390, o23x3348,
    o23x5003, o23x3936, o23x5170, o23x5198, o23x5402,
   o23x5426, o23x5018] q23x5f3Part0098 q23x5f3Part0099 q23x5f3Part0100 q23x5f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0103 : Tree := (.leaf [o23x3386, o23x3936, o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0104 : Tree := (.leaf [o23x4999,o23x3936,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0105 : Tree := (.leaf [o23x3386,o23x5126,o23x5115,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0106 : Tree := (.leaf [o23x3386,o23x5126,o23x5115,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0107 : Tree := (.split [o23x3459, o23x3333, o23x3237,
    o23x5154, o23x3390, o23x3341, o23x5157, o23x3344,
   o23x3348, o23x5003, o23x5170] q23x5f3Part0103 q23x5f3Part0104 q23x5f3Part0105
    q23x5f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0109 : Tree := (.leaf [o23x3348])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0110 : Tree := (.leaf [o23x3348,o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0112 : Tree := (.split
    [o23x3386,o23x3459,o23x3333,o23x3049,o23x3433,o23x5126,o23x5115,o23x3374] q23x5f3Part0108
    q23x5f3Part0109 q23x5f3Part0110 q23x5f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0113 : Tree := (.split [o23x5089, o23x3051, o23x5129,
    o23x5128, o23x5182, o23x5174, o23x3296, o23x5057,
   o23x5011, o23x3340, o23x3776, o23x5156, o23x3067, o23x5421, o23x5103, o23x3417, o23x5417,
   o23x3424, o23x3398, o23x5016, o23x3751, o23x5424, o23x5160, o23x5418, o23x3471, o23x3464,
   o23x3317, o23x3939, o23x3430, o23x3455, o23x5193] q23x5f3Part0097 q23x5f3Part0102
    q23x5f3Part0107 q23x5f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0114 : Tree := (.split [o23x5183, o23x5197, o23x5187,
    o23x3334, o23x3064, o23x3104, o23x3438, o23x5155,
   o23x5386, o23x5399, o23x3416, o23x5201, o23x3109, o23x3345, o23x3741, o23x5413, o23x3742,
   o23x3743, o23x5189, o23x3349, o23x5414, o23x3402, o23x5409, o23x5390, o23x5296, o23x3365,
   o23x3369, o23x3744, o23x3465, o23x3736, o23x5415, o23x5116, o23x3728, o23x5203, o23x5401,
   o23x5195, o23x5285, o23x3746, o23x3502, o23x5405, o23x5416, o23x3329, o23x5208, o23x3747,
   o23x3748] q23x5f3Part0050 q23x5f3Part0071 q23x5f3Part0092 q23x5f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0115 : Tree := (.leaf [o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0116 : Tree := (.leaf [o23x3814,o23x3025])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0117 : Tree := (.leaf [o23x3814])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0118 : Tree := (.leaf [o23x3814,o23x3025])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0119 : Tree := (.split [o23x3001, o23x2950, o23x3590,
    o23x3769, o23x5150,
   o23x5038, o23x5440, o23x5342, o23x3762, o23x3616, o23x3509, o23x3821, o23x3816, o23x5043]
    q23x5f3Part0115 q23x5f3Part0116 q23x5f3Part0117 q23x5f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0120 : Tree := (.leaf [o23x3001, o23x2950,
   o23x3295, o23x3590, o23x3822, o23x5003, o23x3025, o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0121 : Tree := (.leaf
    [o23x5183,o23x5187,o23x5155,o23x3822,o23x3573,o23x5003])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0122 : Tree := (.leaf [o23x5183,o23x5187,o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0123 : Tree := (.leaf
    [o23x2950,o23x3295,o23x5150,o23x3298,o23x5245,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0124 : Tree := (.split [o23x3772, o23x3814, o23x3769,
    o23x4972, o23x5038, o23x5441, o23x5272, o23x5342,
   o23x3762, o23x5442, o23x3821, o23x3816, o23x5291, o23x5046] q23x5f3Part0120 q23x5f3Part0121
    q23x5f3Part0122 q23x5f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0125 : Tree := (.leaf [o23x2950, o23x5150, o23x5038,
    o23x3762,
   o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0126 : Tree := (.leaf [o23x5183,o23x5187])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0127 : Tree := (.leaf [o23x5183,o23x5187])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0128 : Tree := (.leaf
    [o23x3459,o23x5150,o23x5038,o23x3568,o23x5062,o23x3762,o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0129 : Tree := (.split [o23x3295, o23x3772, o23x3814,
    o23x3769, o23x3298, o23x3741, o23x3819, o23x3713,
   o23x3509, o23x5442, o23x5291, o23x3379] q23x5f3Part0125 q23x5f3Part0126 q23x5f3Part0127
    q23x5f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0130 : Tree := (.leaf [o23x3590, o23x3769, o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0131 : Tree := (.leaf [o23x3590,o23x3769,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0132 : Tree := (.leaf [o23x3769,o23x3568,o23x5062,o23x5134])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0133 : Tree := (.leaf [o23x3590,o23x5443,o23x5043])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0134 : Tree := (.split [o23x2950, o23x3522, o23x3295,
    o23x3814, o23x5150, o23x3273, o23x5342, o23x3762,
   o23x3616, o23x5334, o23x3509, o23x3821] q23x5f3Part0130 q23x5f3Part0131 q23x5f3Part0132
    q23x5f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0135 : Tree := (.split [o23x5286,
   o23x5197, o23x5034, o23x3702, o23x5270, o23x3477, o23x5152, o23x3520, o23x3571, o23x3794,
   o23x3795, o23x3277, o23x3478, o23x5436, o23x2964, o23x3344, o23x3424, o23x3479, o23x5141,
   o23x3081, o23x5207, o23x5344, o23x3825, o23x5186, o23x5298, o23x3879, o23x5274, o23x3075,
   o23x3886, o23x3807, o23x5437, o23x5410, o23x3407, o23x5438, o23x5439, o23x5278, o23x3812,
   o23x5299, o23x3756, o23x3292] q23x5f3Part0119 q23x5f3Part0124 q23x5f3Part0129
    q23x5f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0136 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0137 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0139 : Tree := (.leaf [o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0140 : Tree := (.split [o23x3035, o23x5034,
   o23x3520, o23x3571, o23x5189, o23x5438] q23x5f3Part0136 q23x5f3Part0137 q23x5f3Part0138
    q23x5f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0141 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0142 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0143 : Tree := (.leaf
    [o23x3104,o23x5408,o23x3365,o23x3714,o23x5203])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0144 : Tree := (.leaf [o23x3035,o23x3807,o23x3812])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0145 : Tree := (.split [o23x3064, o23x4991, o23x3571,
    o23x3393, o23x3416, o23x3743, o23x5189, o23x5160,
   o23x2974, o23x3936, o23x5390, o23x5446, o23x3715, o23x5198, o23x3746, o23x4984, o23x5402,
   o23x3292] q23x5f3Part0141 q23x5f3Part0142 q23x5f3Part0143 q23x5f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0146 : Tree := (.leaf [o23x3702, o23x3433, o23x4991,
    o23x3807, o23x3407, o23x4984, o23x3292])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0147 : Tree := (.leaf
    [o23x4991,o23x3104,o23x5174,o23x3571,o23x5228,o23x5390,o23x3365,o23x3715])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0148 : Tree := (.leaf
    [o23x3433,o23x4991,o23x5174,o23x5057,o23x5228,o23x3365,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0149 : Tree := (.leaf
    [o23x3386,o23x5128,o23x3433,o23x5174,o23x5271,o23x3478,o23x3365,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0150 : Tree := (.split [o23x3064, o23x5447, o23x5448,
    o23x3393, o23x3416, o23x3424, o23x5413, o23x3743,
   o23x5189, o23x5160, o23x3936, o23x3464, o23x3317, o23x5198, o23x5439, o23x3746, o23x3812,
   o23x5402] q23x5f3Part0146 q23x5f3Part0147 q23x5f3Part0148 q23x5f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0151 : Tree := (.leaf [o23x3035, o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0152 : Tree := (.leaf [o23x5286,o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0153 : Tree := (.leaf
    [o23x3386,o23x3064,o23x5127,o23x5174,o23x5189,o23x3313,o23x3746])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0154 : Tree := (.leaf [o23x5286,o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0155 : Tree := (.split [o23x3295, o23x3702, o23x3433,
    o23x5271, o23x3393, o23x3478, o23x3416, o23x3424,
   o23x3743, o23x3464, o23x3317, o23x3865, o23x3807, o23x5437, o23x3407, o23x5438, o23x5439]
    q23x5f3Part0151 q23x5f3Part0152 q23x5f3Part0153 q23x5f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0156 : Tree := (.split [o23x5183, o23x5197, o23x5187,
    o23x3334, o23x3772, o23x3438, o23x5155, o23x3769,
   o23x3822, o23x5103, o23x2964, o23x3345, o23x3741, o23x3823, o23x3402, o23x5279, o23x2979,
   o23x3736, o23x2984, o23x5410, o23x3379, o23x5008, o23x5249, o23x5419, o23x5285, o23x3502,
   o23x3755, o23x5405, o23x3756, o23x5444, o23x5412, o23x5445] q23x5f3Part0140 q23x5f3Part0145
    q23x5f3Part0150 q23x5f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0157 : Tree := (.leaf [o23x5286, o23x5299])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0158 : Tree := (.leaf
    [o23x5197,o23x3064,o23x5189,o23x3746,o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0159 : Tree := (.leaf
    [o23x5197,o23x3064,o23x5189,o23x5166,o23x3365])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0160 : Tree := (.leaf [o23x5286,o23x5263])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0161 : Tree := (.split [o23x5407, o23x3769, o23x3822,
    o23x5271, o23x3301,
   o23x5436, o23x2964, o23x5388, o23x3313, o23x5410, o23x5285] q23x5f3Part0157 q23x5f3Part0158
    q23x5f3Part0159 q23x5f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0162 : Tree := (.leaf [o23x5271, o23x3313, o23x5198,
    o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0163 : Tree := (.leaf [o23x5198,o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0164 : Tree := (.leaf [o23x5089,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0165 : Tree := (.leaf [o23x5271,o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0166 : Tree := (.split [o23x5197, o23x3064, o23x3390,
    o23x3769, o23x2964, o23x5189, o23x5166, o23x3365,
   o23x5410, o23x5285] q23x5f3Part0162 q23x5f3Part0163 q23x5f3Part0164 q23x5f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0167 : Tree := (.leaf [o23x5266])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0168 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0169 : Tree := (.leaf [o23x3459,o23x5055])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0170 : Tree := (.leaf [o23x3459,o23x5266])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0171 : Tree := (.split [o23x5197, o23x5089, o23x5129,
    o23x3064, o23x5126, o23x5111, o23x5189, o23x3313,
   o23x5166, o23x5285] q23x5f3Part0167 q23x5f3Part0168 q23x5f3Part0169 q23x5f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0172 : Tree := (.leaf [o23x3512, o23x5153,
   o23x3822, o23x5143, o23x5108, o23x5201, o23x5449])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0173 : Tree := (.leaf
    [o23x3064,o23x3512,o23x5201,o23x5189,o23x5285])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0174 : Tree := (.leaf [o23x3459,o23x5089,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0175 : Tree := (.leaf
    [o23x3459,o23x5153,o23x5226,o23x3494,o23x5109])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0176 : Tree := (.split [o23x5407, o23x3389, o23x5126,
    o23x5157, o23x3301, o23x3277, o23x5104, o23x5110,
   o23x5111, o23x5144, o23x3313, o23x5166, o23x3365, o23x5266] q23x5f3Part0172 q23x5f3Part0173
    q23x5f3Part0174 q23x5f3Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0177 : Tree := (.split [o23x5183, o23x3386, o23x5187,
    o23x3334, o23x3433, o23x5127, o23x3438, o23x5174,
   o23x5155, o23x3298, o23x5103, o23x3393, o23x3478, o23x3416, o23x3345, o23x3741, o23x3819,
   o23x3424, o23x3742, o23x3743, o23x5207, o23x3402, o23x5296, o23x3931, o23x3464, o23x3465,
   o23x3317, o23x3370, o23x5437, o23x3374, o23x3519, o23x5082, o23x3379, o23x3407, o23x3502,
   o23x5405, o23x3812, o23x5412] q23x5f3Part0161 q23x5f3Part0166 q23x5f3Part0171
    q23x5f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0178 : Tree := (.leaf [o23x5197, o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0179 : Tree := (.leaf [o23x5197,o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0180 : Tree := (.leaf [o23x5339])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0181 : Tree := (.leaf [o23x5197])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0182 : Tree := (.split [o23x5286, o23x3522, o23x3459,
    o23x5034, o23x5150, o23x5143, o23x5443, o23x5278] q23x5f3Part0178 q23x5f3Part0179
    q23x5f3Part0180 q23x5f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0183 : Tree := (.leaf [o23x5197,
   o23x5143])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0184 : Tree := (.leaf [o23x5187,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0185 : Tree := (.leaf [o23x5187,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0186 : Tree := (.leaf [o23x5143])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0187 : Tree := (.split [o23x5183, o23x5286, o23x5034,
    o23x5150, o23x3321, o23x2987, o23x5410] q23x5f3Part0183 q23x5f3Part0184 q23x5f3Part0185
    q23x5f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0188 : Tree := (.leaf [o23x5034, o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0189 : Tree := (.leaf [o23x5187,o23x5155,o23x5126])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0190 : Tree := (.leaf [o23x3459,o23x5187,o23x5126,o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0191 : Tree := (.leaf
    [o23x3459,o23x5034,o23x5155,o23x5126,o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0192 : Tree := (.split [o23x5183, o23x5286, o23x3334,
    o23x5174, o23x3296, o23x5150, o23x5143, o23x5108] q23x5f3Part0188 q23x5f3Part0189
    q23x5f3Part0190 q23x5f3Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0193 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0195 : Tree := (.leaf [o23x5126])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0196 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0197 : Tree := (.split [o23x5286, o23x3522, o23x3459,
    o23x5034, o23x5226, o23x5150, o23x3494, o23x5143,
   o23x3417, o23x5443] q23x5f3Part0193 q23x5f3Part0194 q23x5f3Part0195 q23x5f3Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0198 : Tree := (.split [o23x3386, o23x5407, o23x5182,
    o23x3814, o23x5137, o23x5270, o23x3477, o23x3433,
   o23x5153, o23x5127, o23x3438, o23x3298, o23x5271, o23x3301, o23x3277, o23x3478, o23x3416,
   o23x3496, o23x3344, o23x5280, o23x3568, o23x3819, o23x3424, o23x3479, o23x5281, o23x5141,
   o23x5213, o23x5245, o23x3509, o23x3482, o23x5298, o23x3879, o23x3087, o23x3313, o23x3931,
   o23x5295, o23x3464, o23x3516, o23x5450, o23x3317, o23x3370, o23x3807, o23x5437, o23x5451,
   o23x5291, o23x5082, o23x3379, o23x3407, o23x5293, o23x3810, o23x5284, o23x3812, o23x5299]
    q23x5f3Part0182 q23x5f3Part0187 q23x5f3Part0192 q23x5f3Part0197)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0199 : Tree := (.split [o23x3049, o23x3051, o23x5427,
    o23x3780, o23x5154, o23x5428, o23x3340, o23x5156,
   o23x5421, o23x3475, o23x3492, o23x5399, o23x3497, o23x3781, o23x5417, o23x5158, o23x3761,
   o23x5016, o23x3782, o23x5294, o23x3751, o23x5424, o23x5418, o23x5273, o23x3783, o23x5429,
   o23x5430, o23x5431, o23x5162, o23x5301, o23x3784, o23x5432, o23x3785, o23x5282, o23x5125,
   o23x5184, o23x3744, o23x3455, o23x5433, o23x5434, o23x3728, o23x3788, o23x3442, o23x3474,
   o23x5193, o23x3789, o23x5401, o23x3866, o23x5195, o23x5435, o23x3792] q23x5f3Part0135
    q23x5f3Part0156 q23x5f3Part0177 q23x5f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q23x5f3Part0200 : Tree := (.split [] q23x5f3Part0000 q23x5f3Part0029
    q23x5f3Part0114 q23x5f3Part0199)

/-- Generated certificate tree. -/
noncomputable def q23x5f3 : Tree := q23x5f3Part0200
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
