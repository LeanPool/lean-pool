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


/-- Subdivision tree `q23x5f5` for the tripleq23x5face5 case. -/
noncomputable def q23x5f5_part_0000 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0001 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0002 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0003 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0004 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0005 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0006 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0007 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0008 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0009 : Tree := (.leaf
    [o23x3104,o23x3390,o23x3781,o23x5280,o23x3939,o23x5209,o23x3507])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0010 : Tree := (.split [o23x5188, o23x5011, o23x3479,
    o23x5281, o23x5002, o23x5358, o23x3071, o23x5003,
   o23x3938, o23x5168, o23x5433, o23x5403, o23x5170, o23x5177, o23x5395, o23x3949, o23x3746,
   o23x3670, o23x5018] q23x5f5_part_0006 q23x5f5_part_0007 q23x5f5_part_0008 q23x5f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0011 : Tree := (.split [o23x3159, o23x3155, o23x3144,
    o23x3134, o23x5128, o23x3338, o23x5174, o23x3007,
   o23x4973, o23x3226, o23x5015, o23x5238, o23x5022, o23x3082, o23x5388, o23x5504, o23x5359,
   o23x3158, o23x3261, o23x5247, o23x5505, o23x5216, o23x3182, o23x5506, o23x5507, o23x5405,
   o23x3382, o23x5508, o23x2994, o23x3445, o23x5509] q23x5f5_part_0003 q23x5f5_part_0004
    q23x5f5_part_0005 q23x5f5_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0012 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0013 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0014 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0015 : Tree := (.leaf [o23x3144,o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0016 : Tree := (.leaf [o23x3746,o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0017 : Tree := (.split [o23x5187, o23x3334, o23x5398,
    o23x3390, o23x2959, o23x4970, o23x5015, o23x5510,
   o23x5016, o23x5160, o23x5511, o23x3368, o23x5291, o23x3120, o23x4985, o23x2999] q23x5f5_part_0013
    q23x5f5_part_0014 q23x5f5_part_0015 q23x5f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0018 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0019 : Tree := (.leaf
    [o23x5398,o23x2959,o23x4970,o23x5160,o23x5291,o23x3792])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0020 : Tree := (.leaf [o23x5280,o23x5507,o23x5509])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0021 : Tree := (.leaf
    [o23x5398,o23x3335,o23x5160,o23x5195,o23x5406,o23x5509])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0022 : Tree := (.split [o23x3144, o23x3390, o23x5188,
    o23x5015, o23x3781, o23x3082, o23x5168, o23x3939,
   o23x3261, o23x3507, o23x5177, o23x5505, o23x5216, o23x5198, o23x3949, o23x3746, o23x3182,
   o23x3382, o23x5423] q23x5f5_part_0018 q23x5f5_part_0019 q23x5f5_part_0020 q23x5f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0023 : Tree := (.leaf [o23x5187, o23x2959, o23x5015,
    o23x3261])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0024 : Tree := (.leaf [o23x5197,o23x5187,o23x2959])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0025 : Tree := (.leaf
    [o23x5197,o23x3335,o23x5056,o23x3741,o23x3374])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0026 : Tree := (.leaf
    [o23x5197,o23x5187,o23x3335,o23x5056,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0027 : Tree := (.split [o23x5398, o23x5129, o23x3390,
    o23x5188, o23x3416, o23x3781, o23x5160, o23x3368,
   o23x3939, o23x5177, o23x5505, o23x5291, o23x5216, o23x5198, o23x3746, o23x3382, o23x3445,
   o23x5406, o23x3792] q23x5f5_part_0023 q23x5f5_part_0024 q23x5f5_part_0025 q23x5f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0028 : Tree := (.split [o23x3159, o23x3134, o23x5128,
    o23x4991, o23x3104, o23x3338, o23x5174, o23x3769,
   o23x3007, o23x5011, o23x3709, o23x3448, o23x3644, o23x3479, o23x5388, o23x5281, o23x5002,
   o23x3071, o23x5003, o23x3713, o23x5390, o23x3931, o23x3938, o23x5209, o23x5433, o23x5403,
   o23x5142, o23x5170, o23x5193, o23x5171, o23x5292, o23x5395, o23x5506, o23x5405, o23x2994,
   o23x5018, o23x2996, o23x4987] q23x5f5_part_0012 q23x5f5_part_0017 q23x5f5_part_0022
    q23x5f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0029 : Tree := (.split [o23x5183, o23x3237, o23x4999,
    o23x3064, o23x2957, o23x5010, o23x5037, o23x3147,
   o23x3067, o23x5202, o23x5201, o23x5014, o23x3109, o23x5387, o23x5499, o23x3242, o23x5159,
   o23x5001, o23x3348, o23x3069, o23x3091, o23x3918, o23x3153, o23x2977, o23x5500, o23x3239,
   o23x5501, o23x3919, o23x5391, o23x5502, o23x3077, o23x3467, o23x3264, o23x3715, o23x5503,
   o23x2989, o23x5419, o23x2991, o23x3904, o23x3748] q23x5f5_part_0001 q23x5f5_part_0002
    q23x5f5_part_0011 q23x5f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0030 : Tree := (.leaf [o23x5022])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0031 : Tree := (.leaf [o23x5237,o23x5346])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0032 : Tree := (.leaf [o23x5237,o23x5346])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0033 : Tree := (.leaf [o23x5237])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0034 : Tree := (.split [o23x4988, o23x4967, o23x5090,
    o23x3525, o23x5370,
   o23x5020, o23x3621, o23x5323, o23x5336, o23x5229, o23x5325, o23x5359, o23x3626] q23x5f5_part_0030
    q23x5f5_part_0031 q23x5f5_part_0032 q23x5f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0035 : Tree := (.leaf [o23x4988, o23x4967,
   o23x5052, o23x5090, o23x5006, o23x3069, o23x5346, o23x3626])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0036 : Tree := (.leaf
    [o23x3412,o23x3237,o23x5006,o23x3338,o23x5234,o23x3069])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0037 : Tree := (.leaf
    [o23x4967,o23x5052,o23x3525,o23x5058,o23x5287,o23x3626])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0038 : Tree := (.leaf [o23x3412,o23x3237,o23x5052])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0039 : Tree := (.split [o23x5314, o23x5237, o23x2955,
    o23x5370, o23x3106, o23x5020, o23x3246, o23x5336,
   o23x3216, o23x3911, o23x5325, o23x3919, o23x5359, o23x3182] q23x5f5_part_0035 q23x5f5_part_0036
    q23x5f5_part_0037 q23x5f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0040 : Tree := (.leaf [o23x5090, o23x5370, o23x3626])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0041 : Tree := (.leaf [o23x5090,o23x5370,o23x3626])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0042 : Tree := (.leaf [o23x5090,o23x3218,o23x3626])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0043 : Tree := (.leaf [o23x5370,o23x5132,o23x3309,o23x5140])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0044 : Tree := (.split [o23x4967, o23x5051, o23x5052,
    o23x5237, o23x3525, o23x5020, o23x5323, o23x3532,
   o23x5336, o23x3216, o23x5229, o23x5325] q23x5f5_part_0040 q23x5f5_part_0041 q23x5f5_part_0042
    q23x5f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0045 : Tree := (.leaf [o23x4967, o23x3525, o23x5020,
    o23x5336,
   o23x5140])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0046 : Tree := (.leaf [o23x3412,o23x3237])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0047 : Tree := (.leaf
    [o23x5101,o23x3525,o23x5020,o23x5132,o23x5336,o23x3309,o23x5140])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0048 : Tree := (.leaf [o23x3412,o23x3237])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0049 : Tree := (.split [o23x5052, o23x5314, o23x5237,
    o23x5370, o23x5058, o23x5111, o23x3743, o23x5001,
   o23x5229, o23x3911, o23x3919, o23x5169] q23x5f5_part_0045 q23x5f5_part_0046 q23x5f5_part_0047
    q23x5f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0050 : Tree := (.split [o23x3188,
   o23x3159, o23x3163, o23x5354, o23x5178, o23x3655, o23x3211, o23x5241, o23x5123, o23x5316,
   o23x5340, o23x4973, o23x3194, o23x5175, o23x5019, o23x5212, o23x5199, o23x5144, o23x5332,
   o23x3149, o23x3647, o23x5024, o23x3534, o23x5256, o23x3909, o23x3613, o23x5257, o23x5515,
   o23x5516, o23x3204, o23x5105, o23x5504, o23x3252, o23x5517, o23x5363, o23x5508, o23x5259,
   o23x5250, o23x3592, o23x5033] q23x5f5_part_0034 q23x5f5_part_0039 q23x5f5_part_0044
    q23x5f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0051 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0052 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0053 : Tree := (.leaf [o23x5052])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0055 : Tree := (.split [o23x4997, o23x3163,
   o23x5241, o23x5340, o23x3417, o23x5517] q23x5f5_part_0051 q23x5f5_part_0052 q23x5f5_part_0053
    q23x5f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0056 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0057 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0058 : Tree := (.leaf [o23x4997,o23x5105,o23x5250])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0059 : Tree := (.leaf
    [o23x5010,o23x3082,o23x3931,o23x5170,o23x5503])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0060 : Tree := (.split [o23x4999, o23x3007, o23x5340,
    o23x5202, o23x5244, o23x3417, o23x5280, o23x5336,
   o23x2977, o23x5391, o23x3467, o23x5520, o23x4979, o23x5521, o23x2991, o23x5405, o23x2994,
   o23x5033] q23x5f5_part_0056 q23x5f5_part_0057 q23x5f5_part_0058 q23x5f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0061 : Tree := (.leaf [o23x4997, o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0062 : Tree := (.leaf [o23x3188,o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0063 : Tree := (.leaf [o23x3188,o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0064 : Tree := (.leaf
    [o23x5088,o23x4999,o23x3390,o23x3257,o23x3417,o23x5077,o23x5405])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0065 : Tree := (.split [o23x5052, o23x5354, o23x5094,
    o23x5202, o23x5244, o23x5175, o23x3556, o23x5280,
   o23x5199, o23x3204, o23x5105, o23x3252, o23x5517, o23x5363, o23x5079, o23x5083, o23x5381]
    q23x5f5_part_0061 q23x5f5_part_0062 q23x5f5_part_0063 q23x5f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0066 : Tree := (.leaf [o23x5354, o23x3007, o23x5094,
    o23x5105, o23x5363, o23x2991, o23x5033])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0067 : Tree := (.leaf
    [o23x3390,o23x5010,o23x3007,o23x5340,o23x3781,o23x5391,o23x5170,o23x3467])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0068 : Tree := (.leaf
    [o23x5088,o23x3334,o23x3390,o23x5094,o23x5175,o23x3556,o23x5363,o23x5170])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0069 : Tree := (.leaf
    [o23x3390,o23x3007,o23x5094,o23x3299,o23x3781,o23x5363,o23x5170])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0070 : Tree := (.split [o23x4999, o23x3776, o23x5202,
    o23x5244, o23x5522, o23x3417, o23x5280, o23x3817,
   o23x5199, o23x3348, o23x3204, o23x2977, o23x3252, o23x5079, o23x5083, o23x5405, o23x5250,
   o23x2994] q23x5f5_part_0066 q23x5f5_part_0067 q23x5f5_part_0068 q23x5f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0071 : Tree := (.split [o23x3412, o23x3159, o23x3237,
    o23x5314, o23x5128, o23x5006, o23x5370, o23x3338,
   o23x5188, o23x4973, o23x5104, o23x5176, o23x5159, o23x5373, o23x5504, o23x5290, o23x3152,
   o23x5169, o23x5177, o23x5505, o23x5518, o23x3666, o23x4980, o23x3746, o23x5506, o23x5507,
   o23x3382, o23x3718, o23x3670, o23x5519, o23x5508, o23x3778] q23x5f5_part_0055 q23x5f5_part_0060
    q23x5f5_part_0065 q23x5f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0072 : Tree := (.leaf [o23x3159, o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0073 : Tree := (.leaf [o23x3159,o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0074 : Tree := (.leaf [o23x3159])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0075 : Tree := (.leaf [o23x3572])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0076 : Tree := (.split [o23x3188, o23x5051, o23x5101,
    o23x3163, o23x3525, o23x3494, o23x3218, o23x3592] q23x5f5_part_0072 q23x5f5_part_0073
    q23x5f5_part_0074 q23x5f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0077 : Tree := (.leaf [o23x3159,
   o23x3494])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0078 : Tree := (.leaf [o23x3237,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0079 : Tree := (.leaf [o23x3494])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0080 : Tree := (.leaf [o23x3237,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0081 : Tree := (.split [o23x3412, o23x3188, o23x3163,
    o23x3525, o23x4977, o23x5070, o23x5504] q23x5f5_part_0077 q23x5f5_part_0078 q23x5f5_part_0079
    q23x5f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0082 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0084 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0085 : Tree := (.leaf [o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0086 : Tree := (.split [o23x3188, o23x5051, o23x5101,
    o23x3163, o23x3512, o23x3525, o23x3494, o23x5143,
   o23x3819, o23x3218] q23x5f5_part_0082 q23x5f5_part_0083 q23x5f5_part_0084 q23x5f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0087 : Tree := (.leaf [o23x3163, o23x3512])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0088 : Tree := (.leaf [o23x3237,o23x3389,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0089 : Tree := (.leaf
    [o23x5101,o23x3163,o23x3512,o23x3389,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0090 : Tree := (.leaf [o23x5101,o23x3237,o23x3512,o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0091 : Tree := (.split [o23x3412, o23x3188, o23x5128,
    o23x3525, o23x3390, o23x5056, o23x3494, o23x3528] q23x5f5_part_0087 q23x5f5_part_0088
    q23x5f5_part_0089 q23x5f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0092 : Tree := (.split [o23x5088, o23x3155, o23x5129,
    o23x5178, o23x3655, o23x5237, o23x3925, o23x5188,
   o23x3257, o23x3656, o23x5094, o23x5058, o23x5124, o23x5202, o23x5175, o23x5019, o23x5059,
   o23x3556, o23x5212, o23x5199, o23x5132, o23x5111, o23x3743, o23x5144, o23x3349, o23x3534,
   o23x5256, o23x5523, o23x5287, o23x5229, o23x3400, o23x5257, o23x5260, o23x3584, o23x3204,
   o23x5105, o23x3419, o23x3919, o23x3932, o23x5363, o23x5169, o23x5203, o23x5077, o23x5079,
   o23x3150, o23x5258, o23x5083, o23x5099, o23x5136, o23x5524, o23x5259, o23x5250, o23x3233]
    q23x5f5_part_0076 q23x5f5_part_0081 q23x5f5_part_0086 q23x5f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0093 : Tree := (.leaf [o23x3188, o23x5259])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0094 : Tree := (.leaf
    [o23x3159,o23x4999,o23x3417,o23x5506,o23x5405])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0095 : Tree := (.leaf [o23x3188,o23x3508])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0096 : Tree := (.leaf
    [o23x3159,o23x4999,o23x3417,o23x5170,o23x3375])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0097 : Tree := (.split [o23x5129, o23x5006, o23x5370,
    o23x4973, o23x3194,
   o23x5059, o23x3556, o23x3109, o23x5504, o23x5077, o23x3382] q23x5f5_part_0093 q23x5f5_part_0094
    q23x5f5_part_0095 q23x5f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0098 : Tree := (.leaf [o23x3556, o23x2977, o23x5077,
    o23x5506])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0099 : Tree := (.leaf [o23x2977,o23x5506])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0100 : Tree := (.leaf [o23x3556,o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0101 : Tree := (.leaf [o23x3333,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0102 : Tree := (.split [o23x3159, o23x4999, o23x5370,
    o23x5174, o23x4973, o23x3417, o23x5504, o23x5170,
   o23x3375, o23x3382] q23x5f5_part_0098 q23x5f5_part_0099 q23x5f5_part_0100 q23x5f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0103 : Tree := (.leaf [o23x5006, o23x3656,
   o23x5226, o23x3494, o23x3709, o23x3528, o23x5311])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0104 : Tree := (.leaf
    [o23x4999,o23x5226,o23x3709,o23x3417,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0105 : Tree := (.leaf
    [o23x5101,o23x3512,o23x3656,o23x5143,o23x3688])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0106 : Tree := (.leaf [o23x5101,o23x3333,o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0107 : Tree := (.split [o23x5129, o23x3389, o23x5126,
    o23x3340, o23x5103, o23x5019, o23x5059, o23x3344,
   o23x3819, o23x3742, o23x5170, o23x3375, o23x5077, o23x5217] q23x5f5_part_0103 q23x5f5_part_0104
    q23x5f5_part_0105 q23x5f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0108 : Tree := (.leaf [o23x5217])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0109 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0110 : Tree := (.leaf [o23x5101,o23x5217])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0111 : Tree := (.leaf [o23x5101,o23x3297])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0112 : Tree := (.split [o23x3159, o23x3333, o23x4999,
    o23x3335, o23x3389, o23x3417, o23x3819, o23x3375,
   o23x5077, o23x3382] q23x5f5_part_0108 q23x5f5_part_0109 q23x5f5_part_0110 q23x5f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0113 : Tree := (.split [o23x3412, o23x5088, o23x3237,
    o23x5128, o23x3390, o23x3338, o23x5188, o23x3257,
   o23x5094, o23x5058, o23x5202, o23x5244, o23x5175, o23x5104, o23x5110, o23x5280, o23x5199,
   o23x5111, o23x3743, o23x5159, o23x3647, o23x5288, o23x5167, o23x3204, o23x3419, o23x5363,
   o23x5169, o23x5203, o23x3261, o23x3519, o23x5079, o23x5204, o23x5083, o23x5136, o23x3746,
   o23x5507, o23x3670, o23x5250] q23x5f5_part_0097 q23x5f5_part_0102 q23x5f5_part_0107
    q23x5f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0114 : Tree := (.split [o23x5005, o23x5000, o23x5371,
    o23x3271, o23x3130, o23x3339, o23x3639, o23x3341,
   o23x5157, o23x5252, o23x3448, o23x5096, o23x5238, o23x5131, o23x3346, o23x3212, o23x5228,
   o23x3452, o23x3215, o23x5358, o23x3055, o23x5133, o23x3091, o23x3673, o23x5113, o23x3245,
   o23x3355, o23x3641, o23x3579, o23x5230, o23x3357, o23x5357, o23x5512, o23x3936, o23x5191,
   o23x5239, o23x5513, o23x3938, o23x3939, o23x5242, o23x3430, o23x5255, o23x3453, o23x3700,
   o23x3940, o23x5216, o23x3910, o23x3447, o23x5200, o23x5514, o23x5369] q23x5f5_part_0050
    q23x5f5_part_0071 q23x5f5_part_0092 q23x5f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0115 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0116 : Tree := (.leaf [o23x3390, o23x3822, o23x5011,
    o23x3067, o23x3226, o23x5022, o23x3069, o23x5190,
   o23x3071, o23x5003, o23x4996, o23x5509])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0117 : Tree := (.leaf
    [o23x3335,o23x3390,o23x3339,o23x5157,o23x5190,o23x5255,o23x5169,o23x3951,o23x4996])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0118 : Tree := (.leaf [o23x3335, o23x3390, o23x3822,
    o23x5011, o23x3067, o23x5157, o23x3069, o23x5190,
   o23x3071, o23x5003, o23x5255, o23x5169])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0119 : Tree := (.split [o23x5314,
   o23x3144, o23x3639, o23x5244, o23x5238, o23x3781, o23x3082, o23x5239, o23x5504, o23x3939,
   o23x5290, o23x3700, o23x4979, o23x5503, o23x5200, o23x5419, o23x2991, o23x3904, o23x3748]
    q23x5f5_part_0115 q23x5f5_part_0116 q23x5f5_part_0117 q23x5f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0120 : Tree := (.leaf [o23x3144,
   o23x3639, o23x3226, o23x5022, o23x2991, o23x5509])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0121 : Tree := (.leaf
    [o23x3144,o23x4991,o23x3104,o23x5403,o23x3264,o23x2991,o23x5509])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0122 : Tree := (.leaf
    [o23x5056,o23x3639,o23x5104,o23x5200,o23x2991])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0123 : Tree := (.leaf [o23x5129,o23x3104,o23x5056,o23x3747])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0124 : Tree := (.split [o23x3335, o23x3390, o23x3822,
    o23x5011, o23x3067, o23x5244, o23x5238, o23x3781,
   o23x3082, o23x3069, o23x5002, o23x5190, o23x3071, o23x5003, o23x5390, o23x3939, o23x5433,
   o23x3152, o23x5481, o23x4979, o23x5193, o23x5503, o23x3451, o23x3748] q23x5f5_part_0120
    q23x5f5_part_0121 q23x5f5_part_0122 q23x5f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0125 : Tree := (.leaf [o23x5005, o23x3339, o23x3082,
   o23x5373, o23x4979])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0126 : Tree := (.leaf
    [o23x5011,o23x3082,o23x3069,o23x5003,o23x4979,o23x5503,o23x3748])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0127 : Tree := (.leaf
    [o23x5005,o23x3339,o23x3299,o23x5199,o23x5373])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0128 : Tree := (.leaf
    [o23x3333,o23x3339,o23x5011,o23x3299,o23x5199,o23x3069,o23x5167,o23x3748])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0129 : Tree := (.split [o23x3335, o23x3390, o23x5056,
    o23x3639, o23x5447, o23x3067, o23x5157, o23x5244,
   o23x5104, o23x5238, o23x3781, o23x3215, o23x5190, o23x5239, o23x5504, o23x3939, o23x5255,
   o23x3700, o23x5193, o23x3951, o23x5200, o23x5365] q23x5f5_part_0125 q23x5f5_part_0126
    q23x5f5_part_0127 q23x5f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0130 : Tree := (.leaf [o23x3333, o23x5157, o23x5238,
   o23x3082, o23x3071, o23x5239, o23x3700, o23x4979])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0131 : Tree := (.leaf
    [o23x3104,o23x5238,o23x3071,o23x5160,o23x5433,o23x3488])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0132 : Tree := (.leaf
    [o23x3333,o23x5157,o23x3299,o23x5238,o23x5239,o23x3700])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0133 : Tree := (.leaf
    [o23x3333,o23x5157,o23x3071,o23x5160,o23x5198,o23x3488])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0134 : Tree := (.split [o23x3335, o23x3390, o23x5056,
    o23x3822, o23x3639, o23x5011, o23x5447, o23x3067,
   o23x5244, o23x5104, o23x3781, o23x3069, o23x3215, o23x5190, o23x5003, o23x3365, o23x3939,
   o23x5193, o23x5503, o23x5200, o23x5268, o23x3748] q23x5f5_part_0130 q23x5f5_part_0131
    q23x5f5_part_0132 q23x5f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0135 : Tree := (.split [o23x3155, o23x3134, o23x2957,
    o23x5174, o23x3007, o23x3109, o23x3212,
   o23x5189, o23x3452, o23x5001, o23x3348, o23x5358, o23x3091, o23x2977, o23x5391, o23x5520,
   o23x5195, o23x5506, o23x5526, o23x3718, o23x3670, o23x5508, o23x2994] q23x5f5_part_0119
    q23x5f5_part_0124 q23x5f5_part_0129 q23x5f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0136 : Tree := (.leaf [o23x3082, o23x5403, o23x5395,
    o23x2991])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0137 : Tree := (.leaf [o23x5197,o23x5398])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0138 : Tree := (.leaf [o23x3452])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0139 : Tree := (.leaf [o23x5197,o23x5398])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0140 : Tree := (.split [o23x3155, o23x4991,
   o23x5001, o23x3091, o23x5392, o23x5503] q23x5f5_part_0136 q23x5f5_part_0137 q23x5f5_part_0138
    q23x5f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0141 : Tree := (.leaf [o23x5001,
   o23x3713, o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0142 : Tree := (.leaf [o23x5001,o23x3713,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0143 : Tree := (.leaf [o23x5001,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0144 : Tree := (.leaf [o23x5187,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0145 : Tree := (.split [o23x5197, o23x5398, o23x4991,
    o23x3091, o23x3077, o23x5503, o23x5291] q23x5f5_part_0141 q23x5f5_part_0142 q23x5f5_part_0143
    q23x5f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0146 : Tree := (.leaf [o23x3452])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0147 : Tree := (.leaf [o23x5197,o23x4991,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0148 : Tree := (.leaf [o23x3333,o23x5157,o23x3452])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0149 : Tree := (.leaf [o23x5187,o23x5167,o23x3744,o23x5392])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0150 : Tree := (.split
    [o23x3155,o23x5001,o23x3091,o23x5503,o23x3488] q23x5f5_part_0146 q23x5f5_part_0147
    q23x5f5_part_0148 q23x5f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0151 : Tree := (.leaf [o23x3155, o23x3091,
   o23x5503])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0152 : Tree := (.leaf [o23x5155,o23x3091])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0153 : Tree := (.leaf [o23x3155,o23x3091])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0154 : Tree := (.leaf [o23x3155,o23x3713])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0155 : Tree := (.split [o23x5197, o23x5187, o23x5398,
    o23x5001, o23x3744, o23x5285] q23x5f5_part_0151 q23x5f5_part_0152 q23x5f5_part_0153
    q23x5f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0156 : Tree := (.split [o23x5129, o23x3335, o23x3134,
    o23x3064, o23x3104, o23x3390, o23x5056, o23x5174,
   o23x3007, o23x5011, o23x3067, o23x5399, o23x5201, o23x3781, o23x3644, o23x3348, o23x3069,
   o23x5002, o23x3398, o23x5190, o23x3071, o23x5160, o23x5003, o23x5390, o23x3365, o23x3933,
   o23x2977, o23x5391, o23x3939, o23x5433, o23x5142, o23x3374, o23x5193, o23x5198, o23x5292,
   o23x5195, o23x5527, o23x5268, o23x2994, o23x5406, o23x3748] q23x5f5_part_0140 q23x5f5_part_0145
    q23x5f5_part_0150 q23x5f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0157 : Tree := (.leaf [o23x5088, o23x5005, o23x5363,
   o23x5255, o23x5365])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0158 : Tree := (.leaf
    [o23x3007,o23x3069,o23x5391,o23x5255,o23x5527,o23x3748])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0159 : Tree := (.leaf [o23x5088,o23x5005,o23x5363,o23x5255])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0160 : Tree := (.leaf [o23x5088,o23x5005,o23x5363])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0161 : Tree := (.split [o23x5174, o23x3339, o23x5373,
   o23x5167, o23x2977, o23x5283, o23x5520, o23x2994] q23x5f5_part_0157 q23x5f5_part_0158
    q23x5f5_part_0159 q23x5f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0162 : Tree := (.leaf [o23x5003, o23x5167, o23x5391,
    o23x5283])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0163 : Tree := (.leaf
    [o23x3064,o23x5002,o23x3071,o23x5003,o23x5391,o23x5503,o23x5198,o23x5268])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0164 : Tree := (.leaf [o23x3339,o23x5167,o23x5283])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0165 : Tree := (.leaf
    [o23x5089,o23x5187,o23x3064,o23x3339,o23x5003,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0166 : Tree := (.split [o23x5174, o23x3007, o23x3069,
    o23x5160, o23x3365, o23x2977, o23x5520, o23x5527,
   o23x2994, o23x3748] q23x5f5_part_0162 q23x5f5_part_0163 q23x5f5_part_0164 q23x5f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0168 : Tree := (.leaf [o23x5160])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0170 : Tree := (.leaf [o23x5160,o23x3442])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0171 : Tree := (.split
    [o23x5088,o23x5101,o23x5089,o23x5005,o23x3389,o23x5094,o23x5167,o23x3204] q23x5f5_part_0167
    q23x5f5_part_0168 q23x5f5_part_0169 q23x5f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0172 : Tree := (.leaf [o23x5088, o23x5363, o23x5520])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0173 : Tree := (.leaf [o23x3064,o23x5520,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0174 : Tree := (.leaf [o23x5088,o23x3389,o23x3442,o23x3474])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0175 : Tree := (.leaf [o23x5088,o23x3389,o23x3442,o23x3474])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0176 : Tree := (.split [o23x5101, o23x5089, o23x5187,
    o23x5174, o23x3339, o23x3340, o23x5156, o23x5144,
   o23x3069, o23x5160, o23x3365] q23x5f5_part_0172 q23x5f5_part_0173 q23x5f5_part_0174
    q23x5f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0177 : Tree := (.split [o23x3333, o23x3334, o23x3155,
    o23x3335, o23x5000, o23x3390, o23x5056, o23x3639,
   o23x5011, o23x5447, o23x3341, o23x3067, o23x5157, o23x3299, o23x5104, o23x5199, o23x3212,
   o23x5189, o23x3452, o23x3348, o23x3215, o23x5358, o23x3091, o23x5190, o23x3939, o23x5528,
   o23x5193, o23x5079, o23x5083, o23x5200, o23x5195] q23x5f5_part_0161 q23x5f5_part_0166
    q23x5f5_part_0171 q23x5f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0178 : Tree := (.leaf [o23x3334, o23x3104, o23x5199,
   o23x3452, o23x3091, o23x5503, o23x5200])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0179 : Tree := (.leaf
    [o23x3104,o23x3091,o23x5296,o23x3744,o23x5433])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0180 : Tree := (.leaf
    [o23x5089,o23x3334,o23x3452,o23x3091,o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0181 : Tree := (.leaf
    [o23x5089,o23x3334,o23x3104,o23x5199,o23x5296,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0182 : Tree := (.split [o23x3007, o23x3299, o23x3071,
    o23x5003] q23x5f5_part_0178 q23x5f5_part_0179 q23x5f5_part_0180 q23x5f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0183 : Tree := (.leaf [o23x3051])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0184 : Tree := (.leaf [o23x3051])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0185 : Tree := (.leaf [o23x5199])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0186 : Tree := (.leaf [o23x3051])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0187 : Tree := (.split
    [o23x5197,o23x3104,o23x3007,o23x3071,o23x5003,o23x3713,o23x3744] q23x5f5_part_0183
    q23x5f5_part_0184 q23x5f5_part_0185 q23x5f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0188 : Tree := (.leaf [o23x3452, o23x5002, o23x3091])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0189 : Tree := (.leaf [o23x5002,o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0190 : Tree := (.leaf [o23x5101,o23x3452,o23x5196])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0191 : Tree := (.leaf [o23x5002,o23x3071,o23x3695])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0192 : Tree := (.split [o23x3333, o23x5089, o23x3334,
    o23x3299, o23x5199, o23x5003, o23x5192, o23x3442,
   o23x5083, o23x5200] q23x5f5_part_0188 q23x5f5_part_0189 q23x5f5_part_0190 q23x5f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0193 : Tree := (.leaf [o23x3104, o23x5199,
   o23x3744, o23x5083])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0194 : Tree := (.leaf [o23x3051,o23x3104,o23x5199,o23x3744])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0195 : Tree := (.leaf [o23x5199,o23x5192,o23x5083])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0196 : Tree := (.leaf [o23x3104,o23x5199,o23x5192])
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0197 : Tree := (.split [o23x5197, o23x5089, o23x3299,
    o23x5002, o23x3071, o23x5003] q23x5f5_part_0193 q23x5f5_part_0194 q23x5f5_part_0195
    q23x5f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0198 : Tree := (.split [o23x5187, o23x3155, o23x5129,
    o23x3335, o23x5000, o23x3064, o23x3390, o23x5056,
   o23x5174, o23x5011, o23x3341, o23x3067, o23x5244, o23x5201, o23x3781, o23x5189, o23x5001,
   o23x3348, o23x3069, o23x3398, o23x5190, o23x5160, o23x5167, o23x5390, o23x3365, o23x2977,
   o23x3939, o23x5193, o23x5394, o23x5198, o23x5195, o23x5506, o23x3488, o23x3747, o23x3748]
    q23x5f5_part_0182 q23x5f5_part_0187 q23x5f5_part_0192 q23x5f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0199 : Tree := (.split [o23x5183, o23x3159, o23x3237,
    o23x4999, o23x5128, o23x3338, o23x5188, o23x5010,
   o23x3147, o23x3709, o23x5202, o23x3448, o23x3417, o23x5110, o23x5280, o23x3817, o23x5176,
   o23x5388, o23x5159, o23x5281, o23x3931, o23x5513, o23x3938, o23x3430, o23x5170, o23x3261,
   o23x3467, o23x3507, o23x5177, o23x3946, o23x3947, o23x5505, o23x5204, o23x5216, o23x5525,
   o23x3949, o23x3746, o23x5507, o23x5405, o23x3382, o23x5018, o23x5423, o23x5205, o23x3722,
   o23x5225] q23x5f5_part_0135 q23x5f5_part_0156 q23x5f5_part_0177 q23x5f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x5f5_part_0200 : Tree := (.split [] q23x5f5_part_0000 q23x5f5_part_0029
    q23x5f5_part_0114 q23x5f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q23x5f5 : Tree := q23x5f5_part_0200
theorem okq23x5f5 : (covered 23 dirs23 (2, 5, 5) (0, 0, -1) (1, 1, 0) q23x5f5 |||
  (sunMask% [
      "4z134/19z35/4z305/1z80/4z29/1z1134/4z66/2z894/2z68/2z54/4z220/2001080421z26/12",
      "180042000018001z25/1z28/1z37/121z32/43000018001z16/34290c01208040000000242z13/",
      "12100042000018z30/1004z18/200001z72/7200019cc0100000088101000000408080000014a4",
      "00000202z13/13100072000198cz24/1003z13/400c0000018z18/4z22/10000000cz15/200000",
      "001z13/4z47/88000000000770001b9d842z17/2z50/20201080800000000040000cz25/202z17",
      "/20301z13/602z28/202004z152/2004z12/8008z29/2080118z10/c01z76/40008z27/2042000",
      "000008z22/146010820000200002z18/42z28/203z46/6z14/2z25/108z24/8800000071000104",
      "4z18/4z49/4z145/10c01084000000000c0020000000008024004az22/1402z13/108002004000",
      "0008z26/84z28/2028204404z33/8z103/2z14/808z13/6000000004z18/cz12/808z25/200000",
      "0004000000000804080000000204000018z27/98z11/c1z125/4200000000648z15/a000004000",
      "000832z25/100000000204z93/138z14/462z15/3000010444z21/8000108z38/444z195/62000",
      "00005542"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
