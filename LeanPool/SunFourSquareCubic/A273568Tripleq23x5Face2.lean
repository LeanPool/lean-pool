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


/-- Subdivision tree `q23x5f2` for the tripleq23x5face2 case. -/
noncomputable def q23x5f2_part_0000 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0001 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0002 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0003 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0004 : Tree := (.leaf
    [o23x4988,o23x5052,o23x3578,o23x5093,o23x5105,o23x5331])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0005 : Tree := (.leaf [o23x5147, o23x3590, o23x4989,
    o23x5093, o23x3508, o23x3572, o23x5332, o23x5333,
   o23x5334, o23x5105, o23x5097])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0006 : Tree := (.split [o23x3003, o23x5036, o23x3688,
    o23x3039, o23x3194, o23x3496, o23x3557,
   o23x5323, o23x5324, o23x3599, o23x5235, o23x2971, o23x5325, o23x3561, o23x5072, o23x5242,
   o23x5326, o23x5327, o23x5328, o23x5329, o23x5330] q23x5f2_part_0002 q23x5f2_part_0003
    q23x5f2_part_0004 q23x5f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0007 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0008 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0009 : Tree := (.leaf [o23x5336,o23x5235])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0010 : Tree := (.leaf [o23x5336,o23x5235,o23x5105])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0011 : Tree := (.split [o23x4988, o23x4967, o23x5090,
    o23x5135, o23x3578, o23x5036, o23x5093, o23x5323,
   o23x3215, o23x3041, o23x3599, o23x2971, o23x5242, o23x3626, o23x5335] q23x5f2_part_0007
    q23x5f2_part_0008 q23x5f2_part_0009 q23x5f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0012 : Tree := (.leaf [o23x5036, o23x5324,
   o23x3599, o23x2971, o23x5337])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0013 : Tree := (.leaf [o23x3163,o23x5036])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0014 : Tree := (.leaf [o23x3163,o23x3647,o23x5337])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0015 : Tree := (.leaf [o23x3163,o23x5337])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0016 : Tree := (.split [o23x4988, o23x4967, o23x5090,
    o23x5135, o23x3578, o23x5093, o23x3211, o23x5241,
   o23x3572, o23x5323, o23x5336, o23x3041, o23x5235, o23x5105] q23x5f2_part_0012 q23x5f2_part_0013
    q23x5f2_part_0014 q23x5f2_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0017 : Tree := (.leaf [o23x5147, o23x3003, o23x5036])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0018 : Tree := (.leaf
    [o23x4988,o23x5036,o23x5323,o23x3284,o23x3561])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0019 : Tree := (.leaf [o23x4988,o23x5101,o23x5135])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0020 : Tree := (.leaf
    [o23x5147,o23x3003,o23x5036,o23x5059,o23x3843])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0021 : Tree := (.split [o23x5052, o23x5090, o23x3578,
    o23x3590, o23x5091, o23x5093, o23x3572, o23x5095,
   o23x5338, o23x5324, o23x3599, o23x5235, o23x5334, o23x3802, o23x3612, o23x3272, o23x3315,
   o23x5105, o23x3594, o23x3503, o23x5331, o23x5329] q23x5f2_part_0017 q23x5f2_part_0018
    q23x5f2_part_0019 q23x5f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0022 : Tree := (.split [o23x5314, o23x3037, o23x5315,
    o23x3581, o23x3191, o23x5123, o23x5316, o23x3054,
   o23x5102, o23x3167, o23x3556, o23x5022, o23x3565, o23x5061, o23x5317, o23x3308, o23x3216,
   o23x3309, o23x5138, o23x5318, o23x5065, o23x3579, o23x3218, o23x5066, o23x5232, o23x3584,
   o23x5239, o23x5319, o23x5146, o23x3574, o23x5320, o23x5119, o23x5255, o23x5321, o23x5322,
   o23x3589] q23x5f2_part_0006 q23x5f2_part_0011 q23x5f2_part_0016 q23x5f2_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0023 : Tree := (.leaf [o23x3571, o23x3509, o23x4976])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0024 : Tree := (.leaf [o23x3571])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0025 : Tree := (.leaf [o23x5052])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0026 : Tree := (.leaf [o23x3571,o23x3509])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0027 : Tree := (.split [o23x5286, o23x3036, o23x5035,
   o23x3590, o23x5038, o23x5344, o23x5033] q23x5f2_part_0023 q23x5f2_part_0024 q23x5f2_part_0025
    q23x5f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0028 : Tree := (.leaf [o23x5286, o23x3036, o23x5344])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0029 : Tree := (.leaf
    [o23x5013,o23x5344,o23x5347,o23x3200,o23x3579,o23x5242])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0030 : Tree := (.leaf
    [o23x5316,o23x3508,o23x5348,o23x3200,o23x3579,o23x3561])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0031 : Tree := (.leaf
    [o23x3036,o23x5052,o23x5095,o23x5344,o23x5348,o23x3579])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0032 : Tree := (.split [o23x4989, o23x5315, o23x3191,
    o23x3167, o23x3565, o23x5317, o23x5323, o23x5318,
   o23x3616, o23x5345, o23x2971, o23x5239, o23x5346, o23x5097, o23x5320, o23x3883, o23x5328,
   o23x5321] q23x5f2_part_0028 q23x5f2_part_0029 q23x5f2_part_0030 q23x5f2_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0033 : Tree := (.leaf [o23x5106,
   o23x4989, o23x3433, o23x3495, o23x5344, o23x3618, o23x3847])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0034 : Tree := (.leaf
    [o23x5091,o23x4989,o23x3200,o23x5346,o23x3883])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0035 : Tree := (.leaf
    [o23x3386,o23x5106,o23x3433,o23x3301,o23x5059,o23x3200])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0036 : Tree := (.leaf
    [o23x3386,o23x5106,o23x4989,o23x3433,o23x3301,o23x5059])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0037 : Tree := (.split [o23x3036, o23x5052, o23x5090,
    o23x3590, o23x3581, o23x3191, o23x5316, o23x5095,
   o23x3565, o23x5317, o23x5235, o23x3579, o23x3315, o23x5105, o23x3503] q23x5f2_part_0033
    q23x5f2_part_0034 q23x5f2_part_0035 q23x5f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0038 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0039 : Tree := (.leaf [o23x5317])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0040 : Tree := (.leaf [o23x3301,o23x5059])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0041 : Tree := (.leaf [o23x3301,o23x5059,o23x3311])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0042 : Tree := (.split [o23x3386, o23x5106, o23x5349,
    o23x3036, o23x5052, o23x5035, o23x3581, o23x3433,
   o23x5095, o23x3167, o23x5061, o23x3618, o23x5348] q23x5f2_part_0038 q23x5f2_part_0039
    q23x5f2_part_0040 q23x5f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0043 : Tree := (.split [o23x5147, o23x3037, o23x3003,
    o23x5036, o23x5339, o23x5123, o23x3572, o23x5340,
   o23x3688, o23x3039, o23x5108, o23x5102, o23x3496, o23x3556, o23x5060, o23x5341, o23x3308,
   o23x5332, o23x3216, o23x3309, o23x5138, o23x5333, o23x3599, o23x5342, o23x5062, o23x5343,
   o23x5334, o23x3611, o23x3566, o23x3612, o23x3613, o23x5066, o23x5232, o23x5146, o23x5072,
   o23x3574, o23x5326, o23x5119, o23x5255, o23x5330] q23x5f2_part_0027 q23x5f2_part_0032
    q23x5f2_part_0037 q23x5f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0044 : Tree := (.split [o23x3188, o23x5304, o23x5007,
    o23x3084, o23x3210, o23x3524, o23x3525,
    o23x5305, o23x5124, o23x3528, o23x5234, o23x5132, o23x3532, o23x3220, o23x3149, o23x3090,
    o23x3534, o23x5306, o23x3537, o23x5229, o23x3538, o23x5307, o23x5308, o23x3540, o23x3541,
    o23x5309, o23x5254, o23x3544, o23x3545, o23x3179, o23x3547, o23x5310, o23x5311, o23x3548,
    o23x5312, o23x5313, o23x3682] q23x5f2_part_0000 q23x5f2_part_0001 q23x5f2_part_0022
    q23x5f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0045 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0046 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0047 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0048 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0049 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0050 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0051 : Tree := (.leaf [o23x5144,o23x5358,o23x5229,o23x5359])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0052 : Tree := (.leaf
    [o23x3532,o23x3041,o23x5229,o23x5359,o23x5320])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0053 : Tree := (.split [o23x5093, o23x3613, o23x5230,
    o23x5257, o23x5357, o23x3844, o23x3900, o23x3233] q23x5f2_part_0049 q23x5f2_part_0050
    q23x5f2_part_0051 q23x5f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0054 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0055 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0056 : Tree := (.leaf [o23x5229,o23x5230,o23x5357,o23x3233])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0057 : Tree := (.leaf [o23x5229,o23x5230,o23x5357,o23x3543])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0058 : Tree := (.split [o23x3005, o23x5093, o23x3532,
    o23x3041, o23x3613, o23x5257, o23x3844, o23x5359,
   o23x5320] q23x5f2_part_0054 q23x5f2_part_0055 q23x5f2_part_0056 q23x5f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0059 : Tree := (.split [o23x3188, o23x3163, o23x5005,
    o23x3144, o23x3134, o23x5354, o23x5178, o23x3004,
   o23x3581, o23x2955, o23x3211, o23x5241, o23x3639, o23x5096, o23x5355, o23x5199, o23x5336,
   o23x3216, o23x3149, o23x3647, o23x3055, o23x5356, o23x3641, o23x3634, o23x5325, o23x5105,
   o23x3221, o23x3592] q23x5f2_part_0047 q23x5f2_part_0048 q23x5f2_part_0053 q23x5f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0060 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0061 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0062 : Tree := (.leaf [o23x3547])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0063 : Tree := (.leaf [o23x3191,o23x3641,o23x5257])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0064 : Tree := (.leaf [o23x5230,o23x5257,o23x5357])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0065 : Tree := (.leaf [o23x5230,o23x5257,o23x5361])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0066 : Tree := (.split [o23x3163, o23x5005, o23x3134,
    o23x3004, o23x5096, o23x3055, o23x3653, o23x5325,
   o23x5105] q23x5f2_part_0062 q23x5f2_part_0063 q23x5f2_part_0064 q23x5f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0067 : Tree := (.leaf [o23x5235, o23x2971])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0068 : Tree := (.leaf [o23x3004])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0069 : Tree := (.leaf [o23x3004,o23x5235])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0070 : Tree := (.leaf [o23x5235])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0071 : Tree := (.split [o23x3163, o23x3655, o23x5305,
    o23x3191, o23x3147, o23x3308, o23x5105, o23x3602,
   o23x5361, o23x5119] q23x5f2_part_0067 q23x5f2_part_0068 q23x5f2_part_0069 q23x5f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0072 : Tree := (.split [o23x3188, o23x5304, o23x3578,
    o23x3084, o23x5315, o23x3581, o23x5093, o23x5360,
   o23x5355, o23x3556, o23x3532, o23x5336, o23x3216, o23x3631, o23x3647, o23x3041, o23x5356,
   o23x3534, o23x5229, o23x5307, o23x3634, o23x3613, o23x5066, o23x5146, o23x3543, o23x5320,
   o23x5220, o23x5312, o23x3589] q23x5f2_part_0060 q23x5f2_part_0061 q23x5f2_part_0066
    q23x5f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0073 : Tree := (.split [o23x4988, o23x4967, o23x3619,
    o23x5090, o23x5135, o23x5350, o23x3525, o23x3054,
   o23x5019, o23x5020, o23x5021, o23x5022, o23x3212, o23x3621, o23x5323, o23x3215, o23x3622,
   o23x5345, o23x3218, o23x5351, o23x5352, o23x3545, o23x5242, o23x5353, o23x3252, o23x3626,
   o23x3586, o23x5255, o23x3629, o23x3260, o23x2997, o23x3146, o23x5313, o23x3682] q23x5f2_part_0045
    q23x5f2_part_0046 q23x5f2_part_0059 q23x5f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0074 : Tree := (.leaf [o23x4967, o23x5305,
   o23x3191, o23x5138, o23x3146])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0075 : Tree := (.leaf
    [o23x4967,o23x5305,o23x3147,o23x5257,o23x3146])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0076 : Tree := (.leaf
    [o23x4967,o23x3147,o23x5287,o23x3674,o23x3683])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0077 : Tree := (.leaf [o23x5088,o23x5324,o23x5287,o23x3683])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0078 : Tree := (.split [o23x5304,
   o23x3084, o23x3655, o23x5022, o23x3215, o23x5356, o23x5235, o23x3245, o23x5337, o23x3543,
   o23x3252, o23x3626, o23x5361, o23x5310, o23x5312, o23x3682] q23x5f2_part_0074 q23x5f2_part_0075
    q23x5f2_part_0076 q23x5f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0079 : Tree := (.leaf [o23x5304, o23x3084, o23x3004,
   o23x5144])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0080 : Tree := (.leaf
    [o23x5304,o23x3004,o23x3005,o23x5144,o23x3641])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0081 : Tree := (.leaf [o23x3004,o23x5144,o23x5287,o23x3146])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0082 : Tree := (.leaf [o23x5304,o23x3084,o23x5144,o23x5337])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0083 : Tree := (.split [o23x4967, o23x5005, o23x3144,
    o23x5022, o23x3621, o23x5257, o23x5357, o23x5325,
   o23x3543, o23x3252, o23x3626, o23x5310, o23x2997] q23x5f2_part_0079 q23x5f2_part_0080
    q23x5f2_part_0081 q23x5f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0084 : Tree := (.leaf [o23x5310])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0085 : Tree := (.leaf [o23x4967])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0086 : Tree := (.leaf [o23x5212])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0088 : Tree := (.split [o23x5088, o23x5005, o23x3512,
    o23x5227, o23x5238, o23x5022, o23x5144, o23x5287,
   o23x3245, o23x3680] q23x5f2_part_0084 q23x5f2_part_0085 q23x5f2_part_0086 q23x5f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0089 : Tree := (.leaf [o23x5304, o23x5022,
   o23x5324])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0090 : Tree := (.leaf [o23x5304,o23x3147,o23x5022])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0091 : Tree := (.leaf [o23x3386,o23x3843])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0092 : Tree := (.leaf [o23x3386,o23x5304])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0093 : Tree := (.split [o23x5088, o23x3144, o23x3084,
    o23x3512, o23x5058, o23x5095, o23x5102, o23x5144,
   o23x3308, o23x5356, o23x5287, o23x3543, o23x3682, o23x3683] q23x5f2_part_0089 q23x5f2_part_0090
    q23x5f2_part_0091 q23x5f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0094 : Tree := (.split [o23x3188, o23x3159, o23x3163,
    o23x5090, o23x3210, o23x3581, o23x5093, o23x3494,
   o23x3054, o23x5020, o23x3565, o23x5061, o23x3622, o23x5318, o23x5367, o23x3218, o23x3653,
   o23x5146, o23x3221, o23x5353, o23x5320, o23x5119, o23x5368, o23x3589] q23x5f2_part_0078
    q23x5f2_part_0083 q23x5f2_part_0088 q23x5f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0095 : Tree := (.leaf [o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0096 : Tree := (.leaf [o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0097 : Tree := (.leaf [o23x5358])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0098 : Tree := (.leaf [o23x5358])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0099 : Tree := (.split [o23x4967, o23x3004, o23x5022,
    o23x3218,
   o23x3626, o23x5320, o23x3146] q23x5f2_part_0095 q23x5f2_part_0096 q23x5f2_part_0097
    q23x5f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0100 : Tree := (.leaf [o23x5320])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0101 : Tree := (.leaf [o23x5370,o23x5359])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0104 : Tree := (.split [o23x4967, o23x3004, o23x5238,
    o23x5022, o23x5358, o23x3149, o23x3218, o23x3626,
   o23x5033] q23x5f2_part_0100 q23x5f2_part_0101 q23x5f2_part_0102 q23x5f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0105 : Tree := (.leaf [o23x5022])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0106 : Tree := (.leaf [o23x5237,o23x5022])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0107 : Tree := (.leaf [o23x5237])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0108 : Tree := (.leaf [o23x5237,o23x5022])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0109 : Tree := (.split
    [o23x4967,o23x5052,o23x5371,o23x5238,o23x5358,o23x3218,o23x3626] q23x5f2_part_0105
    q23x5f2_part_0106 q23x5f2_part_0107 q23x5f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0110 : Tree := (.leaf [o23x4967, o23x5371, o23x3572,
   o23x3626, o23x5320])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0111 : Tree := (.leaf [o23x4967,o23x5371,o23x3626,o23x5320])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0112 : Tree := (.leaf [o23x5088,o23x5371,o23x5237,o23x3512])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0113 : Tree := (.leaf [o23x5088,o23x3512,o23x5227])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0114 : Tree := (.split [o23x5238, o23x5022, o23x5212,
    o23x5358, o23x3218] q23x5f2_part_0110 q23x5f2_part_0111 q23x5f2_part_0112 q23x5f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0115 : Tree := (.split [o23x3188, o23x3159, o23x3163,
    o23x5005, o23x5090, o23x3144, o23x5354, o23x5350,
   o23x3581, o23x3147, o23x3054, o23x5096, o23x5020, o23x5014, o23x5061, o23x3346, o23x5144,
   o23x3622, o23x3055, o23x3245, o23x3641, o23x3680, o23x5257, o23x5351, o23x5357, o23x5325,
   o23x3221, o23x5353, o23x3252, o23x5369] q23x5f2_part_0099 q23x5f2_part_0104 q23x5f2_part_0109
    q23x5f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0116 : Tree := (.leaf [o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0117 : Tree := (.leaf [o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0118 : Tree := (.leaf [o23x5059,o23x3233])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0120 : Tree := (.split [o23x5237, o23x3512, o23x3543]
    q23x5f2_part_0116 q23x5f2_part_0117 q23x5f2_part_0118 q23x5f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0121 : Tree := (.leaf [o23x3512,o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0122 : Tree := (.leaf [o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0123 : Tree := (.leaf [o23x3512,o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0124 : Tree := (.leaf [o23x3512,o23x5020])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0125 : Tree := (.split [o23x5371,o23x5237] q23x5f2_part_0121
    q23x5f2_part_0122 q23x5f2_part_0123 q23x5f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0130 : Tree := (.split [o23x5237,o23x3512,o23x5059,o23x5185]
    q23x5f2_part_0126 q23x5f2_part_0127 q23x5f2_part_0128 q23x5f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0135 : Tree := (.split
    [o23x5237,o23x3512,o23x5056,o23x5059,o23x3233] q23x5f2_part_0131 q23x5f2_part_0132
    q23x5f2_part_0133 q23x5f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0136 : Tree := (.split [o23x3188, o23x5088, o23x3333,
    o23x3163, o23x5005, o23x5354, o23x3494, o23x5058,
   o23x3131, o23x5238, o23x5212, o23x3346, o23x5132, o23x5144, o23x3055, o23x3091, o23x5287,
   o23x3611, o23x3245, o23x3641, o23x3218, o23x3204, o23x3221, o23x5169, o23x5250] q23x5f2_part_0120
    q23x5f2_part_0125 q23x5f2_part_0130 q23x5f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0137 : Tree := (.leaf [o23x3084])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0138 : Tree := (.leaf [o23x3084])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0139 : Tree := (.leaf [o23x3930])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0140 : Tree := (.leaf [o23x3930])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0141 : Tree := (.split [o23x3188, o23x3386,
   o23x3163, o23x3565, o23x3308, o23x3843] q23x5f2_part_0137 q23x5f2_part_0138 q23x5f2_part_0139
    q23x5f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0142 : Tree := (.leaf [o23x5022, o23x3565,
   o23x5212, o23x3308])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0143 : Tree := (.leaf [o23x5020,o23x5022,o23x5212,o23x3680])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0144 : Tree := (.leaf [o23x5237,o23x3565,o23x5212])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0145 : Tree := (.leaf [o23x3565,o23x5212,o23x3308])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0146 : Tree := (.split [o23x3188, o23x3163, o23x5005,
    o23x3131, o23x5238, o23x5250] q23x5f2_part_0142 q23x5f2_part_0143 q23x5f2_part_0144
    q23x5f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0147 : Tree := (.leaf [o23x3522])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0149 : Tree := (.leaf [o23x5059])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0150 : Tree := (.leaf [o23x3522])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0151 : Tree := (.split [o23x3188, o23x3163, o23x5005,
    o23x5237, o23x5056, o23x3565, o23x5212, o23x3618] q23x5f2_part_0147 q23x5f2_part_0148
    q23x5f2_part_0149 q23x5f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0152 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0153 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0154 : Tree := (.leaf [o23x5115])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0155 : Tree := (.leaf [o23x3686])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0156 : Tree := (.split [o23x3386, o23x3522, o23x3224,
    o23x3163, o23x3565, o23x3843, o23x3930, o23x3314,
   o23x3316, o23x3321, o23x5372] q23x5f2_part_0152 q23x5f2_part_0153 q23x5f2_part_0154
    q23x5f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0157 : Tree := (.split [o23x5088, o23x3333, o23x5090,
    o23x5129, o23x3210, o23x3581, o23x3655, o23x3388,
   o23x3512, o23x5093, o23x5188, o23x5126, o23x5226, o23x5243, o23x5094, o23x3494, o23x5058,
   o23x5143, o23x5095, o23x5227, o23x5061, o23x3346, o23x5144, o23x5235, o23x5287, o23x3641,
   o23x3612, o23x3218, o23x3364, o23x3543, o23x3322, o23x5262, o23x5078, o23x5216, o23x3325,
   o23x5136, o23x3489, o23x5100, o23x5368, o23x5223, o23x3683] q23x5f2_part_0141 q23x5f2_part_0146
    q23x5f2_part_0151 q23x5f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0158 : Tree := (.split [o23x5051, o23x5101, o23x5135,
    o23x3578, o23x3271, o23x3525, o23x3211, o23x5241,
   o23x3257, o23x3656, o23x3639, o23x5124, o23x5175, o23x3556, o23x3246, o23x5199, o23x5023,
   o23x5323, o23x3532, o23x5336, o23x3220, o23x3216, o23x3647, o23x5024, o23x3534, o23x5362,
   o23x5229, o23x5246, o23x3634, o23x3613, o23x5066, o23x5230, o23x3660, o23x3540, o23x5239,
   o23x5105, o23x3602, o23x3405, o23x5363, o23x3661, o23x5076, o23x5077, o23x3664, o23x3150,
   o23x5258, o23x5081, o23x5364, o23x3666, o23x5099, o23x5200, o23x5365, o23x3592, o23x5366]
    q23x5f2_part_0094 q23x5f2_part_0115 q23x5f2_part_0136 q23x5f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0159 : Tree := (.leaf [o23x5229, o23x3548, o23x5379])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0160 : Tree := (.leaf [o23x5340,o23x5229,o23x3548])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0161 : Tree := (.leaf [o23x3522,o23x3548])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0163 : Tree := (.split [o23x5106, o23x3036, o23x5007,
    o23x3084, o23x5054, o23x3495,
   o23x3573, o23x3535, o23x3311, o23x3541, o23x5378] q23x5f2_part_0159 q23x5f2_part_0160
    q23x5f2_part_0161 q23x5f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0164 : Tree := (.leaf [o23x3188, o23x5054, o23x3495])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0165 : Tree := (.leaf [o23x3188,o23x3200])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0166 : Tree := (.leaf [o23x3188,o23x3522,o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0167 : Tree := (.leaf [o23x3522,o23x3311])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0168 : Tree := (.split [o23x5106, o23x3036, o23x5314,
    o23x5007, o23x3084, o23x5340, o23x3535, o23x5229,
   o23x3541, o23x5380, o23x5378, o23x3548] q23x5f2_part_0164 q23x5f2_part_0165 q23x5f2_part_0166
    q23x5f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0169 : Tree := (.leaf [o23x5106,o23x3036])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0170 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0171 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0172 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0173 : Tree := (.split
    [o23x5051,o23x3522,o23x3333,o23x3084,o23x3311] q23x5f2_part_0169 q23x5f2_part_0170
    q23x5f2_part_0171 q23x5f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0175 : Tree := (.leaf [o23x3639])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0176 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0177 : Tree := (.leaf [o23x3639,o23x3299])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0178 : Tree := (.split
    [o23x5051,o23x3522,o23x5106,o23x3036,o23x3495,o23x3311] q23x5f2_part_0174 q23x5f2_part_0175
    q23x5f2_part_0176 q23x5f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0179 : Tree := (.split [o23x5088, o23x3386, o23x5304,
    o23x5147, o23x3037,
   o23x3590, o23x5091, o23x3433, o23x3524, o23x5055, o23x5093, o23x3656, o23x5243, o23x5339,
   o23x3392, o23x5377, o23x3039, o23x3301, o23x3528, o23x5059, o23x5102, o23x5060, o23x5179,
   o23x3802, o23x3618, o23x5307, o23x3612, o23x3579, o23x5308, o23x3613, o23x3540, o23x3574,
   o23x5097, o23x5074] q23x5f2_part_0163 q23x5f2_part_0168 q23x5f2_part_0173 q23x5f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0180 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0181 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0182 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0183 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0184 : Tree := (.split [o23x3188, o23x5088, o23x3522,
    o23x3037, o23x3191, o23x3843] q23x5f2_part_0180 q23x5f2_part_0181 q23x5f2_part_0182
    q23x5f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0185 : Tree := (.leaf [o23x3522, o23x5052, o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0186 : Tree := (.leaf
    [o23x4967,o23x3215,o23x3149,o23x3647,o23x3041])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0187 : Tree := (.leaf [o23x5088,o23x3647,o23x5287,o23x5230])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0188 : Tree := (.leaf [o23x5088,o23x3386,o23x3522])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0189 : Tree := (.split [o23x3188, o23x3163, o23x5135,
    o23x3639, o23x5355, o23x5336, o23x5356, o23x5307] q23x5f2_part_0185 q23x5f2_part_0186
    q23x5f2_part_0187 q23x5f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0190 : Tree := (.leaf [o23x3188,o23x5088,o23x3386,o23x3522])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0191 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0192 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0193 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0194 : Tree := (.leaf [o23x3433,o23x3311])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0195 : Tree := (.split
    [o23x5088,o23x3386,o23x3522,o23x3512,o23x5059,o23x3272,o23x5074] q23x5f2_part_0191
    q23x5f2_part_0192 q23x5f2_part_0193 q23x5f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0196 : Tree := (.split [o23x5051, o23x5101, o23x3333,
    o23x5304, o23x5314, o23x3578, o23x3084, o23x5091,
   o23x5315, o23x5093, o23x5126, o23x3656, o23x5243, o23x3054, o23x5338, o23x5102, o23x5131,
   o23x5323, o23x3532, o23x5324, o23x5133, o23x5229, o23x3200, o23x3218, o23x3613, o23x3540,
   o23x5337, o23x3250, o23x5119, o23x3057, o23x5378, o23x3322, o23x5364, o23x5381, o23x5382,
   o23x5312] q23x5f2_part_0184 q23x5f2_part_0189 q23x5f2_part_0190 q23x5f2_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0197 : Tree := (.leaf [o23x3272])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0198 : Tree := (.leaf [o23x5135])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0199 : Tree := (.leaf [o23x5135])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0201 : Tree := (.split [o23x5304, o23x3433,
   o23x5102, o23x3311, o23x5383, o23x5074] q23x5f2_part_0197 q23x5f2_part_0198 q23x5f2_part_0199
    q23x5f2_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0202 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0203 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0204 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0205 : Tree := (.leaf [o23x5314,o23x5129,o23x5188,o23x3314])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0206 : Tree := (.split [o23x5304,o23x5135,o23x5102]
    q23x5f2_part_0202 q23x5f2_part_0203 q23x5f2_part_0204 q23x5f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0207 : Tree := (.leaf
    [o23x5135,o23x5129,o23x5188,o23x3656,o23x3930,o23x3314,o23x3316,o23x3321,o23x5216])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0208 : Tree := (.leaf [o23x5304,
   o23x5102])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0209 : Tree := (.leaf [o23x5135,o23x5102])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0210 : Tree := (.leaf [o23x5135,o23x5129,o23x3296])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0211 : Tree := (.leaf [o23x3296,o23x3392])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0212 : Tree := (.split [o23x3590, o23x3433, o23x3393,
    o23x3530, o23x3311, o23x5074, o23x3325] q23x5f2_part_0208 q23x5f2_part_0209 q23x5f2_part_0210
    q23x5f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0213 : Tree := (.split [o23x5088, o23x3386, o23x5051,
    o23x3522, o23x5101, o23x3333, o23x3578, o23x5091,
   o23x5315, o23x3388, o23x3512, o23x3525, o23x5093, o23x5126, o23x5243, o23x3494, o23x3639,
   o23x3298, o23x5058, o23x3301, o23x5096, o23x5131, o23x3306, o23x3843, o23x3540, o23x3317,
   o23x5283, o23x3322, o23x5372, o23x5364, o23x5100, o23x5368] q23x5f2_part_0201 q23x5f2_part_0206
    q23x5f2_part_0207 q23x5f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0218 : Tree := (.split [o23x5106, o23x5304, o23x3039]
    q23x5f2_part_0214 q23x5f2_part_0215 q23x5f2_part_0216 q23x5f2_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0223 : Tree := (.split [o23x5101,o23x5304,o23x3039,o23x5380]
    q23x5f2_part_0219 q23x5f2_part_0220 q23x5f2_part_0221 q23x5f2_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0224 : Tree := (.leaf [o23x5304,o23x3039])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0225 : Tree := (.leaf [o23x5304])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0226 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0227 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0228 : Tree := (.split
    [o23x5101,o23x3298,o23x3540,o23x5283,o23x5082] q23x5f2_part_0224 q23x5f2_part_0225
    q23x5f2_part_0226 q23x5f2_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0233 : Tree := (.split [o23x5101,o23x5089,o23x3039,o23x3807]
    q23x5f2_part_0229 q23x5f2_part_0230 q23x5f2_part_0231 q23x5f2_part_0232)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0234 : Tree := (.split [o23x5088, o23x3386, o23x5051,
    o23x3522, o23x3333, o23x3578, o23x3590, o23x5091,
   o23x5053, o23x3388, o23x3433, o23x3512, o23x5093, o23x5153, o23x5126, o23x5339, o23x3639,
   o23x3392, o23x3299, o23x5338, o23x3301, o23x5059, o23x5102, o23x5060, o23x3306, o23x3530,
   o23x5112, o23x3843, o23x3311, o23x5383, o23x3574, o23x5097, o23x3419, o23x3250, o23x5074,
   o23x5384, o23x3322, o23x5100, o23x3383, o23x5385] q23x5f2_part_0218 q23x5f2_part_0223
    q23x5f2_part_0228 q23x5f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0235 : Tree := (.split [o23x3224, o23x3619, o23x5090,
    o23x3210, o23x3581, o23x3655, o23x3211, o23x3686,
   o23x3297, o23x5094, o23x3508, o23x3572, o23x5095, o23x3688, o23x5227, o23x3565, o23x5061,
   o23x5234, o23x3308, o23x5332, o23x5373, o23x3216, o23x3309, o23x5138, o23x5318, o23x3534,
   o23x5235, o23x3198, o23x5374, o23x3538, o23x5065, o23x3202, o23x5066, o23x3617, o23x5069,
   o23x5146, o23x5105, o23x3594, o23x3543, o23x3689, o23x3690, o23x5266, o23x3691, o23x5320,
   o23x5361, o23x3692, o23x3627, o23x5262, o23x5098, o23x5099, o23x5375, o23x3259, o23x3262,
   o23x5376, o23x5259, o23x3695] q23x5f2_part_0179 q23x5f2_part_0196 q23x5f2_part_0213
    q23x5f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x5f2_part_0236 : Tree := (.split [] q23x5f2_part_0044 q23x5f2_part_0073
    q23x5f2_part_0158 q23x5f2_part_0235)

/-- Generated certificate tree. -/
noncomputable def q23x5f2 : Tree := q23x5f2_part_0236
theorem okq23x5f2 : (covered 23 dirs23 (2, 5, 5) (0, 1, 0) (1, 0, 1) q23x5f2 |||
  (sunMask% [
      "4z74/5z45/1z90/44z39/1z77/20003z15/64z120/2z13/11z20/c02z12/48201z13/4z134/202",
      "z32/1z86/2z14/20002z15/4z45/1z42/402z16/1z1060/4204z20/202z18/1z19/204z25/2z17",
      "7/401400014z35/2z13/1102z18/408z15/2z166/3002z15/400008z61/2z22/1z97/430az10/4",
      "00000004z13/1000az14/2z191/4z59/4008z10/4z989/40001z11/4z42/50000000024402z10/",
      "4z17/1z138/8z35/2402z15/4z12/1z36/40001z373/2z36/602z26/1010001z71/14020000000",
      "0010000009z147/404z10/8z1021/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
