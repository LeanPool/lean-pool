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


/-- Subdivision tree `q23x5f4` for the tripleq23x5face4 case. -/
noncomputable def q23x5f4_part_0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0002 : Tree := (.leaf [o23x5340, o23x5229, o23x2971])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0003 : Tree := (.leaf [o23x5340])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0004 : Tree := (.leaf [o23x5340,o23x5229])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0005 : Tree := (.leaf [o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0006 : Tree := (.split [o23x3188, o23x5304, o23x5090,
   o23x3084, o23x3167, o23x3149, o23x3292] q23x5f4_part_0002 q23x5f4_part_0003 q23x5f4_part_0004
    q23x5f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0007 : Tree := (.leaf [o23x3188, o23x5304, o23x3149])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0008 : Tree := (.leaf
    [o23x3015,o23x3622,o23x3149,o23x5462,o23x5430,o23x3789])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0009 : Tree := (.leaf
    [o23x5304,o23x3295,o23x3392,o23x3149,o23x3198,o23x5430])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0010 : Tree := (.leaf
    [o23x5263,o23x3795,o23x3198,o23x5462,o23x5430,o23x5463])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0011 : Tree := (.split [o23x3853, o23x3005, o23x5458,
    o23x5038, o23x3196, o23x5112, o23x5323, o23x3601,
   o23x3616, o23x3813, o23x4976, o23x3025, o23x3788, o23x5098, o23x5459, o23x5460, o23x5461,
   o23x3791] q23x5f4_part_0007 q23x5f4_part_0008 q23x5f4_part_0009 q23x5f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0012 : Tree := (.leaf [o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0013 : Tree := (.leaf [o23x3196])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0014 : Tree := (.leaf [o23x3301,o23x5059,o23x5262])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0015 : Tree := (.leaf [o23x3301,o23x5059])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0016 : Tree := (.split [o23x5088, o23x3224, o23x3619,
    o23x5304, o23x3295, o23x3084, o23x5054, o23x5094,
   o23x3392, o23x5038, o23x3306, o23x3198, o23x5179] q23x5f4_part_0012 q23x5f4_part_0013
    q23x5f4_part_0014 q23x5f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0017 : Tree := (.leaf [o23x3224,
   o23x3005, o23x5094, o23x5227, o23x3149, o23x5179, o23x5375])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0018 : Tree := (.leaf
    [o23x3578,o23x3005,o23x5462,o23x3025,o23x5461])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0019 : Tree := (.leaf
    [o23x5088,o23x3224,o23x3005,o23x5094,o23x3301,o23x5059])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0020 : Tree := (.leaf
    [o23x5088,o23x3224,o23x5094,o23x3301,o23x5059,o23x5462])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0021 : Tree := (.split [o23x5304, o23x3295, o23x5090,
    o23x3590, o23x5054, o23x5458, o23x3392, o23x5095,
   o23x3196, o23x5112, o23x3652, o23x5430, o23x3807, o23x5215, o23x5464] q23x5f4_part_0017
    q23x5f4_part_0018 q23x5f4_part_0019 q23x5f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0022 : Tree := (.split [o23x5007, o23x3210, o23x3003,
    o23x5036, o23x3571, o23x5339, o23x3794, o23x3572,
   o23x5124, o23x3688, o23x3039, o23x3528, o23x5102, o23x3556, o23x5060, o23x3557, o23x3308,
   o23x3532, o23x3220, o23x3216, o23x3309, o23x5138, o23x3090, o23x3599, o23x5342, o23x5062,
   o23x3825, o23x3843, o23x3611, o23x5065, o23x5308, o23x5275, o23x3699, o23x5455, o23x5456,
   o23x5364, o23x3866, o23x5121, o23x3060, o23x5457] q23x5f4_part_0006 q23x5f4_part_0011
    q23x5f4_part_0016 q23x5f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0023 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0024 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0025 : Tree := (.leaf [o23x5090, o23x3210, o23x3005,
    o23x3686, o23x5339, o23x5263, o23x3532, o23x3090,
   o23x3825, o23x3807, o23x5098])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0026 : Tree := (.leaf
    [o23x3001,o23x3295,o23x5091,o23x3686,o23x3807,o23x5468])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0027 : Tree := (.split [o23x3003, o23x5036, o23x5124,
    o23x5436, o23x5102, o23x5109, o23x5341,
   o23x5323, o23x5138, o23x3631, o23x3616, o23x3821, o23x4976, o23x5463, o23x3789, o23x5364,
   o23x5467, o23x3060, o23x5460, o23x5457, o23x3208] q23x5f4_part_0023 q23x5f4_part_0024
    q23x5f4_part_0025 q23x5f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0028 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0029 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0030 : Tree := (.leaf [o23x3652,o23x3762,o23x3807])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0031 : Tree := (.leaf [o23x3652,o23x3762])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0032 : Tree := (.split [o23x3001, o23x2950, o23x3590,
    o23x5091, o23x3426, o23x3003, o23x3686, o23x5138,
   o23x5469, o23x5424, o23x3616, o23x4976, o23x3789, o23x5043, o23x3061] q23x5f4_part_0028
    q23x5f4_part_0029 q23x5f4_part_0030 q23x5f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0033 : Tree := (.leaf [o23x3210, o23x3003, o23x5036])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0034 : Tree := (.leaf
    [o23x3001,o23x3003,o23x3616,o23x5471,o23x5463])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0035 : Tree := (.leaf
    [o23x3210,o23x3003,o23x5036,o23x3301,o23x5066])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0036 : Tree := (.leaf [o23x3001,o23x3459,o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0037 : Tree := (.split [o23x3295, o23x5090, o23x3578,
    o23x3590, o23x5091, o23x3686, o23x5339, o23x3392,
   o23x3258, o23x3652, o23x3532, o23x5138, o23x3631, o23x5374, o23x5065, o23x3807, o23x5215,
   o23x5470, o23x5233, o23x5468, o23x5464, o23x3208] q23x5f4_part_0033 q23x5f4_part_0034
    q23x5f4_part_0035 q23x5f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0038 : Tree := (.leaf [o23x3003,
   o23x5138, o23x3631, o23x4976, o23x5472])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0039 : Tree := (.leaf [o23x5034,o23x3003])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0040 : Tree := (.leaf [o23x5034,o23x5215])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0041 : Tree := (.leaf [o23x5034,o23x5207,o23x5472])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0042 : Tree := (.split [o23x3001, o23x2950, o23x3590,
    o23x5091, o23x3426, o23x5152, o23x3520, o23x3686,
   o23x5339, o23x3652, o23x5469, o23x5424, o23x3762, o23x3616, o23x3807] q23x5f4_part_0038
    q23x5f4_part_0039 q23x5f4_part_0040 q23x5f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0043 : Tree := (.split [o23x5007, o23x3772, o23x3853,
    o23x5054, o23x5458, o23x3571, o23x3794, o23x3795,
   o23x3052, o23x5271, o23x3039, o23x5038, o23x5060, o23x3196, o23x3306, o23x5112, o23x3601,
   o23x3599, o23x5342, o23x5062, o23x3843, o23x5443, o23x5430, o23x3612, o23x3699, o23x5465,
   o23x3788, o23x5451, o23x5455, o23x5456, o23x3866, o23x5121, o23x5459, o23x3867, o23x3791,
   o23x5466] q23x5f4_part_0027 q23x5f4_part_0032 q23x5f4_part_0037 q23x5f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0044 : Tree := (.split [o23x5286, o23x3036, o23x5035,
    o23x5147, o23x3037, o23x3832, o23x5243,
    o23x5150, o23x5108, o23x3496, o23x3568, o23x3573, o23x5141, o23x5333, o23x5344, o23x5343,
    o23x5334, o23x3535, o23x3833, o23x3509, o23x5025, o23x5307, o23x3566, o23x5452, o23x5453,
    o23x5454, o23x5145, o23x3837, o23x3838, o23x3839, o23x5236, o23x5044, o23x5379, o23x5449,
    o23x3570, o23x5049, o23x3842] q23x5f4_part_0000 q23x5f4_part_0001 q23x5f4_part_0022
    q23x5f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0045 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0046 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0047 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0048 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0049 : Tree := (.leaf [o23x3652, o23x4976])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0050 : Tree := (.leaf [o23x5479])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0051 : Tree := (.leaf [o23x3652])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0052 : Tree := (.leaf [o23x5479,o23x3652])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0053 : Tree := (.split [o23x5034, o23x5270, o23x5458,
    o23x3832, o23x5386, o23x5060, o23x5151, o23x3807,
   o23x5121, o23x5236, o23x5478] q23x5f4_part_0049 q23x5f4_part_0050 q23x5f4_part_0051
    q23x5f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0054 : Tree := (.leaf [o23x5236])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0055 : Tree := (.leaf [o23x5458,o23x3879,o23x5431])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0056 : Tree := (.leaf [o23x3783,o23x3879,o23x5236])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0057 : Tree := (.leaf [o23x3783,o23x3879,o23x3785])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0058 : Tree := (.split [o23x5034, o23x3049, o23x5398,
    o23x3780, o23x3492, o23x5294, o23x5480, o23x3821,
   o23x3807] q23x5f4_part_0054 q23x5f4_part_0055 q23x5f4_part_0056 q23x5f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0059 : Tree := (.split [o23x5286, o23x3036, o23x5035,
    o23x5091, o23x3853, o23x5054, o23x3859, o23x3686,
   o23x5271, o23x3193, o23x5141, o23x3197, o23x5469, o23x5207, o23x5324, o23x5342, o23x3762,
   o23x5334, o23x3535, o23x3509, o23x3843, o23x5274, o23x5064, o23x3699, o23x5107, o23x5459,
   o23x5267, o23x5466, o23x3842] q23x5f4_part_0047 q23x5f4_part_0048 q23x5f4_part_0053
    q23x5f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0060 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0061 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0062 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0063 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0064 : Tree := (.leaf [o23x3509,o23x3783,o23x3785,o23x5107])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0065 : Tree := (.leaf [o23x3509,o23x3783,o23x3785,o23x5284])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0066 : Tree := (.split [o23x4989, o23x3686, o23x5469,
    o23x5334, o23x3879, o23x5274, o23x5139, o23x3816,
   o23x5459] q23x5f4_part_0062 q23x5f4_part_0063 q23x5f4_part_0064 q23x5f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0067 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0068 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0069 : Tree := (.leaf
    [o23x5469,o23x5334,o23x3509,o23x3816,o23x5459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0070 : Tree := (.leaf [o23x3344,o23x3751,o23x3509,o23x3816])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0071 : Tree := (.split [o23x3686, o23x3783, o23x3879,
    o23x5274, o23x5139, o23x3785, o23x5481, o23x5284] q23x5f4_part_0067 q23x5f4_part_0068
    q23x5f4_part_0069 q23x5f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0072 : Tree := (.split [o23x5286, o23x5034, o23x3049,
    o23x3702, o23x5398, o23x5407, o23x5054, o23x3780,
   o23x3477, o23x5152, o23x3520, o23x4972, o23x5421, o23x3193, o23x3492, o23x3424, o23x3197,
   o23x5207, o23x5294, o23x5344, o23x5342, o23x3762, o23x5064, o23x5431, o23x3821, o23x5302,
   o23x3807, o23x5278] q23x5f4_part_0060 q23x5f4_part_0061 q23x5f4_part_0066 q23x5f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0073 : Tree := (.split [o23x3001, o23x2950, o23x5349,
    o23x3590, o23x3426, o23x3892, o23x5150, o23x5473,
   o23x3052, o23x3275, o23x3273, o23x3277, o23x5440, o23x5417, o23x5347, o23x5424, o23x3616,
   o23x3813, o23x5443, o23x3862, o23x5474, o23x5475, o23x3854, o23x5454, o23x3789, o23x5277,
   o23x3866, o23x5043, o23x5439, o23x5476, o23x3570, o23x5049, o23x5477, o23x4986] q23x5f4_part_0045
    q23x5f4_part_0046 q23x5f4_part_0059 q23x5f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0074 : Tree := (.leaf [o23x3509, o23x3548, o23x5379])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0075 : Tree := (.leaf [o23x3571,o23x3509,o23x5379])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0077 : Tree := (.leaf [o23x5051,o23x5379])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0078 : Tree := (.split [o23x3224, o23x5304, o23x5035,
    o23x3037, o23x3581, o23x5227,
   o23x5234, o23x5307, o23x3835, o23x5452, o23x5262] q23x5f4_part_0074 q23x5f4_part_0075
    q23x5f4_part_0076 q23x5f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0079 : Tree := (.leaf [o23x5286, o23x3581, o23x5227])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0080 : Tree := (.leaf [o23x5286,o23x5462])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0081 : Tree := (.leaf [o23x5051,o23x5262])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0082 : Tree := (.leaf [o23x5286,o23x5051,o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0083 : Tree := (.split [o23x3224, o23x5304, o23x5035,
    o23x3037, o23x3772, o23x3571, o23x3509, o23x5307,
   o23x3835, o23x3510, o23x5452, o23x5379] q23x5f4_part_0079 q23x5f4_part_0080 q23x5f4_part_0081
    q23x5f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0085 : Tree := (.leaf [o23x3299])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0086 : Tree := (.leaf [o23x5057,o23x3299])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0087 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0088 : Tree := (.split
    [o23x5051,o23x3522,o23x3224,o23x5304,o23x5227,o23x5262] q23x5f4_part_0084 q23x5f4_part_0085
    q23x5f4_part_0086 q23x5f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0089 : Tree := (.leaf [o23x3224,o23x5304])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0090 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0091 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0092 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0093 : Tree := (.split
    [o23x5051,o23x3522,o23x5089,o23x5035,o23x5262] q23x5f4_part_0089 q23x5f4_part_0090
    q23x5f4_part_0091 q23x5f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0094 : Tree := (.split [o23x5088, o23x3386, o23x3036,
    o23x5090, o23x3578,
   o23x5007, o23x3210, o23x3524, o23x5153, o23x3686, o23x3297, o23x5243, o23x5094, o23x3575,
   o23x3572, o23x5095, o23x3039, o23x3301, o23x5108, o23x5059, o23x5102, o23x3308, o23x3535,
   o23x5179, o23x5374, o23x3618, o23x3611, o23x3566, o23x5430, o23x5065, o23x5453, o23x5080,
   o23x5098, o23x5456] q23x5f4_part_0078 q23x5f4_part_0083 q23x5f4_part_0088 q23x5f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0095 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0096 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0097 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0098 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0099 : Tree := (.split [o23x5286, o23x3386, o23x5051,
    o23x5007, o23x5458, o23x5066] q23x5f4_part_0095 q23x5f4_part_0096 q23x5f4_part_0097
    q23x5f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0100 : Tree := (.leaf [o23x5051, o23x3295, o23x5344])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0101 : Tree := (.leaf
    [o23x2950,o23x5007,o23x5469,o23x5207,o23x5344])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0102 : Tree := (.leaf [o23x5088,o23x3386,o23x5051])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0103 : Tree := (.leaf [o23x3386,o23x5207,o23x5245,o23x3783])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0104 : Tree := (.split [o23x5286, o23x5034, o23x3426,
    o23x5421, o23x3193, o23x3197, o23x3762, o23x3535] q23x5f4_part_0100 q23x5f4_part_0101
    q23x5f4_part_0102 q23x5f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0105 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0106 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0107 : Tree := (.leaf [o23x5094,o23x5262])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0108 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0109 : Tree := (.split
    [o23x5088,o23x3386,o23x5051,o23x3297,o23x3301,o23x5470,o23x5080] q23x5f4_part_0105
    q23x5f4_part_0106 q23x5f4_part_0107 q23x5f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0110 : Tree := (.leaf [o23x5286,o23x5088,o23x3386,o23x5051])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0111 : Tree := (.split [o23x3522, o23x3459, o23x5089,
    o23x3036, o23x5035, o23x3578, o23x5091, o23x3772,
   o23x3853, o23x3524, o23x5153, o23x3389, o23x3686, o23x5473, o23x3039, o23x3258, o23x3761,
   o23x3782, o23x3631, o23x3616, o23x5334, o23x5462, o23x3509, o23x5443, o23x5274, o23x3835,
   o23x5071, o23x5491, o23x3510, o23x3845, o23x3865, o23x5472, o23x5492, o23x5121, o23x3633,
   o23x3842] q23x5f4_part_0099 q23x5f4_part_0104 q23x5f4_part_0109 q23x5f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0116 : Tree := (.split [o23x3224, o23x3036, o23x5102]
    q23x5f4_part_0112 q23x5f4_part_0113 q23x5f4_part_0114 q23x5f4_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0121 : Tree := (.split [o23x3459,o23x3036,o23x5102,o23x3510]
    q23x5f4_part_0117 q23x5f4_part_0118 q23x5f4_part_0119 q23x5f4_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0126 : Tree := (.split [o23x3459,o23x3333,o23x5102,o23x5105]
    q23x5f4_part_0122 q23x5f4_part_0123 q23x5f4_part_0124 q23x5f4_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0127 : Tree := (.leaf [o23x3036,o23x5102])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0128 : Tree := (.leaf [o23x3036])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0129 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0130 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0131 : Tree := (.split
    [o23x3459,o23x5058,o23x3510,o23x3419,o23x5240] q23x5f4_part_0127 q23x5f4_part_0128
    q23x5f4_part_0129 q23x5f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0132 : Tree := (.split [o23x5088, o23x3386, o23x5051,
    o23x3522, o23x5089, o23x5090, o23x3578, o23x5091,
   o23x5053, o23x3388, o23x3389, o23x3656, o23x3686, o23x3297, o23x5094, o23x5057, o23x3572,
   o23x5095, o23x3299, o23x3039, o23x3301, o23x5059, o23x3258, o23x3565, o23x5151, o23x5061,
   o23x3308, o23x5066, o23x5071, o23x5383, o23x5384, o23x5262, o23x5080, o23x5492, o23x5082,
   o23x5098, o23x5456, o23x3383, o23x5385] q23x5f4_part_0116 q23x5f4_part_0121 q23x5f4_part_0126
    q23x5f4_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0133 : Tree := (.leaf [o23x5470])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0134 : Tree := (.leaf [o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0136 : Tree := (.leaf [o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0137 : Tree := (.split [o23x3036, o23x5094,
   o23x3039, o23x5384, o23x5262, o23x5080] q23x5f4_part_0133 q23x5f4_part_0134 q23x5f4_part_0135
    q23x5f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0138 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0139 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0140 : Tree := (.leaf [o23x5407,o23x3772,o23x3438,o23x5076])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0141 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0142 : Tree := (.split [o23x3036,o23x3426,o23x3039]
    q23x5f4_part_0138 q23x5f4_part_0139 q23x5f4_part_0140 q23x5f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0143 : Tree := (.leaf [o23x3036,
   o23x3039])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0144 : Tree := (.leaf [o23x3426,o23x3039])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0145 : Tree := (.leaf [o23x5056,o23x5095])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0146 : Tree := (.leaf [o23x3335,o23x3426,o23x5056])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0147 : Tree := (.split [o23x5090, o23x5094, o23x5244,
    o23x5151, o23x5073, o23x5262, o23x5080] q23x5f4_part_0143 q23x5f4_part_0144 q23x5f4_part_0145
    q23x5f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0148 : Tree := (.leaf
    [o23x5407,o23x3426,o23x5153,o23x3438,o23x5148,o23x5070,o23x5073,o23x3419,o23x5076])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0149 : Tree := (.split [o23x5088, o23x3386, o23x5051,
    o23x3522, o23x3459, o23x5089, o23x3578, o23x5091,
   o23x5053, o23x3853, o23x3524, o23x3389, o23x3686, o23x3297, o23x5150, o23x3298, o23x5058,
   o23x5143, o23x3299, o23x3492, o23x5059, o23x5061, o23x3761, o23x5066, o23x3364, o23x5071,
   o23x3510, o23x3845, o23x5240, o23x5079, o23x3882, o23x3651] q23x5f4_part_0137 q23x5f4_part_0142
    q23x5f4_part_0147 q23x5f4_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0150 : Tree := (.split [o23x5106, o23x5349, o23x5147,
    o23x3590, o23x5270, o23x5054, o23x3433, o23x5055,
   o23x5093, o23x5152, o23x5339, o23x3392, o23x5263, o23x3495, o23x5109, o23x5060, o23x3573,
   o23x3306, o23x5112, o23x3652, o23x3601, o23x5141, o23x3599, o23x5342, o23x5062, o23x3823,
   o23x3825, o23x5482, o23x3802, o23x5348, o23x3843, o23x5483, o23x3612, o23x3484, o23x5484,
   o23x3311, o23x5149, o23x3594, o23x5097, o23x5485, o23x5486, o23x3847, o23x3807, o23x3699,
   o23x5107, o23x5233, o23x5487, o23x3851, o23x5459, o23x5217, o23x5488, o23x5489, o23x5490,
   o23x3604, o23x5299, o23x5196] q23x5f4_part_0094 q23x5f4_part_0111 q23x5f4_part_0132
    q23x5f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0151 : Tree := (.leaf [o23x2950, o23x5458,
   o23x3832, o23x3599, o23x5477])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0152 : Tree := (.leaf
    [o23x2950,o23x3832,o23x5386,o23x3879,o23x5477])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0153 : Tree := (.leaf [o23x3386,o23x3631,o23x5245,o23x5496])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0154 : Tree := (.leaf
    [o23x2950,o23x5386,o23x5245,o23x5496,o23x5497])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0155 : Tree := (.split [o23x3036,
   o23x5035, o23x5270, o23x3052, o23x3652, o23x3197, o23x5424, o23x5301, o23x5472, o23x5107,
   o23x3839, o23x3851, o23x5043, o23x5439, o23x5049, o23x3842] q23x5f4_part_0151 q23x5f4_part_0152
    q23x5f4_part_0153 q23x5f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0156 : Tree := (.leaf [o23x3036, o23x5035, o23x3780,
   o23x3344])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0157 : Tree := (.leaf
    [o23x3036,o23x4989,o23x3780,o23x3344,o23x5431])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0158 : Tree := (.leaf [o23x3036,o23x5035,o23x3344,o23x5472])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0159 : Tree := (.leaf [o23x3780,o23x3344,o23x5245,o23x5477])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0160 : Tree := (.split [o23x2950, o23x3049, o23x5407,
    o23x3052, o23x5440, o23x3879, o23x3821, o23x3785,
   o23x5107, o23x3839, o23x5043, o23x5439, o23x3792] q23x5f4_part_0156 q23x5f4_part_0157
    q23x5f4_part_0158 q23x5f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0161 : Tree := (.leaf [o23x3036, o23x3052,
   o23x3631])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0162 : Tree := (.leaf [o23x3036,o23x5386,o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0163 : Tree := (.leaf [o23x5088,o23x3036])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0164 : Tree := (.leaf [o23x5088,o23x5066])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0165 : Tree := (.split [o23x3386, o23x5035, o23x5407,
    o23x5226, o23x3392, o23x3298, o23x3039, o23x3344,
   o23x5060, o23x3197, o23x5245, o23x5107, o23x5496, o23x5049] q23x5f4_part_0161 q23x5f4_part_0162
    q23x5f4_part_0163 q23x5f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0166 : Tree := (.leaf [o23x3839])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0167 : Tree := (.leaf [o23x2950])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0169 : Tree := (.leaf [o23x3781])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0170 : Tree := (.split [o23x3386, o23x3049, o23x5226,
    o23x3052, o23x3495, o23x3344, o23x5245, o23x5498,
   o23x3879] q23x5f4_part_0166 q23x5f4_part_0167 q23x5f4_part_0168 q23x5f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0171 : Tree := (.split [o23x5286, o23x5197, o23x5034,
    o23x5147, o23x3590, o23x5054, o23x3686, o23x5473,
   o23x5143, o23x3273, o23x3306, o23x5112, o23x3601, o23x5347, o23x5480, o23x5443, o23x3569,
   o23x5302, o23x3699, o23x5121, o23x5459, o23x5476, o23x3882, o23x5466] q23x5f4_part_0155
    q23x5f4_part_0160 q23x5f4_part_0165 q23x5f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0172 : Tree := (.leaf [o23x5344])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0173 : Tree := (.leaf [o23x5344])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0174 : Tree := (.leaf [o23x3751])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0175 : Tree := (.leaf [o23x3751])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0176 : Tree := (.split [o23x2950, o23x3780, o23x3052,
    o23x5443,
   o23x5043, o23x5459, o23x5477] q23x5f4_part_0172 q23x5f4_part_0173 q23x5f4_part_0174
    q23x5f4_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0177 : Tree := (.leaf [o23x5459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0178 : Tree := (.leaf [o23x3769,o23x3816])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0181 : Tree := (.split [o23x2950, o23x3780, o23x3052,
    o23x5344, o23x3751, o23x5443, o23x5043, o23x3292] q23x5f4_part_0177 q23x5f4_part_0178
    q23x5f4_part_0179 q23x5f4_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0182 : Tree := (.leaf [o23x2950, o23x3780, o23x5339,
   o23x5043, o23x5459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0183 : Tree := (.leaf [o23x2950,o23x3780,o23x5043,o23x5459])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0184 : Tree := (.leaf [o23x3386,o23x5226,o23x3495])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0185 : Tree := (.leaf [o23x3386,o23x3814,o23x3780,o23x5226])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0186 : Tree := (.split [o23x3052, o23x3475, o23x3781,
    o23x3751, o23x5443] q23x5f4_part_0182 q23x5f4_part_0183 q23x5f4_part_0184 q23x5f4_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0187 : Tree := (.leaf [o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0188 : Tree := (.leaf [o23x3814,o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0189 : Tree := (.leaf [o23x3814,o23x3052])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0190 : Tree := (.leaf [o23x3814])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0191 : Tree := (.split
    [o23x2950,o23x3295,o23x3780,o23x3475,o23x3751,o23x5443,o23x5043] q23x5f4_part_0187
    q23x5f4_part_0188 q23x5f4_part_0189 q23x5f4_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0192 : Tree := (.split [o23x5286, o23x5197, o23x5034,
    o23x3049, o23x3702, o23x5407, o23x3590, o23x5054,
   o23x3892, o23x5473, o23x5386, o23x3708, o23x3273, o23x3492, o23x3344, o23x5158, o23x3306,
   o23x5294, o23x5347, o23x5498, o23x3879, o23x5431, o23x5301, o23x3821, o23x3785, o23x3862,
   o23x5302, o23x5439, o23x5476, o23x3792] q23x5f4_part_0176 q23x5f4_part_0181 q23x5f4_part_0186
    q23x5f4_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0193 : Tree := (.leaf [o23x5035])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0194 : Tree := (.leaf [o23x5035])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0195 : Tree := (.leaf [o23x5148])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0196 : Tree := (.leaf [o23x5148])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0197 : Tree := (.split [o23x5286, o23x5088,
   o23x5034, o23x5060, o23x5112, o23x5066] q23x5f4_part_0193 q23x5f4_part_0194 q23x5f4_part_0195
    q23x5f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0198 : Tree := (.leaf [o23x3052, o23x5060,
   o23x3781, o23x5112])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0199 : Tree := (.leaf [o23x3052,o23x3273,o23x3781,o23x5498])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0200 : Tree := (.leaf [o23x5060,o23x3781,o23x5112])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0201 : Tree := (.leaf [o23x3814,o23x3781,o23x5112])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0202 : Tree := (.split [o23x5286, o23x5034, o23x3049,
    o23x3475, o23x5303, o23x3812] q23x5f4_part_0198 q23x5f4_part_0199 q23x5f4_part_0200
    q23x5f4_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0203 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0204 : Tree := (.leaf [o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0205 : Tree := (.leaf [o23x5093])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0206 : Tree := (.leaf [o23x3474])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0207 : Tree := (.split [o23x5088, o23x5051, o23x5106,
    o23x5034, o23x5112, o23x5148, o23x5066, o23x5409,
   o23x5070, o23x3419, o23x5076] q23x5f4_part_0203 q23x5f4_part_0204 q23x5f4_part_0205
    q23x5f4_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0208 : Tree := (.leaf [o23x5051])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0210 : Tree := (.leaf [o23x5051])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0211 : Tree := (.leaf [o23x3301])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0212 : Tree := (.split [o23x5286, o23x5034, o23x3049,
    o23x3814, o23x3296, o23x3781, o23x5112, o23x5179] q23x5f4_part_0208 q23x5f4_part_0209
    q23x5f4_part_0210 q23x5f4_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0213 : Tree := (.split [o23x3386, o23x5089, o23x5147,
    o23x5407, o23x3590, o23x5053, o23x5270, o23x5054,
   o23x3433, o23x3524, o23x3512, o23x3389, o23x3438, o23x3686, o23x5226, o23x3494, o23x3392,
   o23x3298, o23x5143, o23x3495, o23x3344, o23x5158, o23x3306, o23x3652, o23x5245, o23x5443,
   o23x5431, o23x5065, o23x3311, o23x5071, o23x3498, o23x5073, o23x3744, o23x5075, o23x3370,
   o23x5107, o23x5218, o23x5268, o23x3882, o23x3651, o23x5496] q23x5f4_part_0197 q23x5f4_part_0202
    q23x5f4_part_0207 q23x5f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0214 : Tree := (.leaf [o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0215 : Tree := (.leaf [o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0217 : Tree := (.leaf [o23x3301,o23x5284])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0218 : Tree := (.split [o23x3814, o23x5226, o23x5107]
    q23x5f4_part_0214 q23x5f4_part_0215 q23x5f4_part_0216 q23x5f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0219 : Tree := (.leaf [o23x5226,o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0220 : Tree := (.leaf [o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0221 : Tree := (.leaf [o23x5226,o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0222 : Tree := (.leaf [o23x5226,o23x3273])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0223 : Tree := (.split [o23x3814,o23x3780] q23x5f4_part_0219
    q23x5f4_part_0220 q23x5f4_part_0221 q23x5f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0228 : Tree := (.split
    [o23x3814,o23x3296,o23x5226,o23x3301,o23x5284] q23x5f4_part_0224 q23x5f4_part_0225
    q23x5f4_part_0226 q23x5f4_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0233 : Tree := (.split [o23x3814,o23x5226,o23x3301,o23x3462]
    q23x5f4_part_0229 q23x5f4_part_0230 q23x5f4_part_0231 q23x5f4_part_0232)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0234 : Tree := (.split [o23x5286, o23x3386, o23x5034,
    o23x5089, o23x3049, o23x3702, o23x3298, o23x5143,
   o23x3475, o23x5303, o23x3344, o23x3781, o23x3568, o23x5158, o23x5016, o23x5294, o23x5245,
   o23x3879, o23x5443, o23x5431, o23x5275, o23x5302, o23x5437, o23x3379, o23x3812] q23x5f4_part_0218
    q23x5f4_part_0223 q23x5f4_part_0228 q23x5f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0235 : Tree := (.split [o23x3522, o23x3459, o23x5091,
    o23x3426, o23x5427, o23x5153, o23x5127, o23x5152,
   o23x3520, o23x5150, o23x5421, o23x5271, o23x3478, o23x3496, o23x3278, o23x3424, o23x5272,
   o23x5141, o23x3081, o23x5207, o23x5342, o23x5343, o23x3762, o23x3616, o23x5334, o23x3461,
   o23x3885, o23x3509, o23x3783, o23x3843, o23x5274, o23x5064, o23x5068, o23x3313, o23x3314,
   o23x5493, o23x5279, o23x3845, o23x5295, o23x3316, o23x3516, o23x5450, o23x5494, o23x3455,
   o23x3807, o23x3788, o23x5453, o23x3407, o23x5122, o23x5478, o23x3763, o23x5278, o23x5495]
    q23x5f4_part_0171 q23x5f4_part_0192 q23x5f4_part_0213 q23x5f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x5f4_part_0236 : Tree := (.split [] q23x5f4_part_0044 q23x5f4_part_0073
    q23x5f4_part_0150 q23x5f4_part_0235)

/-- Generated certificate tree. -/
noncomputable def q23x5f4 : Tree := q23x5f4_part_0236
theorem okq23x5f4 : (covered 23 dirs23 (2, 5, 5) (0, 0, 1) (1, 1, 0) q23x5f4 |||
  (sunMask% [
      "220001z18/44z29/2z83/2018400101z22/10a004z90/8000800002z101/2z33/402z31/8z134/",
      "4z30/80000000022z53/20000002z107/48z22/1z85/84z32/4z33/20404z23/28z18/4z117/20",
      "cz18/60000004z41/8cz21/20004z178/202z18/1z46/80820208z18/8z100/2z31/4z185/824a",
      "082z15/60001002z116/4z53/408z21/1z1037/5000000002z966/404z10/8004z17/4z33/2z10",
      "3/4z33/2z248/1az24/22z41/98z21/2002z30/1z190/84z16/2z14/44004z59/58z22/302z39/",
      "8z99/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
