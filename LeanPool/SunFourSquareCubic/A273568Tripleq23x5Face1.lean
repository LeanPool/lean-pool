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


/-- Subdivision tree `q23x5f1` for the tripleq23x5face1 case. -/
noncomputable def q23x5f1_part_0000 : Tree := (.leaf [o23x3039,
    o23x5102])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0002 : Tree := (.leaf [o23x5102])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0003 : Tree := (.leaf [o23x3039])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0004 : Tree := (.split [o23x5101, o23x3459] q23x5f1_part_0000
    q23x5f1_part_0001 q23x5f1_part_0002 q23x5f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0005 : Tree := (.leaf [o23x5103,o23x5104])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0006 : Tree := (.leaf [o23x5103,o23x5104])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0007 : Tree := (.leaf [o23x5103])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0008 : Tree := (.leaf [o23x5104])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0009 : Tree := (.split [o23x5101,o23x3459] q23x5f1_part_0005
    q23x5f1_part_0006 q23x5f1_part_0007 q23x5f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0014 : Tree := (.split
    [o23x5101,o23x3224,o23x5103,o23x5105,o23x3543] q23x5f1_part_0010 q23x5f1_part_0011
    q23x5f1_part_0012 q23x5f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0019 : Tree := (.split
    [o23x5106,o23x3459,o23x5104,o23x3807,o23x5107] q23x5f1_part_0015 q23x5f1_part_0016
    q23x5f1_part_0017 q23x5f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0020 : Tree := (.split [o23x5088, o23x3386, o23x3333,
    o23x5089, o23x5090, o23x3578, o23x3590, o23x5091, o23x3433, o23x5092, o23x5093, o23x3686,
    o23x5094, o23x3868, o23x3392, o23x5095, o23x3492, o23x5096, o23x3565, o23x3594, o23x5097,
    o23x5098, o23x5099, o23x5100, o23x3651] q23x5f1_part_0004 q23x5f1_part_0009 q23x5f1_part_0014
    q23x5f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0021 : Tree := (.leaf [o23x5090,
   o23x3590])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0022 : Tree := (.leaf [o23x5124,o23x3496])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0023 : Tree := (.leaf [o23x5124,o23x5125])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0024 : Tree := (.leaf [o23x3496,o23x3700])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0025 : Tree := (.split [o23x5088, o23x3386, o23x5123,
    o23x3492, o23x5096] q23x5f1_part_0021 q23x5f1_part_0022 q23x5f1_part_0023 q23x5f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0026 : Tree := (.leaf [o23x5127,o23x3257])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0027 : Tree := (.leaf [o23x3334,o23x5128])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0028 : Tree := (.leaf [o23x3334,o23x5128])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0029 : Tree := (.leaf [o23x3334,o23x5128])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0030 : Tree := (.split
    [o23x5088,o23x3386,o23x3504,o23x3389,o23x5126] q23x5f1_part_0026 q23x5f1_part_0027
    q23x5f1_part_0028 q23x5f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0031 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0032 : Tree := (.leaf [o23x5135,o23x3335])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0033 : Tree := (.leaf [o23x5135,o23x3534,o23x3725,o23x5136])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0034 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0035 : Tree := (.split [o23x5088, o23x5129, o23x5130,
    o23x3925, o23x3389, o23x3257, o23x5126, o23x5094,
   o23x3868, o23x5131, o23x5132, o23x5133, o23x3599, o23x3844, o23x5134] q23x5f1_part_0031
    q23x5f1_part_0032 q23x5f1_part_0033 q23x5f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0036 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0037 : Tree := (.leaf [o23x5129,o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0038 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0039 : Tree := (.leaf [o23x3426,o23x5141,o23x3370,o23x5142])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0040 : Tree := (.split [o23x3386, o23x3335, o23x5137,
    o23x3504, o23x3433, o23x5092, o23x3389, o23x5127,
   o23x5126, o23x3568, o23x3761, o23x5138, o23x3782, o23x5139, o23x5140] q23x5f1_part_0036
    q23x5f1_part_0037 q23x5f1_part_0038 q23x5f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0041 : Tree := (.split [o23x5101, o23x3459, o23x3333,
    o23x5089, o23x3392, o23x5095, o23x3688, o23x5103,
   o23x5108, o23x3528, o23x5104, o23x5109, o23x3565, o23x5110, o23x3819, o23x5111, o23x3742,
   o23x5112, o23x3398, o23x3751, o23x5113, o23x3784, o23x3681, o23x5114, o23x5115, o23x5116,
   o23x3405, o23x5117, o23x5118, o23x5119, o23x3474, o23x5120, o23x3434, o23x5121, o23x5122,
   o23x3949] q23x5f1_part_0025 q23x5f1_part_0030 q23x5f1_part_0035 q23x5f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0043 : Tree := (.leaf [o23x5129])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0044 : Tree := (.leaf [o23x5135,o23x5129])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0046 : Tree := (.split [o23x3224, o23x3590, o23x3525,
    o23x3686, o23x3530, o23x5146, o23x5105, o23x5098] q23x5f1_part_0042 q23x5f1_part_0043
    q23x5f1_part_0044 q23x5f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0047 : Tree := (.leaf [o23x5135,o23x3211])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0048 : Tree := (.leaf [o23x5135])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0049 : Tree := (.leaf [o23x5135,o23x3211])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0050 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0051 : Tree := (.split
    [o23x5089,o23x5129,o23x3525,o23x3742,o23x5115,o23x5105] q23x5f1_part_0047 q23x5f1_part_0048
    q23x5f1_part_0049 q23x5f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0052 : Tree := (.leaf [o23x3224,
   o23x5146])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0053 : Tree := (.leaf [o23x3474])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0054 : Tree := (.leaf [o23x3224,o23x5146])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0055 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0056 : Tree := (.split [o23x5135, o23x5129, o23x3525,
    o23x3211, o23x3656, o23x3686, o23x3742] q23x5f1_part_0052 q23x5f1_part_0053 q23x5f1_part_0054
    q23x5f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0058 : Tree := (.leaf [o23x5129])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0059 : Tree := (.leaf [o23x5129])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0060 : Tree := (.leaf [o23x5104])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0061 : Tree := (.split [o23x3459,o23x5089,o23x3590]
    q23x5f1_part_0057 q23x5f1_part_0058 q23x5f1_part_0059 q23x5f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0062 : Tree := (.split [o23x5088, o23x3386, o23x5101,
    o23x3333, o23x3578, o23x5091, o23x3210, o23x5126,
   o23x5094, o23x5123, o23x3392, o23x5143, o23x5095, o23x5124, o23x5103, o23x5096, o23x3565,
   o23x5131, o23x5132, o23x5144, o23x3930, o23x3543, o23x3627, o23x5145, o23x5099, o23x5100]
    q23x5f1_part_0046 q23x5f1_part_0051 q23x5f1_part_0056 q23x5f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0064 : Tree := (.leaf [o23x3335])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0066 : Tree := (.leaf [o23x3335,o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0067 : Tree := (.split [o23x5106, o23x5090, o23x5093,
    o23x5150, o23x5151, o23x5097, o23x3807, o23x3699] q23x5f1_part_0063 q23x5f1_part_0064
    q23x5f1_part_0065 q23x5f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0068 : Tree := (.leaf [o23x3426,o23x5152])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0069 : Tree := (.leaf [o23x3426])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0070 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0071 : Tree := (.leaf [o23x3426,o23x5152])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0072 : Tree := (.split
    [o23x3333,o23x3335,o23x5150,o23x5110,o23x3807,o23x3474] q23x5f1_part_0068 q23x5f1_part_0069
    q23x5f1_part_0070 q23x5f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0074 : Tree := (.leaf [o23x3335])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0075 : Tree := (.leaf [o23x5103])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0076 : Tree := (.leaf [o23x3335])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0077 : Tree := (.split [o23x5101,o23x3333,o23x5090]
    q23x5f1_part_0073 q23x5f1_part_0074 q23x5f1_part_0075 q23x5f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0078 : Tree := (.leaf [o23x5106,
   o23x3699])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0079 : Tree := (.leaf [o23x5115])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0080 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0081 : Tree := (.leaf [o23x5106,o23x3699])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0082 : Tree := (.split [o23x3335, o23x3426, o23x5093,
    o23x5153, o23x5152, o23x5150, o23x5110] q23x5f1_part_0078 q23x5f1_part_0079 q23x5f1_part_0080
    q23x5f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0083 : Tree := (.split [o23x5088, o23x3386, o23x3459,
    o23x5089, o23x5147, o23x3578, o23x5091, o23x3433,
   o23x3389, o23x3494, o23x3392, o23x3794, o23x5095, o23x3492, o23x5104, o23x3496, o23x3344,
   o23x3568, o23x5112, o23x3761, o23x5148, o23x5149, o23x3594, o23x3544, o23x5107, o23x3651]
    q23x5f1_part_0067 q23x5f1_part_0072 q23x5f1_part_0077 q23x5f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0084 : Tree := (.split [o23x5051, o23x3522, o23x5052,
    o23x3295, o23x5053, o23x3581, o23x5054,
    o23x3388, o23x5055, o23x5056, o23x3296, o23x3297, o23x5057, o23x3298, o23x5058, o23x3299,
    o23x3301, o23x5059, o23x5060, o23x5061, o23x3306, o23x3308, o23x3309, o23x5062, o23x5063,
    o23x3353, o23x3843, o23x5064, o23x5065, o23x3612, o23x3634, o23x5066, o23x3356, o23x5067,
    o23x3484, o23x5068, o23x3660, o23x5069, o23x3313, o23x5070, o23x5071, o23x3314, o23x5072,
    o23x5073, o23x3464, o23x3419, o23x3316, o23x5074, o23x3317, o23x5075, o23x5076, o23x3321,
    o23x3322, o23x5077, o23x5078, o23x5079, o23x5080, o23x5081, o23x5082, o23x5083, o23x3325,
    o23x3326, o23x5084, o23x5085, o23x5086, o23x5087] q23x5f1_part_0020 q23x5f1_part_0041
    q23x5f1_part_0062 q23x5f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0085 : Tree := (.leaf [o23x5180,
   o23x5181])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0086 : Tree := (.leaf [o23x3155,o23x5182])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0087 : Tree := (.leaf [o23x3155,o23x5181])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0088 : Tree := (.leaf [o23x5182,o23x5180])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0089 : Tree := (.split [o23x5137, o23x5178, o23x3581,
    o23x5054,
   o23x3477, o23x3925, o23x5179, o23x3618, o23x5064, o23x3634, o23x3314] q23x5f1_part_0085
    q23x5f1_part_0086 q23x5f1_part_0087 q23x5f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0090 : Tree := (.leaf [o23x5184])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0091 : Tree := (.leaf [o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0092 : Tree := (.leaf [o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0093 : Tree := (.leaf [o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0094 : Tree := (.split [o23x5183] q23x5f1_part_0090
    q23x5f1_part_0091 q23x5f1_part_0092 q23x5f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0095 : Tree := (.leaf [o23x5181, o23x3634])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0096 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0097 : Tree := (.leaf [o23x3412])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0099 : Tree := (.split [o23x3155, o23x5178, o23x3925,
    o23x3819, o23x3909, o23x3618, o23x5185, o23x3314,
   o23x5077] q23x5f1_part_0095 q23x5f1_part_0096 q23x5f1_part_0097 q23x5f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0100 : Tree := (.leaf [o23x5180, o23x5064])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0101 : Tree := (.leaf [o23x5183])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0103 : Tree := (.leaf [o23x5183])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0104 : Tree := (.split [o23x5182, o23x5137, o23x3477,
    o23x5111, o23x5179, o23x5186, o23x3462, o23x3313,
   o23x5184] q23x5f1_part_0100 q23x5f1_part_0101 q23x5f1_part_0102 q23x5f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0105 : Tree := (.split [o23x5088, o23x3386, o23x5101,
    o23x3459,
   o23x5053, o23x3388, o23x5055, o23x3389, o23x3390, o23x5174, o23x5126, o23x3297, o23x3392,
   o23x5095, o23x3301, o23x5175, o23x3478, o23x5059, o23x3741, o23x5176, o23x3402, o23x5115,
   o23x5071, o23x3322, o23x3474, o23x5177] q23x5f1_part_0089 q23x5f1_part_0094 q23x5f1_part_0099
    q23x5f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0106 : Tree := (.leaf [o23x5101, o23x3459, o23x5115])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0107 : Tree := (.leaf [o23x3159,o23x5101,o23x5197])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0108 : Tree := (.leaf [o23x3159,o23x5101,o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0109 : Tree := (.leaf [o23x5101,o23x5197,o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0110 : Tree := (.split [o23x5088, o23x3386, o23x3389,
    o23x5126, o23x5071, o23x3322] q23x5f1_part_0106 q23x5f1_part_0107 q23x5f1_part_0108
    q23x5f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0112 : Tree := (.leaf [o23x3104,o23x5010])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0113 : Tree := (.leaf [o23x5000,o23x5010,o23x5199,o23x5083])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0114 : Tree := (.leaf [o23x3051,o23x3104,o23x3424,o23x3464])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0115 : Tree := (.split
    [o23x3159,o23x5197,o23x3069,o23x5002,o23x3071,o23x5003,o23x2977,o23x5198] q23x5f1_part_0111
    q23x5f1_part_0112 q23x5f1_part_0113 q23x5f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0116 : Tree := (.leaf [o23x5088,
   o23x3389, o23x3474, o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0117 : Tree := (.leaf
    [o23x5000,o23x5010,o23x5201,o23x5003,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0118 : Tree := (.leaf [o23x5088,o23x3389,o23x3474,o23x5198])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0119 : Tree := (.leaf [o23x5088,o23x3389,o23x5201,o23x5003])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0120 : Tree := (.split [o23x3159, o23x5101, o23x5199,
    o23x5111, o23x3069, o23x5083, o23x5200] q23x5f1_part_0116 q23x5f1_part_0117 q23x5f1_part_0118
    q23x5f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0121 : Tree := (.leaf [o23x3386,
   o23x5126, o23x5115, o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0122 : Tree := (.leaf
    [o23x3051,o23x3104,o23x3709,o23x3069,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0123 : Tree := (.leaf [o23x3386,o23x5126,o23x3709,o23x3069])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0124 : Tree := (.leaf [o23x3386,o23x5126,o23x5115,o23x2977])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0125 : Tree := (.split [o23x5197, o23x3459, o23x3819,
    o23x3424, o23x5003, o23x3464, o23x3455] q23x5f1_part_0121 q23x5f1_part_0122 q23x5f1_part_0123
    q23x5f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0126 : Tree := (.split [o23x5183, o23x5187, o23x3237,
    o23x4999, o23x3064, o23x3390, o23x5056, o23x5174,
   o23x5188, o23x5057, o23x3299, o23x3417, o23x5189, o23x3398, o23x5190, o23x3402, o23x5191,
   o23x5192, o23x3939, o23x3430, o23x3442, o23x3519, o23x5193, o23x5194, o23x5195, o23x5196,
   o23x3695] q23x5f1_part_0110 q23x5f1_part_0115 q23x5f1_part_0120 q23x5f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0127 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0128 : Tree := (.leaf [o23x3159])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0129 : Tree := (.leaf [o23x3159])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0130 : Tree := (.leaf [o23x3159])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0131 : Tree := (.split [o23x5055, o23x5094, o23x5115,
    o23x5071, o23x3453, o23x5077,
   o23x3730, o23x5206, o23x3672] q23x5f1_part_0127 q23x5f1_part_0128 q23x5f1_part_0129
    q23x5f1_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0132 : Tree := (.leaf [o23x3386])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0133 : Tree := (.leaf [o23x3730])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0134 : Tree := (.leaf [o23x3091])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0136 : Tree := (.split
    [o23x3159,o23x5187,o23x4999,o23x3064,o23x3442] q23x5f1_part_0132 q23x5f1_part_0133
    q23x5f1_part_0134 q23x5f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0137 : Tree := (.leaf [o23x3512,o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0138 : Tree := (.leaf [o23x3442])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0139 : Tree := (.leaf [o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0140 : Tree := (.leaf [o23x3442])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0141 : Tree := (.split
    [o23x3159,o23x4999,o23x5000,o23x5094,o23x5011,o23x3730] q23x5f1_part_0137 q23x5f1_part_0138
    q23x5f1_part_0139 q23x5f1_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0142 : Tree := (.leaf
    [o23x3386,o23x4999,o23x3064,o23x5115,o23x5071])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0143 : Tree := (.split [o23x3412, o23x5088, o23x5101,
    o23x3237, o23x3389, o23x3390, o23x5056, o23x5188,
   o23x5202, o23x3417, o23x5199, o23x5111, o23x5189, o23x3647, o23x5190, o23x3402, o23x3939,
   o23x5203, o23x3322, o23x3474, o23x3519, o23x5204, o23x5194, o23x5083, o23x5200, o23x5195,
   o23x3695, o23x5205] q23x5f1_part_0131 q23x5f1_part_0136 q23x5f1_part_0141 q23x5f1_part_0142)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0144 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0145 : Tree := (.leaf [o23x5197])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0146 : Tree := (.leaf [o23x5101])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0147 : Tree := (.leaf [o23x5197])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0148 : Tree := (.split [o23x3433, o23x3297, o23x3313,
    o23x5184, o23x5209, o23x3322,
   o23x5210, o23x5211] q23x5f1_part_0144 q23x5f1_part_0145 q23x5f1_part_0146 q23x5f1_part_0147)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0149 : Tree := (.leaf [o23x5088])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0150 : Tree := (.leaf [o23x5209])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0152 : Tree := (.leaf [o23x5016])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0153 : Tree := (.split
    [o23x5197,o23x3237,o23x4999,o23x3064,o23x5191] q23x5f1_part_0149 q23x5f1_part_0150
    q23x5f1_part_0151 q23x5f1_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0154 : Tree := (.leaf
    [o23x5088,o23x4999,o23x3064,o23x5191,o23x3322])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0155 : Tree := (.leaf [o23x3297,o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0156 : Tree := (.leaf [o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0157 : Tree := (.leaf [o23x5191])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0158 : Tree := (.leaf [o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0159 : Tree := (.split
    [o23x5197,o23x3051,o23x3064,o23x3433,o23x3067,o23x5209] q23x5f1_part_0155 q23x5f1_part_0156
    q23x5f1_part_0157 q23x5f1_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0160 : Tree := (.split [o23x5183, o23x3386, o23x3459,
    o23x5187, o23x5056, o23x5174, o23x3296, o23x5126,
   o23x3416, o23x3417, o23x3819, o23x3424, o23x5189, o23x3398, o23x5207, o23x3402, o23x5115,
   o23x5071, o23x3931, o23x3464, o23x5192, o23x3465, o23x3430, o23x3455, o23x3519, o23x5193,
   o23x5208, o23x5196] q23x5f1_part_0148 q23x5f1_part_0153 q23x5f1_part_0154 q23x5f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0161 : Tree := (.split [o23x3333, o23x5089, o23x3334,
    o23x5129, o23x3335, o23x5128, o23x5154, o23x3338,
   o23x5155, o23x3339, o23x3340, o23x3341, o23x5156, o23x5157, o23x3344, o23x3345, o23x3346,
   o23x5158, o23x5144, o23x5159, o23x3348, o23x5160, o23x3350, o23x5161, o23x5063, o23x3352,
   o23x3353, o23x3354, o23x3355, o23x5162, o23x5163, o23x5164, o23x3356, o23x5067, o23x3360,
   o23x5165, o23x5166, o23x5167, o23x3365, o23x5168, o23x5169, o23x5170, o23x3374, o23x3375,
   o23x5171, o23x3379, o23x5172, o23x5173] q23x5f1_part_0105 q23x5f1_part_0126 q23x5f1_part_0143
    q23x5f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0162 : Tree := (.leaf [o23x3386, o23x3224, o23x5146])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0163 : Tree := (.leaf [o23x3743,o23x3349])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0164 : Tree := (.leaf [o23x5061])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0165 : Tree := (.leaf [o23x3386,o23x3743])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0166 : Tree := (.split [o23x3522, o23x5090, o23x3578,
    o23x5091, o23x5054, o23x5093, o23x3211, o23x5234,
   o23x3308, o23x3599, o23x5235, o23x5063, o23x3353, o23x3843, o23x5075, o23x3321, o23x5082,
   o23x3666, o23x5236] q23x5f1_part_0162 q23x5f1_part_0163 q23x5f1_part_0164 q23x5f1_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0167 : Tree := (.leaf [o23x3522, o23x3578, o23x5054,
    o23x5241, o23x3308, o23x3599])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0168 : Tree := (.leaf
    [o23x5005,o23x5242,o23x3932,o23x5204,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0169 : Tree := (.leaf
    [o23x3163,o23x5005,o23x5241,o23x5019,o23x5024])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0170 : Tree := (.leaf
    [o23x3522,o23x3578,o23x5054,o23x3308,o23x3599,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0171 : Tree := (.split [o23x5237, o23x3339, o23x5238,
    o23x3741, o23x3743, o23x5190, o23x3349, o23x5063,
   o23x3353, o23x5167, o23x5239, o23x3453, o23x3322, o23x3940, o23x5240, o23x3233] q23x5f1_part_0167
    q23x5f1_part_0168 q23x5f1_part_0169 q23x5f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0172 : Tree := (.leaf [o23x5005, o23x5054, o23x5243])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0173 : Tree := (.leaf [o23x5005])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0174 : Tree := (.leaf [o23x3188,o23x5005])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0175 : Tree := (.leaf [o23x5005,o23x5054])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0176 : Tree := (.split [o23x3522, o23x3578, o23x5237,
    o23x3211, o23x5241, o23x5188, o23x3339, o23x5238,
   o23x3743, o23x3308, o23x5024, o23x5239, o23x3453, o23x5236, o23x5200, o23x3233] q23x5f1_part_0172
    q23x5f1_part_0173 q23x5f1_part_0174 q23x5f1_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0177 : Tree := (.leaf [o23x3295, o23x5091, o23x3211,
    o23x5243])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0178 : Tree := (.leaf [o23x5089,o23x5164,o23x3725])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0179 : Tree := (.leaf [o23x3211,o23x5241,o23x5239])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0180 : Tree := (.leaf
    [o23x5089,o23x3295,o23x5091,o23x5114,o23x3725])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0181 : Tree := (.split [o23x3522, o23x3578, o23x5054,
    o23x3339, o23x3741, o23x3743, o23x3308, o23x3599,
   o23x5190, o23x5235, o23x5063, o23x3353, o23x3843, o23x5075, o23x3321, o23x5236, o23x5134]
    q23x5f1_part_0177 q23x5f1_part_0178 q23x5f1_part_0179 q23x5f1_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0182 : Tree := (.split [o23x5051, o23x3333, o23x3210,
    o23x3655,
   o23x3388, o23x3512, o23x3525, o23x3656, o23x5226, o23x3494, o23x3639, o23x3340, o23x5143,
   o23x5095, o23x3688, o23x3301, o23x3528, o23x5096, o23x5227, o23x3556, o23x5060, o23x3565,
   o23x3246, o23x5199, o23x5132, o23x3306, o23x5228, o23x3534, o23x5229, o23x3673, o23x5181,
   o23x3611, o23x3612, o23x3613, o23x5230, o23x5231, o23x3311, o23x5232, o23x3314, o23x5105,
   o23x3316, o23x3543, o23x5118, o23x5119, o23x3586, o23x3474, o23x5233, o23x5122, o23x3592]
    q23x5f1_part_0166 q23x5f1_part_0171 q23x5f1_part_0176 q23x5f1_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0183 : Tree := (.leaf [o23x5051, o23x5009, o23x5005,
    o23x5095,
   o23x5232, o23x5099])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0184 : Tree := (.leaf [o23x3412,o23x5005,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0185 : Tree := (.leaf [o23x3412,o23x5005,o23x3338,o23x5254])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0186 : Tree := (.leaf
    [o23x5009,o23x3237,o23x5005,o23x3338,o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0187 : Tree := (.split [o23x3512,
   o23x3656, o23x3494, o23x5251, o23x5143, o23x5252, o23x3528, o23x5227, o23x3556, o23x3055,
   o23x3091, o23x5230, o23x5071, o23x5253] q23x5f1_part_0183 q23x5f1_part_0184 q23x5f1_part_0185
    q23x5f1_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0188 : Tree := (.leaf [o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0189 : Tree := (.leaf [o23x3159,o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0190 : Tree := (.leaf [o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0191 : Tree := (.leaf [o23x5089,o23x4999])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0192 : Tree := (.split [o23x3412, o23x3237, o23x5005,
    o23x5000, o23x3512, o23x3338, o23x5188, o23x3297,
   o23x5255, o23x3261] q23x5f1_part_0188 q23x5f1_part_0189 q23x5f1_part_0190 q23x5f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0193 : Tree := (.leaf [o23x3656, o23x5071])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0194 : Tree := (.leaf [o23x3261])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0195 : Tree := (.leaf [o23x3656,o23x3261])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0196 : Tree := (.leaf [o23x3656,o23x5071])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0197 : Tree := (.split [o23x3412, o23x3237, o23x5005,
    o23x5000, o23x3512, o23x3338, o23x3494, o23x5252,
   o23x5227, o23x5255] q23x5f1_part_0193 q23x5f1_part_0194 q23x5f1_part_0195 q23x5f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0198 : Tree := (.leaf [o23x5000, o23x3313])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0199 : Tree := (.leaf [o23x5000])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0200 : Tree := (.leaf [o23x5005])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0201 : Tree := (.leaf [o23x3459,o23x3417])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0202 : Tree := (.split [o23x3412, o23x5089, o23x3237,
    o23x3512, o23x3338, o23x3297, o23x5156, o23x5143,
   o23x3478, o23x5071] q23x5f1_part_0198 q23x5f1_part_0199 q23x5f1_part_0200 q23x5f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0203 : Tree := (.split [o23x3333, o23x3334, o23x5128,
    o23x3814, o23x3655, o23x5237, o23x5154, o23x3390,
   o23x3339, o23x3340, o23x3341, o23x5157, o23x5244, o23x5096, o23x5238, o23x3344, o23x3565,
   o23x3741, o23x5199, o23x3743, o23x5189, o23x5190, o23x5245, o23x5246, o23x5063, o23x3353,
   o23x5185, o23x5163, o23x3402, o23x5167, o23x3919, o23x3932, o23x3727, o23x5203, o23x5170,
   o23x3453, o23x3375, o23x3474, o23x3940, o23x3519, o23x5247, o23x5204, o23x5248, o23x5249,
   o23x5200, o23x3730, o23x5195, o23x3382, o23x5250, o23x3233, o23x3695] q23x5f1_part_0187
    q23x5f1_part_0192 q23x5f1_part_0197 q23x5f1_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0208 : Tree := (.split [o23x3188, o23x5051, o23x3333,
   o23x3163, o23x3525, o23x5251, o23x3227] q23x5f1_part_0204 q23x5f1_part_0205 q23x5f1_part_0206
    q23x5f1_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0209 : Tree := (.leaf [o23x3188, o23x3333, o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0210 : Tree := (.leaf [o23x3412,o23x3188,o23x3237])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0211 : Tree := (.leaf [o23x3412,o23x3188])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0212 : Tree := (.leaf [o23x3412,o23x3188,o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0213 : Tree := (.split [o23x5000, o23x5128, o23x3814,
    o23x3525, o23x3340, o23x3341, o23x5244, o23x5019,
   o23x5189, o23x5245, o23x3353, o23x3245, o23x5163, o23x5260, o23x3204, o23x3221, o23x5203,
   o23x5204] q23x5f1_part_0209 q23x5f1_part_0210 q23x5f1_part_0211 q23x5f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0218 : Tree := (.split
    [o23x3188,o23x5051,o23x3333,o23x3163,o23x3814,o23x3525,o23x3227] q23x5f1_part_0214
    q23x5f1_part_0215 q23x5f1_part_0216 q23x5f1_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0219 : Tree := (.leaf [o23x3163,
   o23x3210, o23x5019, o23x5024])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0220 : Tree := (.leaf [o23x5128,o23x3390,o23x5019,o23x5063])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0221 : Tree := (.leaf [o23x3188,o23x3163])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0222 : Tree := (.leaf [o23x3210,o23x3388,o23x5063,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0223 : Tree := (.split [o23x5051, o23x3333, o23x3814,
    o23x3525, o23x3340, o23x5251, o23x3131, o23x3227,
   o23x3353, o23x5163, o23x5232, o23x3204, o23x5118, o23x5203, o23x5204] q23x5f1_part_0219
    q23x5f1_part_0220 q23x5f1_part_0221 q23x5f1_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0224 : Tree := (.split [o23x5005, o23x3655, o23x5237,
    o23x3512, o23x5188, o23x3339, o23x3656, o23x3494,
   o23x5143, o23x5157, o23x5252, o23x5124, o23x3688, o23x5202, o23x3528, o23x5096, o23x5227,
   o23x3556, o23x5238, o23x3741, o23x5199, o23x5132, o23x3743, o23x5228, o23x3055, o23x3091,
   o23x3349, o23x3534, o23x5256, o23x5229, o23x5246, o23x5230, o23x5257, o23x5167, o23x5239,
   o23x5105, o23x3543, o23x5242, o23x3932, o23x5255, o23x5253, o23x3453, o23x3940, o23x5240,
   o23x5258, o23x5099, o23x5200, o23x5259, o23x3233] q23x5f1_part_0208 q23x5f1_part_0213
    q23x5f1_part_0218 q23x5f1_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0225 : Tree := (.leaf [o23x3522, o23x3295, o23x3210,
    o23x3534,
   o23x5114, o23x5117])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0226 : Tree := (.leaf
    [o23x3295,o23x3334,o23x3335,o23x5154,o23x3534,o23x5117])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0227 : Tree := (.leaf
    [o23x3522,o23x3334,o23x3210,o23x3599,o23x3534])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0228 : Tree := (.leaf
    [o23x3522,o23x3295,o23x3210,o23x5154,o23x5117])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0229 : Tree := (.split [o23x5051, o23x3459, o23x3581,
    o23x5054, o23x3639, o23x5263,
   o23x3393, o23x3556, o23x5132, o23x3743, o23x3673, o23x3843, o23x5064, o23x5230, o23x3844,
   o23x3725, o23x3543, o23x5075, o23x5118] q23x5f1_part_0225 q23x5f1_part_0226 q23x5f1_part_0227
    q23x5f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0230 : Tree := (.leaf [o23x5054, o23x3246, o23x5166])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0231 : Tree := (.leaf [o23x3237,o23x3354,o23x5166])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0232 : Tree := (.leaf [o23x3556])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0233 : Tree := (.leaf [o23x5064,o23x3354,o23x5166])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0234 : Tree := (.split [o23x5009, o23x3459, o23x3334,
    o23x5154, o23x3390, o23x3338, o23x5156, o23x3393,
   o23x3743, o23x5160, o23x5246, o23x5185, o23x5163, o23x5264, o23x3543, o23x5203, o23x3519,
   o23x5200] q23x5f1_part_0230 q23x5f1_part_0231 q23x5f1_part_0232 q23x5f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0235 : Tree := (.leaf [o23x5051, o23x3210, o23x5054,
    o23x5263, o23x3393])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0236 : Tree := (.leaf
    [o23x5009,o23x3390,o23x5156,o23x5189,o23x5255])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0237 : Tree := (.leaf [o23x5051,o23x3390,o23x5255,o23x3592])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0238 : Tree := (.leaf
    [o23x5051,o23x3459,o23x3335,o23x5054,o23x3390,o23x5156,o23x3393,o23x3592])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0239 : Tree := (.split [o23x3334, o23x3814, o23x5154,
    o23x3656, o23x5202, o23x3556, o23x3246, o23x5158,
   o23x3306, o23x3743, o23x3534, o23x5264, o23x5230, o23x5231, o23x3725, o23x3543, o23x5118,
   o23x5204, o23x5200, o23x3233] q23x5f1_part_0235 q23x5f1_part_0236 q23x5f1_part_0237
    q23x5f1_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0240 : Tree := (.leaf [o23x5051, o23x3522, o23x3843,
    o23x3844])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0241 : Tree := (.leaf [o23x3386,o23x3338])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0242 : Tree := (.leaf [o23x5051,o23x3673,o23x3844,o23x3727])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0243 : Tree := (.leaf [o23x3386,o23x3338,o23x3843])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0244 : Tree := (.split [o23x3459, o23x3295, o23x3334,
    o23x3335, o23x5128, o23x3581, o23x5054, o23x5154,
   o23x3390, o23x3393, o23x5109, o23x5179, o23x5064, o23x5166, o23x3543, o23x5117, o23x5118]
    q23x5f1_part_0240 q23x5f1_part_0241 q23x5f1_part_0242 q23x5f1_part_0243)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0245 : Tree := (.split [o23x3333, o23x5089, o23x5130,
    o23x3512, o23x3339, o23x3297, o23x3494, o23x3340,
   o23x3341, o23x5143, o23x5095, o23x3688, o23x3301, o23x5244, o23x3478, o23x3528, o23x3344,
   o23x5060, o23x3565, o23x3741, o23x5199, o23x5190, o23x3349, o23x5245, o23x5181, o23x5063,
   o23x3353, o23x3634, o23x5164, o23x3311, o23x3313, o23x5071, o23x3314, o23x5167, o23x3365,
   o23x3316, o23x5261, o23x5170, o23x3322, o23x3474, o23x3940, o23x5262, o23x5248, o23x3326,
   o23x5249, o23x5122] q23x5f1_part_0229 q23x5f1_part_0234 q23x5f1_part_0239 q23x5f1_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0246 : Tree := (.split [o23x5088, o23x5101, o23x5135,
    o23x5129, o23x5053, o23x5178, o23x3925, o23x3389,
   o23x5056, o23x3257, o23x5126, o23x5094, o23x5058, o23x3299, o23x5103, o23x5175, o23x5059,
   o23x5212, o23x3819, o23x3346, o23x5111, o23x3742, o23x5144, o23x5213, o23x3618, o23x5161,
   o23x3930, o23x5069, o23x5214, o23x5115, o23x5070, o23x5215, o23x5077, o23x5216, o23x3325,
   o23x5136, o23x5217, o23x5218, o23x5219, o23x5220, o23x5221, o23x5222, o23x5210, o23x5223,
   o23x3672, o23x5205, o23x5224, o23x5225] q23x5f1_part_0182 q23x5f1_part_0203 q23x5f1_part_0224
    q23x5f1_part_0245)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0247 : Tree := (.leaf [o23x5088, o23x5106, o23x3699])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0248 : Tree := (.leaf [o23x5280,o23x5281])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0249 : Tree := (.leaf [o23x5088,o23x5280])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0250 : Tree := (.leaf [o23x3306])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0251 : Tree := (.split [o23x5051, o23x3578, o23x3590,
    o23x5091, o23x3581, o23x5152, o23x3686, o23x5060,
   o23x3573, o23x3652, o23x5138, o23x5066, o23x3356, o23x5067, o23x5070, o23x5279, o23x3419,
   o23x3547, o23x5078] q23x5f1_part_0247 q23x5f1_part_0248 q23x5f1_part_0249 q23x5f1_part_0250)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0252 : Tree := (.leaf [o23x5051, o23x5091, o23x3581,
    o23x3520, o23x5060, o23x5138])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0253 : Tree := (.leaf
    [o23x3049,o23x3465,o23x3789,o23x3866,o23x5285])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0254 : Tree := (.leaf
    [o23x5051,o23x5091,o23x3581,o23x5060,o23x5138,o23x5285])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0255 : Tree := (.leaf
    [o23x5034,o23x3049,o23x3520,o23x3277,o23x3081])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0256 : Tree := (.split [o23x3814, o23x5154, o23x3475,
    o23x5280, o23x5176, o23x5281, o23x3398, o23x3356,
   o23x5067, o23x5282, o23x5184, o23x5071, o23x5283, o23x3788, o23x3374, o23x5284] q23x5f1_part_0252
    q23x5f1_part_0253 q23x5f1_part_0254 q23x5f1_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0257 : Tree := (.leaf [o23x5052, o23x3578, o23x3524,
    o23x5152])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0258 : Tree := (.leaf [o23x3333,o23x3352,o23x5142])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0259 : Tree := (.leaf
    [o23x3333,o23x5052,o23x3578,o23x3681,o23x5142])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0260 : Tree := (.leaf [o23x5152,o23x3520,o23x3788])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0261 : Tree := (.split [o23x5051, o23x5091, o23x3581,
    o23x5154, o23x5060, o23x5280, o23x5176, o23x3652,
   o23x3398, o23x5138, o23x5066, o23x3356, o23x5067, o23x5070, o23x5140, o23x3547, o23x5078]
    q23x5f1_part_0257 q23x5f1_part_0258 q23x5f1_part_0259 q23x5f1_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0262 : Tree := (.leaf [o23x3049, o23x3581, o23x3524])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0263 : Tree := (.leaf [o23x3049])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0264 : Tree := (.leaf [o23x3049,o23x3581])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0265 : Tree := (.leaf [o23x5286,o23x3049])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0266 : Tree := (.split [o23x5051, o23x5091, o23x3814,
    o23x5154, o23x3438, o23x5152, o23x3520, o23x3475,
   o23x5060, o23x5280, o23x3081, o23x5184, o23x3547, o23x3455, o23x3788, o23x5284] q23x5f1_part_0262
    q23x5f1_part_0263 q23x5f1_part_0264 q23x5f1_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0267 : Tree := (.split [o23x3522, o23x5089, o23x5147,
    o23x5053,
   o23x5270, o23x3512, o23x5153, o23x3297, o23x5150, o23x3494, o23x3392, o23x5143, o23x5157,
   o23x3299, o23x3495, o23x5271, o23x3492, o23x5108, o23x5059, o23x5109, o23x3781, o23x5061,
   o23x3568, o23x3424, o23x5272, o23x5112, o23x3308, o23x5141, o23x5180, o23x5273, o23x3509,
   o23x3783, o23x5274, o23x5065, o23x5275, o23x5276, o23x5115, o23x3594, o23x3405, o23x3807,
   o23x5076, o23x5077, o23x5262, o23x5107, o23x5081, o23x5277, o23x5120, o23x5121, o23x5278]
    q23x5f1_part_0251 q23x5f1_part_0256 q23x5f1_part_0261 q23x5f1_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0268 : Tree := (.leaf [o23x3522, o23x3103, o23x3049,
    o23x3392, o23x5295,
   o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0269 : Tree := (.leaf [o23x5183,o23x3049,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0270 : Tree := (.leaf
    [o23x3103,o23x5187,o23x3049,o23x5155,o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0271 : Tree := (.leaf [o23x5183,o23x3049,o23x5155,o23x3837])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0272 : Tree := (.split [o23x5153,
   o23x3297, o23x3494, o23x3734, o23x3495, o23x5271, o23x5108, o23x3497, o23x5016, o23x5294,
   o23x3783, o23x3498, o23x3322] q23x5f1_part_0268 q23x5f1_part_0269 q23x5f1_part_0270
    q23x5f1_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0273 : Tree := (.leaf [o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0274 : Tree := (.leaf [o23x5197,o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0275 : Tree := (.leaf [o23x3333,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0276 : Tree := (.leaf [o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0277 : Tree := (.split [o23x5183, o23x5187, o23x3049,
    o23x3051, o23x5055, o23x3438, o23x5155, o23x5226,
   o23x5296] q23x5f1_part_0273 q23x5f1_part_0274 q23x5f1_part_0275 q23x5f1_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0278 : Tree := (.leaf [o23x3051, o23x5077])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0279 : Tree := (.leaf [o23x3051])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0280 : Tree := (.leaf [o23x5101,o23x5189])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0281 : Tree := (.leaf [o23x3049])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0282 : Tree := (.split [o23x5183, o23x3333, o23x5187,
    o23x5055, o23x5155, o23x3297, o23x3494, o23x3341,
   o23x5175, o23x5071, o23x3322] q23x5f1_part_0278 q23x5f1_part_0279 q23x5f1_part_0280
    q23x5f1_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0283 : Tree := (.leaf [o23x5153, o23x3322])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0284 : Tree := (.leaf [o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0285 : Tree := (.leaf [o23x5153,o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0286 : Tree := (.leaf [o23x5153,o23x5296])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0287 : Tree := (.split [o23x5183, o23x5187, o23x3049,
    o23x3051, o23x5155, o23x5226, o23x5143, o23x3495,
   o23x3497, o23x3866] q23x5f1_part_0283 q23x5f1_part_0284 q23x5f1_part_0285 q23x5f1_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0288 : Tree := (.split [o23x5089, o23x3334, o23x5128,
    o23x3814, o23x5270, o23x5237, o23x5154, o23x5174,
   o23x3339, o23x3340, o23x5156, o23x5157, o23x3475, o23x3492, o23x3393, o23x3417, o23x5280,
   o23x3424, o23x3743, o23x5112, o23x5144, o23x3398, o23x5273, o23x5287, o23x3354, o23x3462,
   o23x3356, o23x5067, o23x5288, o23x5282, o23x5115, o23x5166, o23x5184, o23x3365, o23x3931,
   o23x3465, o23x5289, o23x3738, o23x3430, o23x5209, o23x3455, o23x5290, o23x3374, o23x3519,
   o23x5291, o23x5292, o23x5293, o23x5285, o23x5284, o23x3812, o23x5196] q23x5f1_part_0272
    q23x5f1_part_0277 q23x5f1_part_0282 q23x5f1_part_0287)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0289 : Tree := (.leaf [o23x5051, o23x5052, o23x5147,
    o23x5141,
   o23x3681, o23x3547])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0290 : Tree := (.leaf
    [o23x5052,o23x5129,o23x5128,o23x3339,o23x5141,o23x3434])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0291 : Tree := (.leaf
    [o23x5051,o23x5052,o23x5147,o23x3339,o23x3434])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0292 : Tree := (.leaf
    [o23x5051,o23x5147,o23x5128,o23x5141,o23x5138])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0293 : Tree := (.split [o23x3522, o23x5101, o23x3581,
    o23x5054, o23x3508, o23x3299,
   o23x5271, o23x5244, o23x5280, o23x3568, o23x5273, o23x3783, o23x3634, o23x5066, o23x5139,
   o23x5142, o23x5078, o23x5107, o23x5120] q23x5f1_part_0289 q23x5f1_part_0290 q23x5f1_part_0291
    q23x5f1_part_0292)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0294 : Tree := (.leaf [o23x3581, o23x5272, o23x3375])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0295 : Tree := (.leaf [o23x5187,o23x5163,o23x3375])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0296 : Tree := (.leaf [o23x5163,o23x3634,o23x3375])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0297 : Tree := (.leaf [o23x5271])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0298 : Tree := (.split [o23x3103, o23x5101, o23x5128,
    o23x5174, o23x5155, o23x3339, o23x3341, o23x5244,
   o23x5280, o23x3348, o23x5273, o23x5297, o23x3462, o23x5288, o23x3931, o23x3455, o23x5107]
    q23x5f1_part_0294 q23x5f1_part_0295 q23x5f1_part_0296 q23x5f1_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0299 : Tree := (.leaf [o23x5051, o23x3522, o23x5066,
    o23x5139])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0300 : Tree := (.leaf [o23x5088,o23x5155])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0301 : Tree := (.leaf [o23x5088,o23x5155,o23x5066])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0302 : Tree := (.leaf [o23x3522,o23x5273,o23x5139,o23x5292])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0303 : Tree := (.split [o23x5101, o23x5052, o23x3334,
    o23x5129, o23x5128, o23x3581, o23x5054, o23x5174,
   o23x3339, o23x3688, o23x5244, o23x3618, o23x3634, o23x3375, o23x5107, o23x5120, o23x3434]
    q23x5f1_part_0299 q23x5f1_part_0300 q23x5f1_part_0301 q23x5f1_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0304 : Tree := (.leaf [o23x3522, o23x5147, o23x3581,
    o23x3508, o23x5244])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0305 : Tree := (.leaf
    [o23x3103,o23x5174,o23x3341,o23x3417,o23x3866])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0306 : Tree := (.leaf
    [o23x3522,o23x5101,o23x5129,o23x3581,o23x5174,o23x3341,o23x5244,o23x5278])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0307 : Tree := (.leaf [o23x3522,o23x5174,o23x3866,o23x5278])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0308 : Tree := (.split [o23x5128, o23x5237, o23x5153,
    o23x3339, o23x5271, o23x3416, o23x5280, o23x5061,
   o23x3346, o23x5272, o23x5141, o23x3783, o23x5297, o23x5276, o23x3465, o23x3455, o23x5142,
   o23x5107, o23x5120, o23x5284] q23x5f1_part_0304 q23x5f1_part_0305 q23x5f1_part_0306
    q23x5f1_part_0307)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0309 : Tree := (.split [o23x3333, o23x5089, o23x3504,
    o23x5055, o23x5154, o23x3297, o23x3494, o23x3392,
   o23x5156, o23x5143, o23x5157, o23x5108, o23x5175, o23x3393, o23x5059, o23x5109, o23x3424,
   o23x5176, o23x5112, o23x5144, o23x3308, o23x5281, o23x3398, o23x5180, o23x5287, o23x3352,
   o23x5064, o23x3356, o23x5067, o23x3311, o23x5282, o23x5115, o23x5071, o23x3365, o23x5072,
   o23x5289, o23x3405, o23x5290, o23x5170, o23x3374, o23x5076, o23x3322, o23x5077, o23x5262,
   o23x5081, o23x3951] q23x5f1_part_0293 q23x5f1_part_0298 q23x5f1_part_0303 q23x5f1_part_0308)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0311 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0314 : Tree := (.split [o23x5286, o23x3522, o23x5034,
   o23x5089, o23x5150, o23x3734, o23x5300] q23x5f1_part_0310 q23x5f1_part_0311 q23x5f1_part_0312
    q23x5f1_part_0313)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0315 : Tree := (.leaf [o23x5286, o23x5034, o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0316 : Tree := (.leaf [o23x5183,o23x5286,o23x5187])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0317 : Tree := (.leaf [o23x5183,o23x5286,o23x5089])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0318 : Tree := (.leaf [o23x5183,o23x5286])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0319 : Tree := (.split [o23x3334, o23x3051, o23x5237,
    o23x5150, o23x5156, o23x5157, o23x3277, o23x3393,
   o23x3417, o23x5287, o23x3354, o23x5301, o23x5067, o23x3087, o23x5115, o23x3931, o23x3465,
   o23x5302] q23x5f1_part_0315 q23x5f1_part_0316 q23x5f1_part_0317 q23x5f1_part_0318)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0320 : Tree := (.leaf [o23x5034, o23x5147,
   o23x3277, o23x3081])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0321 : Tree := (.leaf [o23x3334,o23x5174,o23x3277,o23x3356])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0322 : Tree := (.leaf [o23x5147,o23x5053,o23x3356,o23x5285])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0323 : Tree := (.leaf [o23x5286,o23x5034])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0324 : Tree := (.split [o23x3522, o23x5089, o23x5237,
    o23x5150, o23x3734, o23x5157, o23x5303, o23x5300,
   o23x3354, o23x5067, o23x5115, o23x3931, o23x3465, o23x5077] q23x5f1_part_0320 q23x5f1_part_0321
    q23x5f1_part_0322 q23x5f1_part_0323)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0325 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0326 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0327 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0328 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0329 : Tree := (.split
    [o23x5286,o23x3522,o23x5034,o23x5089,o23x5237,o23x5150,o23x5300] q23x5f1_part_0325
    q23x5f1_part_0326 q23x5f1_part_0327 q23x5f1_part_0328)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0330 : Tree := (.split [o23x3049, o23x3814, o23x5270,
    o23x5153, o23x5154, o23x3438, o23x5226, o23x3494,
   o23x3340, o23x5143, o23x3495, o23x3475, o23x5271, o23x3492, o23x5108, o23x3416, o23x3496,
   o23x5109, o23x3497, o23x3781, o23x5280, o23x3568, o23x3424, o23x5176, o23x5281, o23x5141,
   o23x5016, o23x5294, o23x5273, o23x3509, o23x5298, o23x3783, o23x3879, o23x5282, o23x5184,
   o23x3498, o23x5295, o23x3516, o23x5283, o23x3455, o23x3807, o23x3788, o23x3374, o23x3789,
   o23x5107, o23x3866, o23x5293, o23x5284, o23x5299] q23x5f1_part_0314 q23x5f1_part_0319
    q23x5f1_part_0324 q23x5f1_part_0329)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0331 : Tree := (.split [o23x3386, o23x3459, o23x3335,
    o23x3426, o23x5137, o23x3477, o23x3388, o23x3433,
   o23x3389, o23x5127, o23x3296, o23x5126, o23x5057, o23x3298, o23x3301, o23x3478, o23x5104,
   o23x3344, o23x5110, o23x3819, o23x5158, o23x3479, o23x5111, o23x3350, o23x5179, o23x3400,
   o23x5148, o23x5265, o23x3484, o23x3313, o23x3315, o23x5073, o23x3744, o23x5266, o23x3370,
   o23x3321, o23x3474, o23x3487, o23x5267, o23x3488, o23x3489, o23x5268, o23x5206, o23x5269,
   o23x3329, o23x3473, o23x5208, o23x5211] q23x5f1_part_0267 q23x5f1_part_0288 q23x5f1_part_0309
    q23x5f1_part_0330)
/-- Generated certificate helper. -/
noncomputable def q23x5f1_part_0332 : Tree := (.split [] q23x5f1_part_0084 q23x5f1_part_0161
    q23x5f1_part_0246 q23x5f1_part_0331)

/-- Generated certificate tree. -/
noncomputable def q23x5f1 : Tree := q23x5f1_part_0332
theorem okq23x5f1 : (covered 23 dirs23 (2, 5, 5) (-1, 0, 0) (0, 1, 1) q23x5f1 |||
  (sunMask% [
      "10804z20/1z42/10000800004z222/2z129/308z29/42z226/5z31/4z295/8z85/2001z31/1001",
      "0008z121/1z20/cz11/2z150/88z55/4z196/1101z355/41z43/2z187/408z28/4z255/3200000",
      "00024008z32/2z79/2z11/6z16/1z50/430000004z81/4z103/40010448800000000204z10/100",
      "0001z77/40040001z55/200000000054z13/11020000008z14/4z22/10004z11/2080001014z39",
      "/2z28/2000010000001z21/4z108/100020006z19/42000010004z21/8z30/1000000218000029",
      "z50/2z26/8z15/1z26/80000000220000008z60/2z45/2z55/9z12/2z10/2008z15/4z38/22200",
      "0000000880000000002z150/201000808z15/10008z11/8000000006z43/1z237/1z127/c10000",
      "000010404z253/4440000088z70/c0000001004z43/8020004z135/4z99/144z35/440000008z9",
      "3/30000408z21/804z19/a000008z206/8z94/2z21/50000002z58/3z10/c0000000001z185/12",
      "z22/200000000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
