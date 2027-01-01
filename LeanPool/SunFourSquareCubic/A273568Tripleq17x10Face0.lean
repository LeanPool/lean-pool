/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x10f0` for the tripleq17x10face0 case. -/
noncomputable def q17x10f0Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0003 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0004 : Tree := (.split [o17x3154, o17x3602, o17x5677]
    q17x10f0Part0000 q17x10f0Part0001 q17x10f0Part0002 q17x10f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0006 : Tree := (.leaf [o17x3160])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0008 : Tree := (.leaf [o17x3195])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0009 : Tree := (.split [o17x5539,o17x5677]
    q17x10f0Part0005 q17x10f0Part0006 q17x10f0Part0007 q17x10f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0011 : Tree := (.leaf [o17x5677])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0012 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0013 : Tree := (.leaf [o17x5677])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0014 : Tree := (.split [o17x3602,o17x3140]
    q17x10f0Part0010 q17x10f0Part0011 q17x10f0Part0012 q17x10f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0015 : Tree := (.leaf [o17x3145,o17x3154,o17x5813])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0016 : Tree := (.split [o17x5531, o17x3103, o17x5641,
    o17x5634, o17x5533, o17x5534, o17x5555, o17x5535, o17x5553,
    o17x5537, o17x3115, o17x3679, o17x3118, o17x3616, o17x5548, o17x3591, o17x3771, o17x3592,
    o17x5622, o17x3124, o17x3170, o17x5638, o17x3199, o17x3344, o17x5944, o17x3132, o17x5908,
    o17x5838, o17x3136] q17x10f0Part0004 q17x10f0Part0009 q17x10f0Part0014 q17x10f0Part0015)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0017 : Tree := (.leaf [o17x3146])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0018 : Tree := (.leaf [o17x3146,o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0019 : Tree := (.leaf [o17x3146,o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0020 : Tree := (.leaf [o17x3286,o17x3115,o17x3124])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0021 : Tree := (.split [o17x5531, o17x5641, o17x3181,
    o17x5553,
   o17x3111, o17x5877, o17x3118, o17x5548, o17x5547, o17x3136] q17x10f0Part0017 q17x10f0Part0018
    q17x10f0Part0019 q17x10f0Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0022 : Tree := (.leaf [o17x5548, o17x5551])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0023 : Tree := (.leaf [o17x5694,o17x3242,o17x5563,o17x5654])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0024 : Tree := (.leaf
    [o17x3146,o17x3242,o17x5548,o17x5654,o17x3819])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0025 : Tree := (.leaf
    [o17x3195,o17x5694,o17x3242,o17x5563,o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0026 : Tree := (.split [o17x3186, o17x3181, o17x3111,
    o17x5545, o17x3198, o17x5653, o17x3245, o17x5564,
   o17x3148, o17x3196, o17x5547] q17x10f0Part0022 q17x10f0Part0023 q17x10f0Part0024
    q17x10f0Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0027 : Tree := (.leaf [o17x5531, o17x5553, o17x5877,
    o17x3118])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0028 : Tree := (.leaf [o17x3198,o17x5654,o17x3819,o17x5640])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0029 : Tree := (.leaf [o17x5531,o17x5640,o17x3197])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0030 : Tree := (.leaf [o17x5877,o17x5551,o17x5547])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0031 : Tree := (.split [o17x5634, o17x3146, o17x3186,
    o17x3181, o17x3111, o17x5548, o17x3245, o17x5564,
   o17x3148, o17x5632] q17x10f0Part0027 q17x10f0Part0028 q17x10f0Part0029 q17x10f0Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0032 : Tree := (.leaf [o17x3181, o17x5553, o17x3111,
    o17x3118, o17x5563, o17x5554, o17x3124])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0033 : Tree := (.leaf
    [o17x3202,o17x3181,o17x5694,o17x5563,o17x3148,o17x3124])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0034 : Tree := (.leaf
    [o17x3202,o17x3181,o17x3111,o17x5877,o17x3118,o17x5563,o17x3148,o17x5632])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0035 : Tree := (.leaf
    [o17x3202,o17x5565,o17x5694,o17x3118,o17x5554,o17x3124])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0036 : Tree := (.split [o17x3195, o17x3286, o17x3198,
    o17x5548, o17x5564, o17x3199, o17x5552, o17x5673,
   o17x5581] q17x10f0Part0032 q17x10f0Part0033 q17x10f0Part0034 q17x10f0Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0037 : Tree := (.split [o17x5539, o17x5540, o17x5541,
    o17x3154, o17x5532, o17x5534, o17x3156, o17x3158,
   o17x5542, o17x3313, o17x3160, o17x5587, o17x3346, o17x5622, o17x3161, o17x3302, o17x3172,
   o17x5697, o17x3344, o17x5651, o17x3132] q17x10f0Part0021 q17x10f0Part0026 q17x10f0Part0031
    q17x10f0Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0038 : Tree := (.leaf [o17x3103,
   o17x3150, o17x5533, o17x3591, o17x3771, o17x3124, o17x5734])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0039 : Tree := (.leaf [o17x3103, o17x5539,
   o17x3124])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0040 : Tree := (.leaf [o17x3245,o17x5651])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0041 : Tree := (.leaf [o17x3103,o17x3320,o17x3615,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0042 : Tree := (.leaf [o17x5539,o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0043 : Tree := (.split [o17x5877, o17x3160, o17x3346,
    o17x5697, o17x3344, o17x5944] q17x10f0Part0039 q17x10f0Part0040 q17x10f0Part0041
    q17x10f0Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0044 : Tree := (.leaf [o17x3602, o17x3591,
   o17x5734])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0045 : Tree := (.leaf [o17x3330,o17x3323,o17x5947])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0046 : Tree := (.leaf [o17x3330,o17x3277,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0047 : Tree := (.leaf [o17x5734,o17x5651])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0048 : Tree := (.split [o17x3103, o17x3150, o17x5533,
    o17x3320, o17x3615, o17x5639] q17x10f0Part0044 q17x10f0Part0045 q17x10f0Part0046
    q17x10f0Part0047)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0049 : Tree := (.leaf [o17x3103,o17x5677])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0050 : Tree := (.leaf [o17x5745,o17x3160,o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0051 : Tree := (.leaf [o17x3103,o17x3160,o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0052 : Tree := (.leaf [o17x5745,o17x3160,o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0053 : Tree := (.split
    [o17x5539,o17x5533,o17x3124,o17x5697,o17x3344] q17x10f0Part0049 q17x10f0Part0050
    q17x10f0Part0051 q17x10f0Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0054 : Tree := (.split [o17x5531, o17x5641, o17x5634,
    o17x3146, o17x3186, o17x3181, o17x5535, o17x5556,
   o17x5553, o17x5537, o17x3111, o17x3158, o17x5538, o17x3616, o17x5548, o17x5945, o17x3592,
   o17x5946, o17x5622, o17x5558, o17x5638, o17x5632, o17x5826, o17x3132] q17x10f0Part0038
    q17x10f0Part0043 q17x10f0Part0048 q17x10f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0055 : Tree := (.leaf [o17x5531, o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0056 : Tree := (.leaf [o17x5531,o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0057 : Tree := (.leaf
    [o17x3190,o17x5565,o17x5542,o17x3198,o17x5564,o17x3347])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0058 : Tree := (.leaf
    [o17x5553,o17x5877,o17x3679,o17x5542,o17x5949,o17x5908])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0059 : Tree := (.leaf [o17x3145,o17x3544,o17x3576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0060 : Tree := (.split [o17x3160,o17x5587,o17x5548]
    q17x10f0Part0056 q17x10f0Part0057 q17x10f0Part0058 q17x10f0Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0064 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0065 : Tree := (.split
    [o17x5531,o17x5641,o17x5553,o17x3111,o17x3115,o17x3679,o17x5548] q17x10f0Part0061
    q17x10f0Part0062 q17x10f0Part0063 q17x10f0Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0066 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0067 : Tree := (.leaf [o17x5681])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0068 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0069 : Tree := (.leaf [o17x5531])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0070 : Tree := (.split [o17x3145,o17x3231,o17x3544,o17x5587]
    q17x10f0Part0066 q17x10f0Part0067 q17x10f0Part0068 q17x10f0Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0071 : Tree := (.split [o17x5539, o17x5540, o17x5541,
    o17x3154, o17x5532, o17x5534, o17x5555, o17x3195,
   o17x3156, o17x3286, o17x5537, o17x5628, o17x3118, o17x5622, o17x5554, o17x3226, o17x3161,
   o17x3302, o17x5948, o17x3635, o17x3124, o17x5677, o17x3199, o17x3172, o17x5697, o17x3132,
   o17x3230, o17x3136] q17x10f0Part0055 q17x10f0Part0060 q17x10f0Part0065 q17x10f0Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0072 : Tree := (.split [o17x3063, o17x5511, o17x3345,
    o17x5512, o17x5513, o17x5514, o17x3069,
    o17x3070, o17x5515, o17x5516, o17x5517, o17x5518, o17x5835, o17x3073, o17x3074, o17x3076,
    o17x3077, o17x3079, o17x3080, o17x5519, o17x3089, o17x3090, o17x3091, o17x5521, o17x5522,
    o17x5523, o17x5525, o17x5526, o17x5527, o17x5528, o17x3095, o17x5529, o17x5530]
    q17x10f0Part0016 q17x10f0Part0037 q17x10f0Part0054 q17x10f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0073 : Tree := (.leaf [o17x3156, o17x5601, o17x3111,
    o17x5543, o17x5547, o17x5527,
   o17x5528, o17x5951, o17x5655])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0074 : Tree := (.leaf
    [o17x5601,o17x3111,o17x3509,o17x3277,o17x5851,o17x3296,o17x5680,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0075 : Tree := (.leaf
    [o17x3219,o17x3111,o17x3277,o17x3337,o17x5680])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0076 : Tree := (.leaf [o17x3269,o17x5527,o17x5528,o17x5951])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0077 : Tree := (.split [o17x5512, o17x5599, o17x3106,
    o17x3198, o17x5563,
   o17x3148, o17x3344] q17x10f0Part0073 q17x10f0Part0074 q17x10f0Part0075 q17x10f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0078 : Tree := (.leaf [o17x5918])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0079 : Tree := (.leaf [o17x3290,o17x5918,o17x5952,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0080 : Tree := (.leaf [o17x3290,o17x5918,o17x3111])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0081 : Tree := (.leaf [o17x3269,o17x5918,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0082 : Tree := (.split [o17x5599, o17x3106, o17x5601,
    o17x5565, o17x3489, o17x3509, o17x3198, o17x5851,
   o17x3296, o17x3279, o17x3148, o17x5680, o17x3268, o17x3662] q17x10f0Part0078 q17x10f0Part0079
    q17x10f0Part0080 q17x10f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0083 : Tree := (.leaf [o17x5645, o17x5513, o17x3198,
    o17x3296, o17x3337, o17x3344])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0084 : Tree := (.leaf
    [o17x5918,o17x5645,o17x3106,o17x3489,o17x3198,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0085 : Tree := (.leaf
    [o17x5918,o17x5645,o17x5513,o17x3296,o17x3662])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0086 : Tree := (.leaf [o17x3106,o17x5601,o17x3198,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0087 : Tree := (.split [o17x3219, o17x5599, o17x3111,
    o17x3509, o17x3277, o17x3279, o17x3148, o17x5680,
   o17x3268, o17x5600] q17x10f0Part0083 q17x10f0Part0084 q17x10f0Part0085 q17x10f0Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0088 : Tree := (.leaf [o17x5599, o17x3296,
   o17x3148, o17x5528])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0089 : Tree := (.leaf [o17x5599,o17x3489,o17x3296,o17x3751])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0090 : Tree := (.leaf [o17x5599,o17x3489,o17x3296,o17x3148])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0091 : Tree := (.leaf [o17x3489,o17x3296,o17x5953,o17x3751])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0092 : Tree := (.split [o17x3269, o17x3106, o17x3286,
    o17x5565, o17x5851, o17x5608] q17x10f0Part0088 q17x10f0Part0089 q17x10f0Part0090
    q17x10f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0093 : Tree := (.split [o17x3063, o17x5541, o17x5511,
    o17x3154, o17x5532,
   o17x5534, o17x3181, o17x3067, o17x3158, o17x5938, o17x3071, o17x5587, o17x3346, o17x5588,
   o17x3259, o17x3163, o17x3089, o17x3196, o17x3172, o17x3227, o17x5697, o17x5544, o17x3743,
   o17x5595, o17x5596, o17x5597] q17x10f0Part0077 q17x10f0Part0082 q17x10f0Part0087
    q17x10f0Part0092)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0094 : Tree := (.leaf [o17x5918, o17x3106,
   o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0095 : Tree := (.leaf [o17x5918,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0096 : Tree := (.leaf [o17x5918,o17x3106])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0097 : Tree := (.leaf [o17x3269,o17x3106,o17x5952,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0098 : Tree := (.split [o17x5541, o17x5556, o17x3121,
    o17x5935, o17x5956, o17x5596] q17x10f0Part0094 q17x10f0Part0095 q17x10f0Part0096
    q17x10f0Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0099 : Tree := (.leaf [o17x5918,o17x3121])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0100 : Tree := (.leaf [o17x5758,o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0101 : Tree := (.leaf [o17x5758,o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0102 : Tree := (.leaf [o17x3269,o17x3121])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0103 : Tree := (.split
    [o17x5541,o17x5645,o17x5952,o17x3490,o17x5935,o17x3504] q17x10f0Part0099 q17x10f0Part0100
    q17x10f0Part0101 q17x10f0Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0104 : Tree := (.leaf [o17x5541])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0105 : Tree := (.leaf [o17x3495])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0106 : Tree := (.leaf [o17x3111,o17x5617,o17x3495])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0107 : Tree := (.leaf [o17x5541,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0108 : Tree := (.split
    [o17x5758,o17x5918,o17x5556,o17x3310,o17x3504] q17x10f0Part0104 q17x10f0Part0105
    q17x10f0Part0106 q17x10f0Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0109 : Tree := (.leaf [o17x3106])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0112 : Tree := (.leaf [o17x5850])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0113 : Tree := (.split [o17x3269, o17x3286, o17x5952,
    o17x3490, o17x3121, o17x3376, o17x5956, o17x5596] q17x10f0Part0109 q17x10f0Part0110
    q17x10f0Part0111 q17x10f0Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0114 : Tree := (.split [o17x3290, o17x3291, o17x5511,
    o17x5599, o17x5919, o17x3190, o17x5652, o17x5514,
   o17x5601, o17x5565, o17x3500, o17x5612, o17x5627, o17x3489, o17x5518, o17x3509, o17x5938,
   o17x5606, o17x5613, o17x5851, o17x5659, o17x3492, o17x3296, o17x5589, o17x5680, o17x5954,
   o17x5955, o17x5697, o17x5610, o17x3300, o17x5604, o17x3216, o17x3307, o17x3365]
    q17x10f0Part0098 q17x10f0Part0103 q17x10f0Part0108 q17x10f0Part0113)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0115 : Tree := (.leaf [o17x5513])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0116 : Tree := (.leaf [o17x3290,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0117 : Tree := (.leaf [o17x5513,o17x3493,o17x3333])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0118 : Tree := (.leaf [o17x3290,o17x3067,o17x3163])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0119 : Tree := (.split [o17x3219,
   o17x5645, o17x5534, o17x3111, o17x3158, o17x5606, o17x3071, o17x5587, o17x3296, o17x5596]
    q17x10f0Part0115 q17x10f0Part0116 q17x10f0Part0117 q17x10f0Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0120 : Tree := (.leaf [o17x3219, o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0121 : Tree := (.leaf [o17x3495,o17x3504])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0122 : Tree := (.leaf [o17x3219,o17x5534,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0123 : Tree := (.leaf
    [o17x5534,o17x3500,o17x3489,o17x5697,o17x5956])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0124 : Tree := (.split [o17x3290, o17x5758, o17x3291,
    o17x5645, o17x3111, o17x5617, o17x5612, o17x3310,
   o17x5518, o17x5606, o17x3296, o17x5620, o17x5957] q17x10f0Part0120 q17x10f0Part0121
    q17x10f0Part0122 q17x10f0Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0125 : Tree := (.leaf [o17x5513, o17x3807])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0126 : Tree := (.leaf [o17x3678,o17x5758,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0127 : Tree := (.leaf [o17x3678,o17x5758])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0128 : Tree := (.leaf [o17x5758,o17x3071,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0129 : Tree := (.split [o17x3219, o17x3146, o17x5645,
    o17x5534, o17x3111, o17x5612, o17x3492, o17x3493,
   o17x3090, o17x3340, o17x3660, o17x5957] q17x10f0Part0125 q17x10f0Part0126 q17x10f0Part0127
    q17x10f0Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0130 : Tree := (.leaf [o17x3219, o17x3106, o17x3111,
    o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0131 : Tree := (.leaf [o17x3106,o17x3111,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0132 : Tree := (.leaf [o17x3219,o17x3111,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0133 : Tree := (.leaf [o17x3106,o17x5612])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0134 : Tree := (.split [o17x3290, o17x5541, o17x3291,
    o17x5532, o17x5534, o17x5606, o17x3071, o17x3296,
   o17x5697, o17x5956, o17x5596, o17x5957] q17x10f0Part0130 q17x10f0Part0131 q17x10f0Part0132
    q17x10f0Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0135 : Tree := (.split [o17x5511, o17x3154, o17x5918,
    o17x5599, o17x3625, o17x5652, o17x3181, o17x5556,
   o17x5565, o17x3070, o17x5627, o17x3509, o17x5938, o17x5613, o17x5851, o17x3265, o17x5560,
   o17x3279, o17x5939, o17x5872, o17x5680, o17x3196, o17x3268, o17x3662, o17x3172, o17x5600,
   o17x5610, o17x3289, o17x3743, o17x5604, o17x3306, o17x5615, o17x5597] q17x10f0Part0119
    q17x10f0Part0124 q17x10f0Part0129 q17x10f0Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0136 : Tree := (.leaf [o17x5953])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0137 : Tree := (.leaf [o17x5952,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0138 : Tree := (.leaf [o17x5952,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0139 : Tree := (.leaf [o17x5952,o17x5953])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0140 : Tree := (.split [o17x5511,
   o17x3376] q17x10f0Part0136 q17x10f0Part0137 q17x10f0Part0138 q17x10f0Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0141 : Tree := (.leaf [o17x5511])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0142 : Tree := (.leaf [o17x5919,o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0143 : Tree := (.leaf [o17x5919,o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0145 : Tree := (.split [o17x5612, o17x5952, o17x3376,
    o17x3279, o17x5610, o17x5604, o17x5958, o17x3763] q17x10f0Part0141 q17x10f0Part0142
    q17x10f0Part0143 q17x10f0Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0147 : Tree := (.leaf [o17x5919,o17x5612,o17x3490,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0148 : Tree := (.leaf [o17x5919,o17x5612,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0149 : Tree := (.leaf [o17x5612,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0150 : Tree := (.split
    [o17x5511,o17x5599,o17x5952,o17x3376,o17x5610] q17x10f0Part0146 q17x10f0Part0147
    q17x10f0Part0148 q17x10f0Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0151 : Tree := (.leaf [o17x5953])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0152 : Tree := (.leaf [o17x5612,o17x3279])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0153 : Tree := (.leaf [o17x5511,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0154 : Tree := (.leaf [o17x5953])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0155 : Tree := (.split
    [o17x5952,o17x3376,o17x5958,o17x3271,o17x3763] q17x10f0Part0151 q17x10f0Part0152
    q17x10f0Part0153 q17x10f0Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0156 : Tree := (.split [o17x3269, o17x5532, o17x3106,
    o17x5602, o17x3190, o17x5652, o17x3286, o17x5565,
   o17x5516, o17x3489, o17x3509, o17x5628, o17x5938, o17x3198, o17x5613, o17x5563, o17x5851,
   o17x3121, o17x3296, o17x5608, o17x5697, o17x5595, o17x5596, o17x5597] q17x10f0Part0140
    q17x10f0Part0145 q17x10f0Part0150 q17x10f0Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0157 : Tree := (.split [o17x3236, o17x5566, o17x5568,
    o17x3202, o17x3069, o17x3241, o17x5542, o17x3242,
   o17x3243, o17x5569, o17x3245, o17x3206, o17x3336, o17x5696, o17x3247, o17x5564, o17x5549,
   o17x5572, o17x5574, o17x5575, o17x3250, o17x5576, o17x5552, o17x5577, o17x5578, o17x3253,
   o17x5579, o17x3193, o17x5950, o17x5580, o17x5581, o17x5927, o17x3177, o17x5582, o17x5583,
   o17x5821, o17x5584, o17x3256] q17x10f0Part0093 q17x10f0Part0114 q17x10f0Part0135
    q17x10f0Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0158 : Tree := (.leaf [o17x3103, o17x5533, o17x5622])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0159 : Tree := (.leaf [o17x3236,o17x5622])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0160 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0161 : Tree := (.leaf [o17x3103,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0162 : Tree := (.split [o17x5531, o17x3150,
   o17x5553, o17x3330, o17x5538, o17x3615, o17x3079] q17x10f0Part0158 q17x10f0Part0159
    q17x10f0Part0160 q17x10f0Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0163 : Tree := (.leaf [o17x5531, o17x5622, o17x5826,
    o17x5650])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0164 : Tree := (.leaf [o17x5542,o17x5564,o17x5650])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0165 : Tree := (.leaf [o17x5531,o17x5650])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0166 : Tree := (.leaf
    [o17x5542,o17x5622,o17x5564,o17x5590,o17x5521])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0167 : Tree := (.split [o17x3236, o17x3341, o17x3154,
    o17x5645, o17x3330, o17x5646, o17x3160, o17x3245,
   o17x3331, o17x3333, o17x5574] q17x10f0Part0163 q17x10f0Part0164 q17x10f0Part0165
    q17x10f0Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0169 : Tree := (.leaf [o17x3236,o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0170 : Tree := (.leaf [o17x5645])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0171 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0172 : Tree := (.split
    [o17x5531,o17x3150,o17x3154,o17x5553,o17x3330,o17x5538,o17x3615,o17x5650] q17x10f0Part0168
    q17x10f0Part0169 q17x10f0Part0170 q17x10f0Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0173 : Tree := (.leaf [o17x3103,
   o17x3615])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0174 : Tree := (.leaf [o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0175 : Tree := (.leaf [o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0176 : Tree := (.leaf [o17x3245])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0177 : Tree := (.split [o17x5531, o17x3150, o17x3236,
    o17x5622, o17x5521, o17x5826, o17x3197] q17x10f0Part0173 q17x10f0Part0174 q17x10f0Part0175
    q17x10f0Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0178 : Tree := (.split [o17x3219, o17x3613, o17x5511,
    o17x5512, o17x5634, o17x3146, o17x5513, o17x3625,
   o17x5635, o17x5920, o17x5535, o17x5537, o17x3113, o17x3320, o17x5619, o17x3076, o17x3077,
   o17x5637, o17x3080, o17x5560, o17x3819, o17x3709, o17x3337, o17x5519, o17x5638, o17x3323,
   o17x5947, o17x3324, o17x5640, o17x3216, o17x3132, o17x5596] q17x10f0Part0162 q17x10f0Part0167
    q17x10f0Part0172 q17x10f0Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0179 : Tree := (.leaf [o17x3341, o17x3325])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0180 : Tree := (.leaf [o17x3341,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0181 : Tree := (.leaf [o17x3341,o17x3325])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0182 : Tree := (.leaf [o17x3341,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0183 : Tree := (.split [o17x5656,
   o17x5513, o17x5635, o17x5535, o17x5657, o17x5542, o17x5587, o17x3206, o17x3819, o17x3333,
   o17x3618, o17x5658, o17x5640, o17x5596] q17x10f0Part0179 q17x10f0Part0180 q17x10f0Part0181
    q17x10f0Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0184 : Tree := (.leaf [o17x5513, o17x5635, o17x5657])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0185 : Tree := (.leaf [o17x3678,o17x5758,o17x5957])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0186 : Tree := (.leaf [o17x3678,o17x5657])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0187 : Tree := (.leaf [o17x5513])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0188 : Tree := (.split [o17x5566, o17x5568, o17x5656,
    o17x3310, o17x3493, o17x3206, o17x3333, o17x5572,
   o17x3340, o17x3807, o17x3660, o17x5680, o17x3196, o17x3268, o17x3662, o17x5658]
    q17x10f0Part0184 q17x10f0Part0185 q17x10f0Part0186 q17x10f0Part0187)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0189 : Tree := (.leaf [o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0190 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0191 : Tree := (.leaf [o17x3341,o17x3707,o17x3303])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0192 : Tree := (.leaf [o17x3341,o17x3206,o17x3303])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0193 : Tree := (.split [o17x5566, o17x5656, o17x5513,
    o17x5635, o17x5535, o17x3310, o17x5657, o17x5646,
   o17x3493, o17x3333, o17x3340, o17x3268, o17x3662, o17x5658] q17x10f0Part0189 q17x10f0Part0190
    q17x10f0Part0191 q17x10f0Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0194 : Tree := (.leaf [o17x5656, o17x5657, o17x3807,
   o17x5658])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0195 : Tree := (.leaf [o17x3509,o17x3807,o17x3662,o17x5658])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0196 : Tree := (.leaf
    [o17x5656,o17x5635,o17x5657,o17x3662,o17x5658])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0197 : Tree := (.leaf [o17x3509,o17x3662])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0198 : Tree := (.split [o17x5568, o17x5513, o17x3310,
    o17x5542, o17x5587, o17x3493, o17x3206, o17x3333,
   o17x5572, o17x5680, o17x3250, o17x3196, o17x3268] q17x10f0Part0194 q17x10f0Part0195
    q17x10f0Part0196 q17x10f0Part0197)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0199 : Tree := (.split [o17x3219, o17x3236, o17x5511,
    o17x3154, o17x5918, o17x3146, o17x5645, o17x5920,
   o17x5652, o17x3241, o17x5832, o17x3330, o17x5619, o17x3160, o17x3331, o17x5560, o17x5654,
   o17x5962, o17x3336, o17x5696, o17x5575, o17x3299, o17x3306, o17x5584] q17x10f0Part0183
    q17x10f0Part0188 q17x10f0Part0193 q17x10f0Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0200 : Tree := (.leaf [o17x5531, o17x5662, o17x5553])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0201 : Tree := (.leaf [o17x5662,o17x3236,o17x5746])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0202 : Tree := (.leaf [o17x5662,o17x5746])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0203 : Tree := (.leaf [o17x5531,o17x5662,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0204 : Tree := (.split [o17x3281,
   o17x5634, o17x3437, o17x5513, o17x3707, o17x5667] q17x10f0Part0200 q17x10f0Part0201
    q17x10f0Part0202 q17x10f0Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0207 : Tree := (.leaf [o17x3522])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0209 : Tree := (.split
    [o17x5662,o17x3236,o17x5746,o17x5511,o17x5513,o17x3707] q17x10f0Part0205 q17x10f0Part0206
    q17x10f0Part0207 q17x10f0Part0208)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0210 : Tree := (.leaf
    [o17x5662,o17x3150,o17x5746,o17x5511,o17x3707,o17x3522])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0211 : Tree := (.leaf [o17x5512,o17x5634,o17x3707])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0212 : Tree := (.leaf [o17x5746,o17x3241,o17x3299])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0213 : Tree := (.leaf [o17x5662,o17x3150,o17x5746,o17x3707])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0214 : Tree := (.leaf [o17x5634,o17x3241,o17x3206,o17x3299])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0215 : Tree := (.split
    [o17x3236,o17x5511,o17x5918,o17x5513,o17x5619] q17x10f0Part0211 q17x10f0Part0212
    q17x10f0Part0213 q17x10f0Part0214)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0216 : Tree := (.split [o17x3219, o17x3613, o17x3341,
    o17x3154, o17x3146, o17x5645, o17x5656, o17x3325,
   o17x5635, o17x5920, o17x5535, o17x3113, o17x5832, o17x3320, o17x3330, o17x3277, o17x5657,
   o17x5646, o17x3160, o17x5661, o17x3657, o17x3331, o17x3336, o17x3819, o17x3337, o17x5519,
   o17x3333, o17x3340, o17x3807, o17x3776, o17x5666, o17x5640, o17x5596] q17x10f0Part0204
    q17x10f0Part0209 q17x10f0Part0210 q17x10f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0217 : Tree := (.leaf [o17x3625, o17x5635, o17x3346,
    o17x5548, o17x3709, o17x3344, o17x3197])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0218 : Tree := (.leaf [o17x5645,o17x3198,o17x3346,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0219 : Tree := (.leaf
    [o17x5645,o17x5635,o17x3331,o17x3709,o17x5947,o17x5658])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0220 : Tree := (.leaf [o17x3198,o17x3242,o17x3346,o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0221 : Tree := (.split [o17x3219, o17x3345, o17x5512,
    o17x5634, o17x3146,
   o17x5920, o17x5535, o17x5537, o17x3077, o17x3080, o17x5622, o17x5590, o17x5528, o17x5640]
    q17x10f0Part0217 q17x10f0Part0218 q17x10f0Part0219 q17x10f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0222 : Tree := (.leaf [o17x5512, o17x5514, o17x3156,
    o17x5590, o17x3344,
   o17x5640])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0223 : Tree := (.leaf
    [o17x5566,o17x5918,o17x3067,o17x3509,o17x3296,o17x5572,o17x5680,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0224 : Tree := (.leaf
    [o17x5656,o17x3156,o17x5657,o17x3333,o17x5680,o17x3268,o17x5658,o17x5640])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0225 : Tree := (.leaf
    [o17x5512,o17x3067,o17x3198,o17x3346,o17x5572,o17x3089,o17x5680,o17x5576,o17x3344])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0226 : Tree := (.split [o17x3219, o17x3146, o17x5645,
    o17x3241, o17x3277, o17x3331, o17x3206, o17x5782,
   o17x3336, o17x3250, o17x5584] q17x10f0Part0222 q17x10f0Part0223 q17x10f0Part0224
    q17x10f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0227 : Tree := (.leaf [o17x3341, o17x5590])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0228 : Tree := (.leaf [o17x5656,o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0229 : Tree := (.leaf [o17x5656,o17x3206])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0230 : Tree := (.leaf [o17x3206,o17x5528])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0231 : Tree := (.split [o17x3219, o17x5512, o17x5634,
    o17x3146, o17x5645, o17x5635, o17x5920, o17x5535,
   o17x3320, o17x3330, o17x3277, o17x3331, o17x3336, o17x3709, o17x3333, o17x3776, o17x5658,
   o17x5640] q17x10f0Part0227 q17x10f0Part0228 q17x10f0Part0229 q17x10f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0232 : Tree := (.leaf [o17x3219, o17x3077, o17x5547])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0233 : Tree := (.leaf [o17x3219,o17x3331,o17x5572,o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0234 : Tree := (.leaf [o17x3219,o17x3077,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0235 : Tree := (.leaf [o17x3077,o17x5572,o17x5547])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0236 : Tree := (.split [o17x5541, o17x5512, o17x5514,
    o17x3156, o17x5938, o17x3198, o17x3242, o17x3346,
   o17x3080, o17x3259, o17x3206, o17x5590, o17x5697, o17x5527, o17x5528, o17x5584]
    q17x10f0Part0232 q17x10f0Part0233 q17x10f0Part0234 q17x10f0Part0235)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0237 : Tree := (.split [o17x3236, o17x5511, o17x3154,
    o17x5513, o17x3113, o17x5545, o17x5619, o17x5542,
   o17x5653, o17x3160, o17x5587, o17x3245, o17x5560, o17x5654, o17x3819, o17x5564, o17x3337,
   o17x5519, o17x5574, o17x5575, o17x5521, o17x5522, o17x3196, o17x5577, o17x5526, o17x5651,
   o17x3132, o17x5596, o17x5655] q17x10f0Part0221 q17x10f0Part0226 q17x10f0Part0231
    q17x10f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0238 : Tree := (.split [o17x3063, o17x5599, o17x5534,
    o17x3181, o17x3070, o17x3111, o17x5627, o17x5517,
   o17x5628, o17x3313, o17x3073, o17x3203, o17x5945, o17x3265, o17x3161, o17x3302, o17x3213,
   o17x3148, o17x5959, o17x5960, o17x3353, o17x3316, o17x5558, o17x5629, o17x3317, o17x5630,
   o17x5872, o17x5961, o17x5594, o17x5632, o17x5579, o17x5544, o17x3289, o17x5597, o17x5633]
    q17x10f0Part0178 q17x10f0Part0199 q17x10f0Part0216 q17x10f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0239 : Tree := (.leaf [o17x3145, o17x5540, o17x3679,
    o17x3118, o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0240 : Tree := (.leaf [o17x3145, o17x5540])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0241 : Tree := (.leaf [o17x5540,o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0242 : Tree := (.leaf [o17x5540,o17x5511,o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0243 : Tree := (.leaf [o17x3145,o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0244 : Tree := (.split [o17x3190, o17x5652, o17x5695,
    o17x5694, o17x5542, o17x5594, o17x3769, o17x3720,
   o17x5964, o17x3610] q17x10f0Part0240 q17x10f0Part0241 q17x10f0Part0242 q17x10f0Part0243)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0245 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0246 : Tree := (.leaf [o17x5694])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0247 : Tree := (.leaf [o17x5694,o17x5548])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0248 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0249 : Tree := (.split
    [o17x5540,o17x5511,o17x5652,o17x3118,o17x3172,o17x5526] q17x10f0Part0245 q17x10f0Part0246
    q17x10f0Part0247 q17x10f0Part0248)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0250 : Tree := (.leaf [o17x3145,o17x3103,o17x5540])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0251 : Tree := (.split [o17x3269,
   o17x3063, o17x3345, o17x5532, o17x5534, o17x5565, o17x5517, o17x5875, o17x3139, o17x5678,
   o17x5835, o17x5692, o17x3077, o17x5622, o17x3226, o17x3302, o17x5948, o17x5520, o17x3354,
   o17x5525, o17x5905, o17x5697, o17x3130, o17x3356, o17x3132, o17x5951, o17x3136]
    q17x10f0Part0239 q17x10f0Part0244 q17x10f0Part0249 q17x10f0Part0250)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0252 : Tree := (.leaf [o17x3345, o17x5743, o17x3077])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0253 : Tree := (.leaf [o17x3489,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0254 : Tree := (.leaf [o17x3345])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0255 : Tree := (.leaf [o17x3345,o17x5743,o17x3489])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0256 : Tree := (.split [o17x5543, o17x5520, o17x5525,
    o17x5611, o17x3715, o17x3130,
   o17x5847, o17x5691, o17x5530] q17x10f0Part0252 q17x10f0Part0253 q17x10f0Part0254
    q17x10f0Part0255)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0257 : Tree := (.leaf [o17x5520])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0260 : Tree := (.leaf [o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0261 : Tree := (.split [o17x3241, o17x3489, o17x5952,
    o17x3243, o17x3376, o17x3296, o17x5958, o17x3763,
   o17x5597] q17x10f0Part0257 q17x10f0Part0258 q17x10f0Part0259 q17x10f0Part0260)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0262 : Tree := (.leaf [o17x5511, o17x5520, o17x3715,
   o17x3130])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0263 : Tree := (.leaf [o17x5952,o17x3296,o17x5958])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0264 : Tree := (.leaf [o17x5511])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0265 : Tree := (.leaf [o17x3296,o17x5520,o17x3715,o17x5958])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0266 : Tree := (.split [o17x3241, o17x3489, o17x3243,
    o17x5597, o17x5584] q17x10f0Part0262 q17x10f0Part0263 q17x10f0Part0264 q17x10f0Part0265)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0267 : Tree := (.leaf [o17x3345, o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0268 : Tree := (.leaf [o17x5743,o17x5952,o17x3563,o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0269 : Tree := (.leaf [o17x5743,o17x5952,o17x3563])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0270 : Tree := (.leaf [o17x5743,o17x5678,o17x5952,o17x3563])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0271 : Tree := (.split [o17x3489, o17x5692, o17x3376,
    o17x5520, o17x5611, o17x3715, o17x5597, o17x5530] q17x10f0Part0267 q17x10f0Part0268
    q17x10f0Part0269 q17x10f0Part0270)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0272 : Tree := (.split [o17x3269, o17x5566, o17x3063,
    o17x5568, o17x5532, o17x3202, o17x3190, o17x5652,
   o17x5565, o17x3139, o17x3242, o17x5569, o17x5622, o17x5572, o17x5576, o17x5594, o17x5697,
   o17x5544, o17x3720, o17x3751, o17x5687, o17x3364, o17x3365, o17x5951, o17x5596, o17x5583,
   o17x3256, o17x3718] q17x10f0Part0256 q17x10f0Part0261 q17x10f0Part0266 q17x10f0Part0271)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0273 : Tree := (.leaf [o17x3118, o17x5548, o17x3356])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0274 : Tree := (.leaf [o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0276 : Tree := (.leaf [o17x5875])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0277 : Tree := (.split [o17x5540, o17x3345,
   o17x5512, o17x3077, o17x5673, o17x3130, o17x3136] q17x10f0Part0273 q17x10f0Part0274
    q17x10f0Part0275 q17x10f0Part0276)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0278 : Tree := (.leaf [o17x3345, o17x5520, o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0279 : Tree := (.leaf [o17x3489,o17x5608,o17x5691])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0280 : Tree := (.leaf [o17x3148,o17x3130,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0281 : Tree := (.leaf [o17x5520,o17x3130,o17x5691,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0282 : Tree := (.split [o17x5566, o17x5568, o17x3241,
    o17x5565, o17x5569, o17x5572, o17x5576, o17x3751,
   o17x5584, o17x5928] q17x10f0Part0278 q17x10f0Part0279 q17x10f0Part0280 q17x10f0Part0281)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0283 : Tree := (.leaf [o17x5540, o17x5515, o17x3077])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0284 : Tree := (.leaf [o17x5566,o17x5568,o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0285 : Tree := (.leaf [o17x5568,o17x5599,o17x3111,o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0286 : Tree := (.leaf [o17x5566,o17x5568,o17x3077,o17x5576])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0287 : Tree := (.split [o17x3345, o17x5512, o17x5569,
    o17x5543, o17x5572, o17x5574, o17x3130, o17x3621] q17x10f0Part0283 q17x10f0Part0284
    q17x10f0Part0285 q17x10f0Part0286)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0288 : Tree := (.leaf [o17x5540, o17x3077])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0289 : Tree := (.leaf [o17x5566,o17x3751])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0290 : Tree := (.leaf [o17x5566,o17x3077,o17x5948])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0291 : Tree := (.leaf [o17x5566,o17x3077,o17x5948,o17x5847])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0292 : Tree := (.split [o17x3345, o17x5568, o17x5652,
    o17x5565, o17x3139, o17x5678, o17x5569, o17x5572,
   o17x5520, o17x5576, o17x5691] q17x10f0Part0288 q17x10f0Part0289 q17x10f0Part0290
    q17x10f0Part0291)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0293 : Tree := (.split [o17x3269, o17x3063, o17x5511,
    o17x5532, o17x5534, o17x3202, o17x3190, o17x5694,
   o17x5542, o17x3074, o17x5622, o17x3302, o17x5564, o17x3172, o17x5552, o17x3227, o17x5577,
   o17x5526, o17x5697, o17x3720, o17x5951, o17x5596, o17x5583] q17x10f0Part0277 q17x10f0Part0282
    q17x10f0Part0287 q17x10f0Part0292)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0294 : Tree := (.leaf [o17x3145, o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0295 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0296 : Tree := (.leaf [o17x3489])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0297 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0298 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0299 : Tree := (.split [o17x5566] q17x10f0Part0295
    q17x10f0Part0296 q17x10f0Part0297 q17x10f0Part0298)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0300 : Tree := (.leaf [o17x3103,o17x5566,o17x3077])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0301 : Tree := (.leaf [o17x3145,o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0302 : Tree := (.split [o17x3269, o17x3063, o17x3345,
    o17x5743, o17x3190, o17x5652, o17x5565, o17x5695,
   o17x5517, o17x3139, o17x5619, o17x5542, o17x5678, o17x5692, o17x5696, o17x5948, o17x5520,
   o17x3354, o17x5594, o17x3769, o17x3715, o17x5544, o17x3720, o17x3130, o17x5847, o17x5964,
   o17x3197, o17x3365, o17x3610] q17x10f0Part0294 q17x10f0Part0299 q17x10f0Part0300
    q17x10f0Part0301)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0303 : Tree := (.split [o17x5539, o17x5541, o17x3154,
    o17x3106, o17x5514, o17x3195, o17x3286, o17x5516,
   o17x5518, o17x5628, o17x3198, o17x3073, o17x5563, o17x3160, o17x5587, o17x3346, o17x5676,
   o17x3245, o17x5560, o17x3161, o17x3347, o17x3089, o17x3191, o17x3196, o17x5963, o17x5953,
   o17x3193, o17x5651, o17x5581, o17x3271, o17x5595, o17x3177, o17x3135] q17x10f0Part0251
    q17x10f0Part0272 q17x10f0Part0293 q17x10f0Part0302)
/-- Generated certificate helper. -/
noncomputable def q17x10f0Part0304 : Tree := (.split [] q17x10f0Part0072
    q17x10f0Part0157 q17x10f0Part0238 q17x10f0Part0303)

/-- Generated certificate tree. -/
noncomputable def q17x10f0 : Tree := q17x10f0Part0304
theorem okq17x10f0 : (covered 17 dirs17 (5, 2, 5) (1, 0, 0) (0, 1, 1) q17x10f0 |||
  (sunMask% [
      "14000000000160008008z54/88z12/1z129/1020200000015c0000300001z60/40000000008000",
      "000001z169/18z77/48z77/4z74/8z44/2z26/8001860c1043040000000008208z51/20a100000",
      "041z12/2z12/4z10/22z139/14301280000020000001z146/4z67/53000008z24/1z36/118z15/",
      "c00000001z58/2z28/2010002z162/c00000020002300001z56/240000001z11/8z11/az25/8z9",
      "4/200000001z11/8z48/200000048z28/9004000200800000004z19/6192000002400400000000",
      "01040008z162/648z14/82z18/12008000001z66/30000000002z27/48002z52/204z28/410002",
      "20000028z338/c000001z13/4z114/1z79/81z11/4z31/2z108/8z43/1z74/19c0100c00000408",
      "z61/1740000018000808z13/8z28/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
