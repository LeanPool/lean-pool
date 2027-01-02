/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x4f3` for the tripleq17x4face3 case. -/
noncomputable def q17x4f3Part0000 : Tree := (.leaf [o17x3375, o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0001 : Tree := (.leaf [o17x3375,o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0002 : Tree := (.leaf [o17x3375,o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0003 : Tree := (.leaf [o17x3375,o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0004 : Tree := (.split [o17x3269, o17x3063, o17x3345,
    o17x3155, o17x3371, o17x3106, o17x3190, o17x3286, o17x3287,
    o17x3266, o17x3139, o17x3611, o17x3198, o17x3587, o17x3073, o17x3076, o17x3160, o17x3634,
    o17x3079, o17x3206, o17x3719, o17x3351, o17x3233, o17x3354, o17x3720, o17x3374, o17x3193,
    o17x3364, o17x3365, o17x3133, o17x3572, o17x3102] q17x4f3Part0000 q17x4f3Part0001
    q17x4f3Part0002 q17x4f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0005 : Tree := (.leaf [o17x3368, o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0006 : Tree := (.leaf [o17x3107,o17x3299,o17x3300])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0007 : Tree := (.leaf [o17x3368,o17x3483])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0008 : Tree := (.leaf [o17x3368,o17x3483])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0009 : Tree := (.split [o17x3269, o17x3272, o17x3273,
    o17x3063, o17x3285, o17x3202, o17x3190, o17x3241,
   o17x3286, o17x3500, o17x3076, o17x3160, o17x3346, o17x3206, o17x3719, o17x3081, o17x3233,
   o17x3215, o17x3721, o17x3193] q17x4f3Part0005 q17x4f3Part0006 q17x4f3Part0007
    q17x4f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0010 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0011 : Tree := (.leaf [o17x3233])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0012 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0013 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0014 : Tree := (.split [o17x3063, o17x3500, o17x3720,
    o17x3374] q17x4f3Part0010 q17x4f3Part0011 q17x4f3Part0012 q17x4f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0015 : Tree := (.leaf [o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0016 : Tree := (.leaf [o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0017 : Tree := (.leaf [o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0019 : Tree := (.split [o17x3063,o17x3241,o17x3500,o17x3233]
    q17x4f3Part0015 q17x4f3Part0016 q17x4f3Part0017 q17x4f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0020 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0021 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0022 : Tree := (.leaf [o17x3389,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0023 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0024 : Tree := (.split [o17x3292, o17x3202, o17x3241,
    o17x3500, o17x3724, o17x3725, o17x3467, o17x3726] q17x4f3Part0020 q17x4f3Part0021
    q17x4f3Part0022 q17x4f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0025 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0026 : Tree := (.split [o17x3269, o17x3272, o17x3488,
    o17x3273, o17x3286, o17x3474, o17x3483, o17x3722,
   o17x3723, o17x3356] q17x4f3Part0014 q17x4f3Part0019 q17x4f3Part0024 q17x4f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0027 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0028 : Tree := (.leaf [o17x3155,o17x3138,o17x3087,o17x3303])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0029 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0030 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0031 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0032 : Tree := (.split [o17x3354,o17x3102] q17x4f3Part0028
    q17x4f3Part0029 q17x4f3Part0030 q17x4f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0033 : Tree := (.leaf [o17x3438,o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0034 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0035 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0036 : Tree := (.leaf [o17x3438,o17x3394,o17x3727,o17x3728])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0037 : Tree := (.split [o17x3398] q17x4f3Part0033
    q17x4f3Part0034 q17x4f3Part0035 q17x4f3Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0038 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0039 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0041 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0042 : Tree := (.split [o17x3438,o17x3116,o17x3326,o17x3728]
    q17x4f3Part0038 q17x4f3Part0039 q17x4f3Part0040 q17x4f3Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0043 : Tree := (.split [o17x3375, o17x3488, o17x3063,
    o17x3525, o17x3290, o17x3301, o17x3266, o17x3572] q17x4f3Part0027 q17x4f3Part0032
    q17x4f3Part0037 q17x4f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0044 : Tree := (.split [o17x3236, o17x3291, o17x3295,
    o17x3484, o17x3357, o17x3362, o17x3372,
    o17x3562, o17x3358, o17x3563, o17x3121, o17x3376, o17x3245, o17x3259, o17x3711, o17x3476,
    o17x3576, o17x3712, o17x3169, o17x3713, o17x3714, o17x3196, o17x3304, o17x3373, o17x3715,
    o17x3348, o17x3307, o17x3716, o17x3559, o17x3717, o17x3308, o17x3366, o17x3718]
    q17x4f3Part0004 q17x4f3Part0009 q17x4f3Part0026 q17x4f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0045 : Tree := (.leaf [o17x3107, o17x3076, o17x3562,
   o17x3563, o17x3300, o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0047 : Tree := (.leaf [o17x3304])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0048 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0049 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0050 : Tree := (.split
    [o17x3137,o17x3069,o17x3562,o17x3297,o17x3193] q17x4f3Part0046 q17x4f3Part0047
    q17x4f3Part0048 q17x4f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0051 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0052 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0053 : Tree := (.leaf [o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0054 : Tree := (.leaf [o17x3474])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0055 : Tree := (.split [o17x3488,o17x3297,o17x3476]
    q17x4f3Part0051 q17x4f3Part0052 q17x4f3Part0053 q17x4f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0056 : Tree := (.leaf [o17x3488,o17x3076,o17x3562,o17x3213])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0057 : Tree := (.split [o17x3236, o17x3237, o17x3189,
    o17x3286,
   o17x3144, o17x3346, o17x3121, o17x3321, o17x3081] q17x4f3Part0045 q17x4f3Part0050
    q17x4f3Part0055 q17x4f3Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0058 : Tree := (.leaf [o17x3237, o17x3239, o17x3069,
    o17x3316, o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0059 : Tree := (.leaf [o17x3488,o17x3237,o17x3239,o17x3504])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0060 : Tree := (.leaf [o17x3237,o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0061 : Tree := (.leaf [o17x3237,o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0064 : Tree := (.split [o17x3488,o17x3495,o17x3504,o17x3399]
    q17x4f3Part0060 q17x4f3Part0061 q17x4f3Part0062 q17x4f3Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0065 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0066 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0069 : Tree := (.split [o17x3488,o17x3237,o17x3504]
    q17x4f3Part0065 q17x4f3Part0066 q17x4f3Part0067 q17x4f3Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0070 : Tree := (.split [o17x3236, o17x3189, o17x3155,
    o17x3414, o17x3363, o17x3203, o17x3081, o17x3297,
   o17x3298, o17x3304] q17x4f3Part0058 q17x4f3Part0059 q17x4f3Part0064 q17x4f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0071 : Tree := (.leaf [o17x3237, o17x3474])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0073 : Tree := (.leaf [o17x3474,o17x3386])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0074 : Tree := (.leaf [o17x3474,o17x3386,o17x3476])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0075 : Tree := (.split [o17x3203] q17x4f3Part0071
    q17x4f3Part0072 q17x4f3Part0073 q17x4f3Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0078 : Tree := (.leaf [o17x3386])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0079 : Tree := (.leaf [o17x3386])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0080 : Tree := (.split [o17x3203] q17x4f3Part0076
    q17x4f3Part0077 q17x4f3Part0078 q17x4f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0081 : Tree := (.leaf [o17x3474,o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0082 : Tree := (.leaf [o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0083 : Tree := (.leaf [o17x3474])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0084 : Tree := (.leaf [o17x3474,o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0085 : Tree := (.split [o17x3386] q17x4f3Part0081
    q17x4f3Part0082 q17x4f3Part0083 q17x4f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0086 : Tree := (.leaf [o17x3476])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0089 : Tree := (.leaf [o17x3476,o17x3734])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0090 : Tree := (.split [o17x3474,o17x3386,o17x3203]
    q17x4f3Part0086 q17x4f3Part0087 q17x4f3Part0088 q17x4f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0091 : Tree := (.split [o17x3488, o17x3189, o17x3155,
    o17x3371, o17x3414, o17x3493, o17x3495, o17x3298,
   o17x3731, o17x3732, o17x3399, o17x3465, o17x3355, o17x3733] q17x4f3Part0075 q17x4f3Part0080
    q17x4f3Part0085 q17x4f3Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0092 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0093 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0094 : Tree := (.leaf [o17x3414,o17x3724,o17x3399])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0095 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0096 : Tree := (.split [o17x3236, o17x3286, o17x3203,
    o17x3562, o17x3346] q17x4f3Part0092 q17x4f3Part0093 q17x4f3Part0094 q17x4f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0097 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0098 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0099 : Tree := (.leaf [o17x3386,o17x3248])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0100 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0101 : Tree := (.split [o17x3236,o17x3414,o17x3203,o17x3399]
    q17x4f3Part0097 q17x4f3Part0098 q17x4f3Part0099 q17x4f3Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0102 : Tree := (.leaf [o17x3203,
   o17x3734])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0103 : Tree := (.leaf [o17x3203,o17x3248])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0104 : Tree := (.leaf [o17x3734])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0105 : Tree := (.leaf [o17x3734])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0106 : Tree := (.split [o17x3414, o17x3724, o17x3731,
    o17x3399, o17x3737, o17x3465, o17x3355] q17x4f3Part0102 q17x4f3Part0103 q17x4f3Part0104
    q17x4f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0107 : Tree := (.leaf [o17x3236, o17x3286, o17x3389,
   o17x3346])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0108 : Tree := (.leaf [o17x3236,o17x3286,o17x3414])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0109 : Tree := (.leaf [o17x3414,o17x3389,o17x3731,o17x3737])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0110 : Tree := (.leaf [o17x3236,o17x3286,o17x3389])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0111 : Tree := (.split [o17x3724, o17x3399, o17x3734,
    o17x3465, o17x3733] q17x4f3Part0107 q17x4f3Part0108 q17x4f3Part0109 q17x4f3Part0110)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0112 : Tree := (.split [o17x3488, o17x3371, o17x3474,
    o17x3563, o17x3735, o17x3493, o17x3736, o17x3476] q17x4f3Part0096 q17x4f3Part0101
    q17x4f3Part0106 q17x4f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0113 : Tree := (.split [o17x3269, o17x3272, o17x3273,
    o17x3285, o17x3292, o17x3202, o17x3241, o17x3295,
   o17x3500, o17x3267, o17x3729, o17x3506, o17x3376, o17x3296, o17x3575, o17x3424, o17x3233,
   o17x3723, o17x3299, o17x3305, o17x3730] q17x4f3Part0057 q17x4f3Part0070 q17x4f3Part0091
    q17x4f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0114 : Tree := (.leaf [o17x3444, o17x3546])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0115 : Tree := (.leaf [o17x3546,o17x3733])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0116 : Tree := (.leaf [o17x3731,o17x3730])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0117 : Tree := (.leaf [o17x3444,o17x3546])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0118 : Tree := (.split [o17x3272, o17x3292, o17x3202,
    o17x3389, o17x3735, o17x3376] q17x4f3Part0114 q17x4f3Part0115 q17x4f3Part0116
    q17x4f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0119 : Tree := (.leaf [o17x3272, o17x3389])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0120 : Tree := (.leaf [o17x3272,o17x3750,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0121 : Tree := (.leaf [o17x3389,o17x3392,o17x3464])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0122 : Tree := (.leaf [o17x3272,o17x3389])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0123 : Tree := (.split [o17x3292, o17x3202, o17x3287,
    o17x3500, o17x3244, o17x3735, o17x3376, o17x3731,
   o17x3730] q17x4f3Part0119 q17x4f3Part0120 q17x4f3Part0121 q17x4f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0124 : Tree := (.leaf [o17x3381,
   o17x3392, o17x3751])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0125 : Tree := (.leaf [o17x3292,o17x3287,o17x3392])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0126 : Tree := (.leaf [o17x3381,o17x3752,o17x3562,o17x3392])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0127 : Tree := (.leaf [o17x3381,o17x3562,o17x3392])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0128 : Tree := (.split [o17x3202, o17x3500, o17x3389,
    o17x3735, o17x3464, o17x3510, o17x3731] q17x4f3Part0124 q17x4f3Part0125 q17x4f3Part0126
    q17x4f3Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0129 : Tree := (.leaf [o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0130 : Tree := (.leaf [o17x3735,o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0131 : Tree := (.leaf [o17x3480,o17x3753,o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0132 : Tree := (.leaf [o17x3525,o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0133 : Tree := (.split
    [o17x3381,o17x3202,o17x3389,o17x3562,o17x3731,o17x3751] q17x4f3Part0129 q17x4f3Part0130
    q17x4f3Part0131 q17x4f3Part0132)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0134 : Tree := (.split [o17x3488, o17x3285, o17x3349,
    o17x3490, o17x3491, o17x3264, o17x3724,
   o17x3722, o17x3748, o17x3476, o17x3723, o17x3734, o17x3348, o17x3497, o17x3737, o17x3254,
   o17x3749] q17x4f3Part0118 q17x4f3Part0123 q17x4f3Part0128 q17x4f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0135 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0136 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0137 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0138 : Tree := (.leaf [o17x3464])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0139 : Tree := (.split [o17x3292, o17x3349, o17x3392,
    o17x3376, o17x3298,
   o17x3476, o17x3734] q17x4f3Part0135 q17x4f3Part0136 q17x4f3Part0137 q17x4f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0142 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0143 : Tree := (.leaf [o17x3464])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0144 : Tree := (.split [o17x3272,o17x3189,o17x3392,o17x3248]
    q17x4f3Part0140 q17x4f3Part0141 q17x4f3Part0142 q17x4f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0145 : Tree := (.leaf [o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0146 : Tree := (.leaf [o17x3219,o17x3189])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0148 : Tree := (.leaf [o17x3476])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0149 : Tree := (.split [o17x3272,o17x3392,o17x3464]
    q17x4f3Part0145 q17x4f3Part0146 q17x4f3Part0147 q17x4f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0150 : Tree := (.leaf [o17x3292,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0151 : Tree := (.leaf [o17x3272,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0152 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0153 : Tree := (.leaf [o17x3381])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0154 : Tree := (.split
    [o17x3349,o17x3392,o17x3464,o17x3476,o17x3734] q17x4f3Part0150 q17x4f3Part0151
    q17x4f3Part0152 q17x4f3Part0153)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0155 : Tree := (.split [o17x3488, o17x3451, o17x3202,
    o17x3752, o17x3287, o17x3500, o17x3729, o17x3244,
   o17x3350, o17x3735, o17x3454, o17x3296, o17x3722, o17x3731, o17x3750, o17x3305, o17x3497,
   o17x3730, o17x3254, o17x3749] q17x4f3Part0139 q17x4f3Part0144 q17x4f3Part0149
    q17x4f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0157 : Tree := (.leaf [o17x3202,o17x3730])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0158 : Tree := (.leaf [o17x3754])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0159 : Tree := (.leaf [o17x3754])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0160 : Tree := (.split [o17x3752, o17x3349, o17x3562,
    o17x3476, o17x3348] q17x4f3Part0156 q17x4f3Part0157 q17x4f3Part0158 q17x4f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0161 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0162 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0163 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0164 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0165 : Tree := (.split [o17x3272,o17x3752,o17x3287]
    q17x4f3Part0161 q17x4f3Part0162 q17x4f3Part0163 q17x4f3Part0164)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0166 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0171 : Tree := (.split [o17x3378,o17x3379,o17x3420,o17x3476]
    q17x4f3Part0167 q17x4f3Part0168 q17x4f3Part0169 q17x4f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0172 : Tree := (.split [o17x3488, o17x3381, o17x3451,
    o17x3384, o17x3244, o17x3389, o17x3491, o17x3454,
   o17x3392, o17x3296, o17x3394, o17x3464, o17x3731, o17x3497, o17x3479, o17x3460, o17x3749,
   o17x3408] q17x4f3Part0160 q17x4f3Part0165 q17x4f3Part0166 q17x4f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0173 : Tree := (.leaf [o17x3751])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0174 : Tree := (.leaf [o17x3420,o17x3392,o17x3479,o17x3460])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0175 : Tree := (.leaf [o17x3420,o17x3392,o17x3479,o17x3460])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0176 : Tree := (.leaf [o17x3420,o17x3392,o17x3479])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0177 : Tree := (.split [o17x3488, o17x3525, o17x3510]
    q17x4f3Part0173 q17x4f3Part0174 q17x4f3Part0175 q17x4f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0178 : Tree := (.leaf [o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0180 : Tree := (.leaf [o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0181 : Tree := (.leaf [o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0182 : Tree := (.split
    [o17x3488,o17x3480,o17x3420,o17x3392,o17x3510,o17x3479,o17x3460] q17x4f3Part0178
    q17x4f3Part0179 q17x4f3Part0180 q17x4f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0187 : Tree := (.split
    [o17x3378,o17x3379,o17x3420,o17x3392,o17x3510,o17x3479,o17x3460] q17x4f3Part0183
    q17x4f3Part0184 q17x4f3Part0185 q17x4f3Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0189 : Tree := (.leaf [o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0192 : Tree := (.split
    [o17x3488,o17x3525,o17x3420,o17x3392,o17x3479,o17x3460] q17x4f3Part0188 q17x4f3Part0189
    q17x4f3Part0190 q17x4f3Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0193 : Tree := (.split [o17x3368, o17x3381, o17x3451,
    o17x3387, o17x3349, o17x3350, o17x3389, o17x3562,
   o17x3491, o17x3454, o17x3394, o17x3731, o17x3575, o17x3476, o17x3755, o17x3404, o17x3348,
   o17x3537, o17x3505, o17x3406, o17x3462] q17x4f3Part0177 q17x4f3Part0182 q17x4f3Part0187
    q17x4f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0194 : Tree := (.split [o17x3269, o17x3273, o17x3738,
    o17x3258, o17x3501, o17x3371, o17x3474, o17x3414,
   o17x3489, o17x3509, o17x3278, o17x3417, o17x3739, o17x3372, o17x3358, o17x3563, o17x3492,
   o17x3466, o17x3493, o17x3725, o17x3395, o17x3456, o17x3740, o17x3494, o17x3495, o17x3741,
   o17x3424, o17x3399, o17x3742, o17x3743, o17x3465, o17x3744, o17x3745, o17x3571, o17x3746,
   o17x3747] q17x4f3Part0134 q17x4f3Part0155 q17x4f3Part0172 q17x4f3Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0195 : Tree := (.leaf [o17x3539, o17x3198, o17x3766])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0196 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0197 : Tree := (.leaf [o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0198 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0199 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0200 : Tree := (.split [o17x3201,o17x3438,o17x3727]
    q17x4f3Part0196 q17x4f3Part0197 q17x4f3Part0198 q17x4f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0201 : Tree := (.leaf [o17x3539,o17x3766,o17x3727])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0202 : Tree := (.leaf [o17x3539,o17x3766,o17x3235])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0203 : Tree := (.split [o17x3375, o17x3525, o17x3290,
    o17x3291, o17x3562, o17x3360, o17x3578, o17x3444,
   o17x3486, o17x3376, o17x3582, o17x3259, o17x3394, o17x3764, o17x3546, o17x3398, o17x3723,
   o17x3765, o17x3503, o17x3706] q17x4f3Part0195 q17x4f3Part0200 q17x4f3Part0201
    q17x4f3Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0204 : Tree := (.leaf [o17x3375, o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0205 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0206 : Tree := (.leaf [o17x3286,o17x3735])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0207 : Tree := (.leaf [o17x3525,o17x3398])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0208 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0209 : Tree := (.split [o17x3272, o17x3501, o17x3202,
    o17x3562, o17x3492, o17x3444, o17x3259, o17x3303,
   o17x3465] q17x4f3Part0205 q17x4f3Part0206 q17x4f3Part0207 q17x4f3Part0208)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0210 : Tree := (.leaf [o17x3768, o17x3202, o17x3259,
    o17x3303])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0211 : Tree := (.leaf [o17x3202,o17x3444,o17x3303])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0212 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0213 : Tree := (.leaf [o17x3145])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0214 : Tree := (.split [o17x3525, o17x3738, o17x3480,
    o17x3501, o17x3753, o17x3562, o17x3519, o17x3398,
   o17x3571, o17x3706] q17x4f3Part0210 q17x4f3Part0211 q17x4f3Part0212 q17x4f3Part0213)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0215 : Tree := (.leaf
    [o17x3539,o17x3525,o17x3768,o17x3753,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0216 : Tree := (.split [o17x3269, o17x3273, o17x3509,
    o17x3563, o17x3724, o17x3486, o17x3394, o17x3467,
   o17x3726, o17x3722, o17x3732, o17x3546, o17x3767, o17x3476, o17x3723, o17x3742, o17x3348,
   o17x3743, o17x3751, o17x3727, o17x3487, o17x3359] q17x4f3Part0204 q17x4f3Part0209
    q17x4f3Part0214 q17x4f3Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0217 : Tree := (.leaf [o17x3145, o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0218 : Tree := (.leaf [o17x3145,o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0219 : Tree := (.leaf [o17x3145,o17x3387,o17x3447,o17x3434])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0220 : Tree := (.leaf [o17x3145,o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0221 : Tree := (.split [o17x3269, o17x3273, o17x3525,
    o17x3480, o17x3412, o17x3451, o17x3509, o17x3390,
   o17x3562, o17x3486, o17x3394, o17x3467, o17x3545, o17x3519, o17x3397, o17x3398, o17x3769,
   o17x3535, o17x3465, o17x3727, o17x3571, o17x3487, o17x3503, o17x3706, o17x3433] q17x4f3Part0217
    q17x4f3Part0218 q17x4f3Part0219 q17x4f3Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0222 : Tree := (.leaf [o17x3269, o17x3145, o17x3539,
    o17x3525, o17x3415, o17x3766, o17x3444, o17x3486,
   o17x3527, o17x3546, o17x3770, o17x3727])
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0223 : Tree := (.split [o17x3488, o17x3301, o17x3381,
    o17x3285, o17x3371, o17x3293, o17x3382, o17x3739,
   o17x3756, o17x3349, o17x3757, o17x3758, o17x3491, o17x3264, o17x3725, o17x3464, o17x3494,
   o17x3423, o17x3575, o17x3561, o17x3569, o17x3276, o17x3234, o17x3759, o17x3496, o17x3537,
   o17x3760, o17x3761, o17x3356, o17x3369, o17x3762, o17x3763, o17x3370, o17x3579, o17x3468]
    q17x4f3Part0203 q17x4f3Part0216 q17x4f3Part0221 q17x4f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q17x4f3Part0224 : Tree := (.split [] q17x4f3Part0044 q17x4f3Part0113
    q17x4f3Part0194 q17x4f3Part0223)

/-- Generated certificate tree. -/
noncomputable def q17x4f3 : Tree := q17x4f3Part0224
theorem okq17x4f3 : (covered 17 dirs17 (2, 1, 4) (0, -1, 0) (1, 0, 1) q17x4f3 |||
  (sunMask% [
      "8z236/8d1200000000681z11/5000020000001088z15/23z10/580100012z13/2c7004z12/2210",
      "00022z15/200000002000040000010c00000048000000001000000001z29/880000002z321/903",
      "z11/4040000001z11/21z28/2z1582/8z107/1z227/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
