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


/-- Subdivision tree `q17x4f2` for the tripleq17x4face2 case. -/
noncomputable def q17x4f2_part_0000 : Tree := (.leaf [o17x3142, o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0001 : Tree := (.leaf [o17x3150,o17x3112,o17x3090])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0002 : Tree := (.leaf [o17x3150,o17x3142])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0003 : Tree := (.leaf [o17x3150,o17x3142,o17x3605])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0004 : Tree := (.split [o17x3237, o17x3154, o17x3604,
    o17x3078] q17x4f2_part_0000 q17x4f2_part_0001 q17x4f2_part_0002 q17x4f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0005 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0006 : Tree := (.leaf [o17x3063,o17x3144])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0007 : Tree := (.leaf [o17x3436,o17x3232])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0008 : Tree := (.leaf [o17x3436,o17x3266])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0009 : Tree := (.split
    [o17x3150,o17x3146,o17x3186,o17x3069,o17x3113,o17x3158,o17x3606] q17x4f2_part_0005
    q17x4f2_part_0006 q17x4f2_part_0007 q17x4f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0011 : Tree := (.leaf [o17x3186,o17x3113,o17x3158])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0012 : Tree := (.leaf [o17x3186,o17x3217])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0013 : Tree := (.leaf [o17x3142,o17x3605])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0014 : Tree := (.split
    [o17x3150,o17x3436,o17x3146,o17x3266,o17x3584] q17x4f2_part_0010 q17x4f2_part_0011
    q17x4f2_part_0012 q17x4f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0015 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0019 : Tree := (.split
    [o17x3150,o17x3436,o17x3142,o17x3540,o17x3266,o17x3605] q17x4f2_part_0015 q17x4f2_part_0016
    q17x4f2_part_0017 q17x4f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0020 : Tree := (.split [o17x3104, o17x3065, o17x3066,
    o17x3105, o17x3137,
    o17x3138, o17x3106, o17x3223, o17x3181, o17x3602, o17x3110, o17x3070, o17x3114, o17x3183,
    o17x3205, o17x3139, o17x3118, o17x3603, o17x3076, o17x3120, o17x3079, o17x3122, o17x3080,
    o17x3188, o17x3123, o17x3141, o17x3126, o17x3128, o17x3228, o17x3129, o17x3132, o17x3133]
    q17x4f2_part_0004 q17x4f2_part_0009 q17x4f2_part_0014 q17x4f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0021 : Tree := (.leaf [o17x3063, o17x3105, o17x3116,
    o17x3215,
   o17x3133])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0022 : Tree := (.leaf [o17x3063,o17x3218,o17x3172,o17x3216])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0023 : Tree := (.leaf [o17x3436,o17x3215,o17x3610])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0024 : Tree := (.leaf [o17x3436,o17x3611,o17x3133])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0025 : Tree := (.split [o17x3602, o17x3139, o17x3073,
    o17x3119, o17x3122, o17x3321, o17x3211, o17x3609,
   o17x3088, o17x3125, o17x3128, o17x3129] q17x4f2_part_0021 q17x4f2_part_0022 q17x4f2_part_0023
    q17x4f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0026 : Tree := (.leaf [o17x3172])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0027 : Tree := (.leaf [o17x3172,o17x3132])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0028 : Tree := (.leaf [o17x3172,o17x3328])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0029 : Tree := (.leaf [o17x3436,o17x3128])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0030 : Tree := (.split
    [o17x3063,o17x3222,o17x3218,o17x3122,o17x3211] q17x4f2_part_0026 q17x4f2_part_0027
    q17x4f2_part_0028 q17x4f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0031 : Tree := (.leaf [o17x3138,o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0032 : Tree := (.leaf [o17x3218,o17x3122,o17x3328])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0033 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0034 : Tree := (.leaf [o17x3138,o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0035 : Tree := (.split
    [o17x3436,o17x3222,o17x3331,o17x3164,o17x3612,o17x3610] q17x4f2_part_0031 q17x4f2_part_0032
    q17x4f2_part_0033 q17x4f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0036 : Tree := (.leaf [o17x3611,
   o17x3584])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0037 : Tree := (.leaf [o17x3610])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0038 : Tree := (.leaf [o17x3584])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0039 : Tree := (.leaf [o17x3611,o17x3584])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0040 : Tree := (.split [o17x3436, o17x3138, o17x3223,
    o17x3602, o17x3603, o17x3122, o17x3129] q17x4f2_part_0036 q17x4f2_part_0037 q17x4f2_part_0038
    q17x4f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0041 : Tree := (.split [o17x3150, o17x3104, o17x3066,
    o17x3146, o17x3186, o17x3137, o17x3106, o17x3181,
   o17x3113, o17x3114, o17x3320, o17x3183, o17x3205, o17x3158, o17x3118, o17x3079, o17x3080,
   o17x3326, o17x3188, o17x3123, o17x3217, o17x3606, o17x3607, o17x3608, o17x3253, o17x3220]
    q17x4f2_part_0025 q17x4f2_part_0030 q17x4f2_part_0035 q17x4f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0042 : Tree := (.leaf [o17x3611,
   o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0043 : Tree := (.leaf [o17x3624])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0044 : Tree := (.leaf [o17x3624,o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0045 : Tree := (.leaf [o17x3624,o17x3611,o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0046 : Tree := (.split [o17x3104, o17x3137, o17x3106,
    o17x3223, o17x3139,
   o17x3079, o17x3122, o17x3080, o17x3326, o17x3584, o17x3228, o17x3129] q17x4f2_part_0042
    q17x4f2_part_0043 q17x4f2_part_0044 q17x4f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0047 : Tree := (.leaf [o17x3222, o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0048 : Tree := (.leaf [o17x3222,o17x3469,o17x3610])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0049 : Tree := (.leaf [o17x3222,o17x3469,o17x3624,o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0050 : Tree := (.leaf [o17x3222,o17x3469,o17x3624,o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0051 : Tree := (.split [o17x3104, o17x3137, o17x3106,
    o17x3625, o17x3158, o17x3079, o17x3326, o17x3626,
   o17x3228, o17x3612] q17x4f2_part_0047 q17x4f2_part_0048 q17x4f2_part_0049 q17x4f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0052 : Tree := (.leaf [o17x3104, o17x3137, o17x3106,
    o17x3139, o17x3326])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0053 : Tree := (.leaf
    [o17x3104,o17x3137,o17x3106,o17x3158,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0054 : Tree := (.leaf [o17x3137,o17x3090,o17x3631])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0055 : Tree := (.leaf [o17x3106,o17x3419,o17x3129,o17x3631])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0056 : Tree := (.split [o17x3469, o17x3625, o17x3624,
    o17x3627, o17x3584, o17x3623, o17x3612, o17x3405,
   o17x3628, o17x3629, o17x3630] q17x4f2_part_0052 q17x4f2_part_0053 q17x4f2_part_0054
    q17x4f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0057 : Tree := (.leaf [o17x3611, o17x3632, o17x3079,
    o17x3080])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0058 : Tree := (.leaf
    [o17x3469,o17x3137,o17x3625,o17x3079,o17x3228])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0059 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0060 : Tree := (.leaf [o17x3440,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0061 : Tree := (.split [o17x3104, o17x3106, o17x3223,
    o17x3624, o17x3139, o17x3627, o17x3122, o17x3326,
   o17x3584, o17x3623, o17x3129, o17x3612] q17x4f2_part_0057 q17x4f2_part_0058 q17x4f2_part_0059
    q17x4f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0062 : Tree := (.split [o17x3150, o17x3436, o17x3613,
    o17x3146, o17x3186, o17x3138, o17x3181, o17x3602,
   o17x3614, o17x3320, o17x3183, o17x3118, o17x3615, o17x3616, o17x3331, o17x3188, o17x3445,
   o17x3217, o17x3606, o17x3128, o17x3617, o17x3618, o17x3608, o17x3253, o17x3619, o17x3620,
   o17x3621, o17x3306, o17x3622] q17x4f2_part_0046 q17x4f2_part_0051 q17x4f2_part_0056
    q17x4f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0063 : Tree := (.leaf [o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0064 : Tree := (.leaf [o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0067 : Tree := (.split [o17x3150, o17x3142, o17x3181,
    o17x3183, o17x3266, o17x3074, o17x3080, o17x3605, o17x3188] q17x4f2_part_0063 q17x4f2_part_0064
    q17x4f2_part_0065 q17x4f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0068 : Tree := (.leaf [o17x3142, o17x3137, o17x3266])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0069 : Tree := (.leaf [o17x3137,o17x3266,o17x3608,o17x3306])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0070 : Tree := (.leaf [o17x3137,o17x3266,o17x3608,o17x3306])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0071 : Tree := (.leaf [o17x3142,o17x3266,o17x3074,o17x3306])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0072 : Tree := (.split [o17x3150, o17x3146, o17x3181,
    o17x3320, o17x3183, o17x3079, o17x3080, o17x3605,
   o17x3188, o17x3639] q17x4f2_part_0068 q17x4f2_part_0069 q17x4f2_part_0070 q17x4f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0073 : Tree := (.leaf [o17x3266, o17x3074, o17x3080,
   o17x3188])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0074 : Tree := (.leaf
    [o17x3146,o17x3624,o17x3080,o17x3188,o17x3306])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0075 : Tree := (.leaf [o17x3624,o17x3188,o17x3612])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0076 : Tree := (.leaf [o17x3624,o17x3640])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0077 : Tree := (.split [o17x3150, o17x3142, o17x3320,
    o17x3627, o17x3605] q17x4f2_part_0073 q17x4f2_part_0074 q17x4f2_part_0075 q17x4f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0078 : Tree := (.leaf [o17x3150, o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0079 : Tree := (.leaf [o17x3150,o17x3181,o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0080 : Tree := (.leaf [o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0081 : Tree := (.leaf [o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0082 : Tree := (.split [o17x3641, o17x3154, o17x3105,
    o17x3481, o17x3557, o17x3320, o17x3266, o17x3074,
   o17x3543, o17x3080, o17x3605, o17x3631, o17x3434] q17x4f2_part_0078 q17x4f2_part_0079
    q17x4f2_part_0080 q17x4f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0083 : Tree := (.split [o17x3104, o17x3436, o17x3138,
    o17x3106, o17x3223, o17x3280, o17x3540, o17x3602,
   o17x3614, o17x3205, o17x3139, o17x3118, o17x3611, o17x3632, o17x3616, o17x3603, o17x3120,
   o17x3604, o17x3634, o17x3122, o17x3326, o17x3445, o17x3635, o17x3636, o17x3606, o17x3584,
   o17x3547, o17x3128, o17x3623, o17x3618, o17x3129, o17x3253, o17x3637, o17x3638] q17x4f2_part_0067
    q17x4f2_part_0072 q17x4f2_part_0077 q17x4f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0084 : Tree := (.split [o17x3103, o17x3067, o17x3108,
    o17x3589, o17x3111, o17x3115, o17x3590,
    o17x3117, o17x3262, o17x3140, o17x3591, o17x3592, o17x3593, o17x3087, o17x3338, o17x3594,
    o17x3127, o17x3595, o17x3596, o17x3597, o17x3134, o17x3598, o17x3599, o17x3600, o17x3601,
    o17x3135, o17x3101, o17x3180] q17x4f2_part_0020 q17x4f2_part_0041 q17x4f2_part_0062
    q17x4f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0085 : Tree := (.leaf [o17x3327, o17x3132])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0086 : Tree := (.leaf [o17x3329,o17x3327])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0087 : Tree := (.leaf [o17x3329])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0088 : Tree := (.leaf [o17x3327])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0089 : Tree := (.split [o17x3219, o17x3106,
   o17x3118, o17x3079, o17x3326, o17x3211, o17x3606, o17x3607] q17x4f2_part_0085 q17x4f2_part_0086
    q17x4f2_part_0087 q17x4f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0090 : Tree := (.leaf [o17x3079])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0091 : Tree := (.leaf [o17x3154])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0092 : Tree := (.leaf [o17x3469,o17x3216])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0093 : Tree := (.leaf [o17x3469,o17x3216])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0094 : Tree := (.split [o17x3219, o17x3334, o17x3238,
    o17x3070, o17x3331, o17x3329, o17x3268, o17x3324] q17x4f2_part_0090 q17x4f2_part_0091
    q17x4f2_part_0092 q17x4f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0099 : Tree := (.split
    [o17x3219,o17x3334,o17x3469,o17x3437,o17x3238,o17x3653,o17x3331,o17x3329] q17x4f2_part_0095
    q17x4f2_part_0096 q17x4f2_part_0097 q17x4f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0100 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0101 : Tree := (.leaf [o17x3219,o17x3469,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0102 : Tree := (.leaf [o17x3219,o17x3469,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0103 : Tree := (.leaf [o17x3469,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0104 : Tree := (.split [o17x3106, o17x3331, o17x3606,
    o17x3268, o17x3607, o17x3324, o17x3630, o17x3601] q17x4f2_part_0100 q17x4f2_part_0101
    q17x4f2_part_0102 q17x4f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0105 : Tree := (.split [o17x3104, o17x3222,
   o17x3066, o17x3146, o17x3186, o17x3137, o17x3067, o17x3108, o17x3111, o17x3113, o17x3114,
   o17x3183, o17x3205, o17x3330, o17x3117, o17x3207, o17x3188, o17x3321, o17x3123, o17x3652,
   o17x3089, o17x3214, o17x3167, o17x3253, o17x3610, o17x3135] q17x4f2_part_0089 q17x4f2_part_0094
    q17x4f2_part_0099 q17x4f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0106 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0109 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0110 : Tree := (.split [o17x3154] q17x4f2_part_0106
    q17x4f2_part_0107 q17x4f2_part_0108 q17x4f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0115 : Tree := (.split [o17x3340] q17x4f2_part_0111
    q17x4f2_part_0112 q17x4f2_part_0113 q17x4f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0118 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0119 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0120 : Tree := (.split [o17x3340] q17x4f2_part_0116
    q17x4f2_part_0117 q17x4f2_part_0118 q17x4f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0121 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0122 : Tree := (.leaf [o17x3340])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0123 : Tree := (.leaf [o17x3655])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0124 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0125 : Tree := (.split [] q17x4f2_part_0121 q17x4f2_part_0122
    q17x4f2_part_0123 q17x4f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0126 : Tree := (.split [o17x3219, o17x3104, o17x3334,
    o17x3469, o17x3437, o17x3186, o17x3238, o17x3108,
   o17x3653, o17x3114, o17x3330, o17x3117, o17x3331, o17x3329, o17x3321, o17x3268] q17x4f2_part_0110
    q17x4f2_part_0115 q17x4f2_part_0120 q17x4f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0127 : Tree := (.leaf [o17x3437, o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0128 : Tree := (.leaf [o17x3437,o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0129 : Tree := (.leaf [o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0130 : Tree := (.leaf [o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0131 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0133 : Tree := (.split [o17x3437,o17x3662] q17x4f2_part_0129
    q17x4f2_part_0130 q17x4f2_part_0131 q17x4f2_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0135 : Tree := (.leaf [o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0138 : Tree := (.split [o17x3453,o17x3614,o17x3591]
    q17x4f2_part_0134 q17x4f2_part_0135 q17x4f2_part_0136 q17x4f2_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0139 : Tree := (.split [o17x3219, o17x3613, o17x3334,
    o17x3633, o17x3469, o17x3186, o17x3413, o17x3653,
   o17x3511, o17x3113, o17x3114, o17x3330, o17x3656, o17x3657, o17x3225, o17x3658, o17x3659,
   o17x3092, o17x3660, o17x3268, o17x3661] q17x4f2_part_0127 q17x4f2_part_0128 q17x4f2_part_0133
    q17x4f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0140 : Tree := (.leaf [o17x3436, o17x3138, o17x3089,
    o17x3610])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0141 : Tree := (.leaf [o17x3219,o17x3089,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0142 : Tree := (.leaf
    [o17x3436,o17x3413,o17x3457,o17x3623,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0143 : Tree := (.leaf
    [o17x3436,o17x3138,o17x3457,o17x3089,o17x3623])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0144 : Tree := (.split [o17x3104, o17x3222, o17x3146,
    o17x3106, o17x3108,
   o17x3602, o17x3111, o17x3113, o17x3342, o17x3205, o17x3207, o17x3321, o17x3253, o17x3601]
    q17x4f2_part_0140 q17x4f2_part_0141 q17x4f2_part_0142 q17x4f2_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0147 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0148 : Tree := (.leaf [o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0149 : Tree := (.split
    [o17x3219,o17x3104,o17x3334,o17x3108,o17x3413,o17x3653,o17x3321,o17x3123] q17x4f2_part_0145
    q17x4f2_part_0146 q17x4f2_part_0147 q17x4f2_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0150 : Tree := (.leaf [o17x3219, o17x3205,
   o17x3617, o17x3629])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0151 : Tree := (.leaf [o17x3219,o17x3511,o17x3205])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0152 : Tree := (.leaf [o17x3219,o17x3511,o17x3617,o17x3601])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0153 : Tree := (.leaf [o17x3452,o17x3667,o17x3617,o17x3601])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0154 : Tree := (.split [o17x3378, o17x3334, o17x3633,
    o17x3413, o17x3653, o17x3113, o17x3342, o17x3665,
   o17x3542, o17x3657, o17x3658, o17x3652, o17x3093, o17x3666] q17x4f2_part_0150 q17x4f2_part_0151
    q17x4f2_part_0152 q17x4f2_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0155 : Tree := (.leaf [o17x3104, o17x3205,
   o17x3118, o17x3445, o17x3652, o17x3253])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0156 : Tree := (.leaf [o17x3222,o17x3205,o17x3652])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0157 : Tree := (.leaf [o17x3378,o17x3452])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0158 : Tree := (.leaf
    [o17x3378,o17x3108,o17x3118,o17x3445,o17x3253])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0159 : Tree := (.split [o17x3436, o17x3633, o17x3413,
    o17x3653, o17x3342, o17x3656, o17x3657, o17x3668,
   o17x3457, o17x3666, o17x3617, o17x3629, o17x3601, o17x3654] q17x4f2_part_0155 q17x4f2_part_0156
    q17x4f2_part_0157 q17x4f2_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0160 : Tree := (.split [o17x3613, o17x3066, o17x3469,
    o17x3186, o17x3137, o17x3614, o17x3183, o17x3590,
   o17x3330, o17x3117, o17x3663, o17x3591, o17x3331, o17x3188, o17x3606, o17x3214, o17x3268,
   o17x3664, o17x3620, o17x3630] q17x4f2_part_0144 q17x4f2_part_0149 q17x4f2_part_0154
    q17x4f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0161 : Tree := (.split [o17x3150, o17x3153, o17x3281,
    o17x3325, o17x3625, o17x3343, o17x3182, o17x3156,
   o17x3320, o17x3158, o17x3277, o17x3615, o17x3642, o17x3265, o17x3080, o17x3161, o17x3643,
   o17x3322, o17x3626, o17x3644, o17x3217, o17x3091, o17x3645, o17x3199, o17x3323, o17x3227,
   o17x3328, o17x3608, o17x3612, o17x3646, o17x3095, o17x3619, o17x3647, o17x3306, o17x3648,
   o17x3221, o17x3599, o17x3649, o17x3622, o17x3650, o17x3651] q17x4f2_part_0105 q17x4f2_part_0126
    q17x4f2_part_0139 q17x4f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0162 : Tree := (.leaf [o17x3111, o17x3592, o17x3080,
    o17x3584, o17x3268, o17x3252])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0163 : Tree := (.leaf
    [o17x3592,o17x3080,o17x3268,o17x3252,o17x3095])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0164 : Tree := (.leaf
    [o17x3678,o17x3515,o17x3080,o17x3428,o17x3268])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0165 : Tree := (.leaf
    [o17x3679,o17x3513,o17x3584,o17x3680,o17x3631])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0166 : Tree := (.split [o17x3625, o17x3452, o17x3589,
    o17x3602, o17x3090, o17x3666, o17x3619, o17x3306] q17x4f2_part_0162 q17x4f2_part_0163
    q17x4f2_part_0164 q17x4f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0167 : Tree := (.leaf [o17x3066, o17x3137, o17x3182])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0168 : Tree := (.leaf [o17x3219,o17x3343,o17x3225])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0169 : Tree := (.leaf [o17x3219,o17x3453])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0170 : Tree := (.leaf [o17x3589])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0171 : Tree := (.split [o17x3334, o17x3452, o17x3511,
    o17x3330, o17x3158, o17x3392, o17x3080, o17x3666,
   o17x3268, o17x3619] q17x4f2_part_0167 q17x4f2_part_0168 q17x4f2_part_0169 q17x4f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0172 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0173 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0174 : Tree := (.split [o17x3436, o17x3325, o17x3320,
    o17x3665, o17x3615, o17x3642, o17x3265,
   o17x3331, o17x3644, o17x3677, o17x3664, o17x3617, o17x3612, o17x3630, o17x3601] q17x4f2_part_0166
    q17x4f2_part_0171 q17x4f2_part_0172 q17x4f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0175 : Tree := (.leaf [o17x3225])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0176 : Tree := (.leaf [o17x3682])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0177 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0178 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0179 : Tree := (.split [o17x3343, o17x3306] q17x4f2_part_0175
    q17x4f2_part_0176 q17x4f2_part_0177 q17x4f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0181 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0182 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0183 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0184 : Tree := (.split [o17x3343,o17x3113,o17x3682]
    q17x4f2_part_0180 q17x4f2_part_0181 q17x4f2_part_0182 q17x4f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0185 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0186 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0187 : Tree := (.split [o17x3219, o17x3334, o17x3453,
    o17x3158, o17x3615, o17x3642, o17x3392, o17x3080,
   o17x3268, o17x3619, o17x3681] q17x4f2_part_0179 q17x4f2_part_0184 q17x4f2_part_0185
    q17x4f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0188 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0189 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0190 : Tree := (.split [o17x3378, o17x3411, o17x3613,
    o17x3633, o17x3469, o17x3186, o17x3156, o17x3413,
   o17x3653, o17x3342, o17x3114, o17x3614, o17x3183, o17x3669, o17x3542, o17x3627, o17x3663,
   o17x3591, o17x3667, o17x3657, o17x3329, o17x3670, o17x3671, o17x3457, o17x3672, o17x3673,
   o17x3674, o17x3623, o17x3405, o17x3646, o17x3448, o17x3449, o17x3221, o17x3649, o17x3675,
   o17x3676] q17x4f2_part_0174 q17x4f2_part_0187 q17x4f2_part_0188 q17x4f2_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0191 : Tree := (.leaf [o17x3438, o17x3108, o17x3111,
    o17x3266,
   o17x3074, o17x3526])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0192 : Tree := (.leaf [o17x3624,o17x3108,o17x3111,o17x3526])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0193 : Tree := (.leaf
    [o17x3438,o17x3624,o17x3526,o17x3673,o17x3577])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0194 : Tree := (.leaf [o17x3375,o17x3624,o17x3266])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0195 : Tree := (.split [o17x3613, o17x3066, o17x3105,
    o17x3223, o17x3481, o17x3702, o17x3068,
   o17x3117, o17x3543, o17x3703, o17x3129] q17x4f2_part_0191 q17x4f2_part_0192 q17x4f2_part_0193
    q17x4f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0196 : Tree := (.leaf [o17x3104, o17x3106, o17x3280,
    o17x3481, o17x3702,
   o17x3108, o17x3111, o17x3129, o17x3637])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0197 : Tree := (.leaf [o17x3104, o17x3106, o17x3325,
    o17x3280, o17x3108, o17x3111, o17x3608, o17x3129,
   o17x3405, o17x3637, o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0198 : Tree := (.leaf
    [o17x3435,o17x3325,o17x3541,o17x3440,o17x3111,o17x3441,o17x3405,o17x3637,o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0199 : Tree := (.leaf [o17x3106, o17x3325, o17x3481,
    o17x3441, o17x3526, o17x3673, o17x3129, o17x3405,
   o17x3637, o17x3577, o17x3538])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0200 : Tree := (.split [o17x3613, o17x3223, o17x3624,
    o17x3181, o17x3616, o17x3087, o17x3217, o17x3703,
   o17x3704, o17x3612, o17x3630] q17x4f2_part_0196 q17x4f2_part_0197 q17x4f2_part_0198
    q17x4f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0201 : Tree := (.leaf [o17x3223, o17x3481, o17x3616,
    o17x3526])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0202 : Tree := (.leaf [o17x3616,o17x3520])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0203 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0204 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0205 : Tree := (.split [o17x3435, o17x3613, o17x3450,
    o17x3438, o17x3325, o17x3624, o17x3440, o17x3470,
   o17x3441, o17x3612, o17x3538] q17x4f2_part_0201 q17x4f2_part_0202 q17x4f2_part_0203
    q17x4f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0206 : Tree := (.leaf [o17x3064, o17x3066, o17x3266,
   o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0207 : Tree := (.leaf [o17x3613,o17x3117])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0208 : Tree := (.leaf [o17x3435,o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0209 : Tree := (.leaf [o17x3435,o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0210 : Tree := (.split [o17x3375, o17x3105, o17x3223,
    o17x3624, o17x3702, o17x3441, o17x3705, o17x3703,
   o17x3704, o17x3400, o17x3577, o17x3538, o17x3706] q17x4f2_part_0206 q17x4f2_part_0207
    q17x4f2_part_0208 q17x4f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0211 : Tree := (.split [o17x3103, o17x3641,
   o17x3695, o17x3143, o17x3138, o17x3540, o17x3589, o17x3602, o17x3614, o17x3679, o17x3262,
   o17x3140, o17x3632, o17x3419, o17x3120, o17x3604, o17x3634, o17x3475, o17x3592, o17x3696,
   o17x3122, o17x3605, o17x3445, o17x3697, o17x3517, o17x3635, o17x3698, o17x3640, o17x3699,
   o17x3127, o17x3631, o17x3700, o17x3701, o17x3230, o17x3599, o17x3600, o17x3601, o17x3100,
   o17x3101] q17x4f2_part_0195 q17x4f2_part_0200 q17x4f2_part_0205 q17x4f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0212 : Tree := (.leaf [o17x3150, o17x3106, o17x3223,
    o17x3139, o17x3517, o17x3129])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0213 : Tree := (.leaf [o17x3435,o17x3450,o17x3663])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0214 : Tree := (.leaf [o17x3435,o17x3450,o17x3663,o17x3517])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0215 : Tree := (.leaf [o17x3435,o17x3450,o17x3517,o17x3640])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0216 : Tree := (.split [o17x3103, o17x3341, o17x3186,
    o17x3138, o17x3067, o17x3111, o17x3679, o17x3118, o17x3616,
   o17x3603, o17x3634, o17x3122, o17x3697, o17x3338, o17x3550, o17x3127, o17x3230, o17x3538,
   o17x3100, o17x3101] q17x4f2_part_0212 q17x4f2_part_0213 q17x4f2_part_0214 q17x4f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0217 : Tree := (.leaf [o17x3146, o17x3625, o17x3616,
   o17x3127, o17x3129, o17x3621, o17x3101])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0218 : Tree := (.leaf
    [o17x3625,o17x3653,o17x3616,o17x3657,o17x3127,o17x3621,o17x3101,o17x3676])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0219 : Tree := (.leaf
    [o17x3625,o17x3452,o17x3653,o17x3657,o17x3230,o17x3649,o17x3676])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0220 : Tree := (.leaf [o17x3435,o17x3450,o17x3517])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0221 : Tree := (.split [o17x3378, o17x3150, o17x3469,
    o17x3186, o17x3138, o17x3156, o17x3111, o17x3118,
   o17x3663, o17x3642, o17x3644, o17x3677, o17x3629] q17x4f2_part_0217 q17x4f2_part_0218
    q17x4f2_part_0219 q17x4f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0224 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0225 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0226 : Tree := (.split [o17x3435, o17x3378, o17x3411,
    o17x3450, o17x3114, o17x3644, o17x3517, o17x3230,
   o17x3649] q17x4f2_part_0222 q17x4f2_part_0223 q17x4f2_part_0224 q17x4f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0227 : Tree := (.leaf [o17x3341, o17x3695, o17x3616,
    o17x3663,
   o17x3640])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0228 : Tree := (.leaf [o17x3411,o17x3111,o17x3616,o17x3663])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0229 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0230 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0231 : Tree := (.split [o17x3435, o17x3103, o17x3450,
    o17x3143, o17x3470, o17x3441, o17x3679, o17x3697,
   o17x3517, o17x3520, o17x3230, o17x3538] q17x4f2_part_0227 q17x4f2_part_0228 q17x4f2_part_0229
    q17x4f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0232 : Tree := (.split [o17x3231, o17x3613, o17x3633,
    o17x3325, o17x3540, o17x3624, o17x3473, o17x3181,
   o17x3589, o17x3602, o17x3440, o17x3112, o17x3342, o17x3614, o17x3183, o17x3277, o17x3542,
   o17x3707, o17x3708, o17x3072, o17x3419, o17x3604, o17x3591, o17x3331, o17x3445, o17x3709,
   o17x3635, o17x3606, o17x3214, o17x3673, o17x3612, o17x3405, o17x3596, o17x3628, o17x3680,
   o17x3620, o17x3631, o17x3630, o17x3175, o17x3710, o17x3598, o17x3600, o17x3601] q17x4f2_part_0216
    q17x4f2_part_0221 q17x4f2_part_0226 q17x4f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0233 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0234 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0235 : Tree := (.split [o17x3436, o17x3320, o17x3669,
    o17x3627, o17x3513, o17x3119, o17x3683, o17x3684,
   o17x3141, o17x3685, o17x3593, o17x3686, o17x3687, o17x3688, o17x3689, o17x3690, o17x3584,
   o17x3547, o17x3691, o17x3692, o17x3664, o17x3128, o17x3693, o17x3623, o17x3617, o17x3618,
   o17x3646, o17x3558, o17x3220, o17x3638, o17x3694, o17x3622] q17x4f2_part_0211 q17x4f2_part_0232
    q17x4f2_part_0233 q17x4f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x4f2_part_0236 : Tree := (.split [] q17x4f2_part_0084 q17x4f2_part_0161
    q17x4f2_part_0190 q17x4f2_part_0235)

/-- Generated certificate tree. -/
noncomputable def q17x4f2 : Tree := q17x4f2_part_0236
theorem okq17x4f2 : (covered 17 dirs17 (2, 1, 4) (0, 1, 0) (1, 0, 1) q17x4f2 |||
  (sunMask% [
      "8z81/2z159/201z10/4z58/204088000081z19/8z49/2z450/8z55/c4z12/d85000212c8z38/42",
      "2z13/8z12/2z117/2z100/128000000000140008z245/880000400000019502080348z158/6000",
      "2z11/1z61/24z30/80000004z192/89z11/2400000001z12/e08z20/8081z14/288z10/2000000",
      "004z45/440042000cz44/30az12/8000004z41/1z114/2z32/2z171/2z14/200000000cz13/1z1",
      "2/4z63/cz11/1z142/1220000008000004z86/1z13/4z171/203z13/4404cz10/60004z32/8z21",
      "/447z10/4cc00000124z74/4z31/800000000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
