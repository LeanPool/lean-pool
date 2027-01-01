/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x3f3` for the tripleq23x3face3 case. -/
noncomputable def q23x3f3_part_0000 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0001 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0002 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0003 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0004 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0005 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0006 : Tree := (.leaf [o23x3338,o23x3391,o23x3417])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0007 : Tree := (.leaf [o23x3391,o23x3731,o23x3425])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0008 : Tree := (.split [o23x3134, o23x3006, o23x3127,
    o23x2959, o23x3016, o23x3244, o23x2983, o23x3264,
   o23x2989] q23x3f3_part_0004 q23x3f3_part_0005 q23x3f3_part_0006 q23x3f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0009 : Tree := (.leaf [o23x2959])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0010 : Tree := (.leaf [o23x3159,o23x2959,o23x3417])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0011 : Tree := (.leaf [o23x3159,o23x3417,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0012 : Tree := (.leaf [o23x3159,o23x3417,o23x3418])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0013 : Tree := (.split [o23x3098, o23x3134, o23x3438,
    o23x3391, o23x3439, o23x3398, o23x3402, o23x3731,
   o23x3732, o23x3264, o23x2989] q23x3f3_part_0009 q23x3f3_part_0010 q23x3f3_part_0011
    q23x3f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0014 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0015 : Tree := (.leaf
    [o23x3134,o23x3127,o23x2959,o23x3016,o23x2983,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0016 : Tree := (.leaf
    [o23x3134,o23x3348,o23x3418,o23x3732,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0017 : Tree := (.leaf [o23x3733])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0018 : Tree := (.split
    [o23x3438,o23x3391,o23x3439,o23x3398,o23x3402,o23x3366,o23x3731] q23x3f3_part_0014
    q23x3f3_part_0015 q23x3f3_part_0016 q23x3f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0019 : Tree := (.split [o23x3128, o23x3332, o23x3723,
    o23x3390, o23x3105, o23x3107, o23x3457, o23x3422,
   o23x3109, o23x3069, o23x3724, o23x3071, o23x3349, o23x3454, o23x3725, o23x3368, o23x3369,
   o23x3726, o23x3231, o23x2981, o23x3372, o23x3727, o23x3728, o23x3729, o23x3375, o23x3140,
   o23x3047, o23x3447, o23x3730] q23x3f3_part_0003 q23x3f3_part_0008 q23x3f3_part_0013
    q23x3f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0020 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0021 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0022 : Tree := (.leaf [o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0023 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0024 : Tree := (.split [o23x3733, o23x3468, o23x3723,
    o23x3390, o23x3734, o23x3012, o23x3514, o23x3457,
   o23x3724, o23x3735, o23x3736, o23x3737, o23x3738, o23x3739, o23x3158, o23x2983, o23x3502]
    q23x3f3_part_0020 q23x3f3_part_0021 q23x3f3_part_0022 q23x3f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0025 : Tree := (.split [o23x3412, o23x3064, o23x3164,
    o23x3088, o23x3705, o23x3104, o23x3706, o23x3707,
   o23x3009, o23x3708, o23x3709, o23x2962, o23x3416, o23x3345, o23x3710, o23x3124, o23x3711,
   o23x3242, o23x2967, o23x3712, o23x3110, o23x3111, o23x3713, o23x3714, o23x3027, o23x3406,
   o23x3078, o23x3083, o23x3715, o23x3716, o23x3717, o23x3451, o23x3718, o23x3232, o23x3719,
   o23x3720, o23x3234, o23x3721, o23x3722] q23x3f3_part_0001 q23x3f3_part_0002 q23x3f3_part_0019
    q23x3f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0026 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0027 : Tree := (.leaf [o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0028 : Tree := (.leaf [o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0029 : Tree := (.leaf [o23x3332,o23x3398,o23x3766])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0030 : Tree := (.split [o23x3733, o23x3705, o23x3758,
    o23x3759, o23x3393, o23x3760, o23x3761,
   o23x3762, o23x3714, o23x3455, o23x3158, o23x3763, o23x3764, o23x3718, o23x3232, o23x3234,
   o23x3765, o23x3270] q23x3f3_part_0026 q23x3f3_part_0027 q23x3f3_part_0028 q23x3f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0031 : Tree := (.leaf [o23x3733,o23x3128])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0032 : Tree := (.leaf [o23x3768, o23x3426, o23x3769,
    o23x3758, o23x3475, o23x3763])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0033 : Tree := (.leaf [o23x3128,o23x3348,o23x3071,o23x2981])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0034 : Tree := (.leaf [o23x3160, o23x3426, o23x3644,
    o23x3348, o23x3071, o23x3370, o23x3404, o23x3373,
   o23x3409, o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0035 : Tree := (.leaf
    [o23x3768,o23x3426,o23x3769,o23x3758,o23x3475,o23x3343,o23x3770,o23x3409])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0036 : Tree := (.split [o23x3332, o23x3437, o23x3469,
    o23x3336, o23x3705, o23x3338, o23x3296, o23x3391,
   o23x3393, o23x3398, o23x3455, o23x3406, o23x3375, o23x3443, o23x3716, o23x3458, o23x3451,
   o23x3767, o23x3234] q23x3f3_part_0032 q23x3f3_part_0033 q23x3f3_part_0034 q23x3f3_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0037 : Tree := (.leaf [o23x3049, o23x3772, o23x3759,
    o23x3401,
   o23x3773])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0038 : Tree := (.leaf
    [o23x3437,o23x3705,o23x3391,o23x3759,o23x3716])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0039 : Tree := (.leaf
    [o23x3437,o23x3705,o23x3391,o23x3375,o23x3443,o23x3716])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0040 : Tree := (.leaf [o23x3049,o23x3437,o23x3759,o23x3410])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0041 : Tree := (.split [o23x3332, o23x3768, o23x3469,
    o23x3336, o23x3426, o23x3296, o23x3769, o23x3758,
   o23x3475, o23x3393, o23x3394, o23x3343, o23x3398, o23x3455, o23x3467, o23x3770, o23x3380,
   o23x3458, o23x3763, o23x3771, o23x3234] q23x3f3_part_0037 q23x3f3_part_0038 q23x3f3_part_0039
    q23x3f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0042 : Tree := (.split [o23x3468, o23x3723, o23x3088,
    o23x3390, o23x3514,
   o23x3415, o23x2964, o23x3457, o23x3422, o23x3749, o23x3417, o23x3750, o23x3347, o23x3242,
   o23x3017, o23x3440, o23x3724, o23x3751, o23x3713, o23x3454, o23x3725, o23x3425, o23x3027,
   o23x3715, o23x3752, o23x3753, o23x3754, o23x3755, o23x3449, o23x3719, o23x3756, o23x3491,
   o23x3757] q23x3f3_part_0030 q23x3f3_part_0031 q23x3f3_part_0036 q23x3f3_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0043 : Tree := (.leaf [o23x3468])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0044 : Tree := (.leaf
    [o23x3159,o23x3134,o23x3107,o23x3078,o23x3443])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0045 : Tree := (.leaf
    [o23x3159,o23x3134,o23x3413,o23x3107,o23x3417,o23x3443])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0046 : Tree := (.leaf [o23x3468,o23x3413])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0047 : Tree := (.split [o23x3105,
   o23x3017] q23x3f3_part_0043 q23x3f3_part_0044 q23x3f3_part_0045 q23x3f3_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0048 : Tree := (.leaf [o23x3105, o23x3078,
   o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0049 : Tree := (.leaf
    [o23x3098,o23x3413,o23x3105,o23x3373,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0050 : Tree := (.leaf
    [o23x3098,o23x3413,o23x3749,o23x3373,o23x2989])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0051 : Tree := (.leaf [o23x3749,o23x3373])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0052 : Tree := (.split [o23x3159, o23x3134, o23x3107,
    o23x3417, o23x3028, o23x3443] q23x3f3_part_0048 q23x3f3_part_0049 q23x3f3_part_0050
    q23x3f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0053 : Tree := (.leaf [o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0054 : Tree := (.leaf [o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0055 : Tree := (.leaf [o23x3404,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0056 : Tree := (.leaf [o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0057 : Tree := (.split [o23x3159, o23x3134, o23x3413,
    o23x3749, o23x3417, o23x3017, o23x3373, o23x3443] q23x3f3_part_0053 q23x3f3_part_0054
    q23x3f3_part_0055 q23x3f3_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0058 : Tree := (.leaf [o23x3468])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0059 : Tree := (.leaf [o23x3159])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0060 : Tree := (.leaf [o23x3338,o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0061 : Tree := (.leaf [o23x3338,o23x3370,o23x3404])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0062 : Tree := (.split
    [o23x3413,o23x3749,o23x3417,o23x3017,o23x3373,o23x3443] q23x3f3_part_0058 q23x3f3_part_0059
    q23x3f3_part_0060 q23x3f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0063 : Tree := (.split [o23x3128, o23x3332, o23x3088,
    o23x3705, o23x3390, o23x3296, o23x3391, o23x3457,
   o23x3422, o23x3348, o23x3069, o23x3398, o23x3724, o23x3071, o23x3454, o23x3725, o23x3231,
   o23x3731, o23x2981, o23x3372, o23x3727, o23x3027, o23x3447, o23x3029] q23x3f3_part_0047
    q23x3f3_part_0052 q23x3f3_part_0057 q23x3f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0064 : Tree := (.leaf [o23x3299, o23x3343, o23x3464,
    o23x3715, o23x3458, o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0065 : Tree := (.leaf [o23x3128,o23x3261])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0066 : Tree := (.leaf
    [o23x3299,o23x3343,o23x3464,o23x3455,o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0067 : Tree := (.leaf [o23x3299,o23x3343,o23x3464,o23x3458])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0068 : Tree := (.split [o23x3705, o23x3069,
   o23x3071, o23x3451] q23x3f3_part_0064 q23x3f3_part_0065 q23x3f3_part_0066 q23x3f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0069 : Tree := (.leaf [o23x3128, o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0070 : Tree := (.leaf [o23x3128,o23x3134,o23x3028])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0071 : Tree := (.leaf [o23x3128,o23x3134])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0072 : Tree := (.leaf [o23x3299,o23x3464])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0073 : Tree := (.split [o23x3159, o23x3705, o23x3069,
    o23x3071, o23x3447, o23x3029, o23x2994, o23x3256] q23x3f3_part_0069 q23x3f3_part_0070
    q23x3f3_part_0071 q23x3f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0074 : Tree := (.leaf [o23x3464, o23x3451,
   o23x2994, o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0075 : Tree := (.leaf [o23x3147,o23x3029,o23x2994,o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0076 : Tree := (.leaf [o23x3451,o23x2994,o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0077 : Tree := (.leaf [o23x3464,o23x3371,o23x3376,o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0078 : Tree := (.split [o23x3159, o23x3299, o23x3343,
    o23x3069, o23x3071, o23x3447] q23x3f3_part_0074 q23x3f3_part_0075 q23x3f3_part_0076
    q23x3f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0079 : Tree := (.leaf [o23x3426,
   o23x3071])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0080 : Tree := (.leaf [o23x3071,o23x3447,o23x3451])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0081 : Tree := (.leaf [o23x3071,o23x3364,o23x3371,o23x3376])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0082 : Tree := (.leaf [o23x3426,o23x3301,o23x3371,o23x3376])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0083 : Tree := (.split [o23x3299, o23x3343, o23x3069,
    o23x3464, o23x3455, o23x3456, o23x3458] q23x3f3_part_0079 q23x3f3_part_0080 q23x3f3_part_0081
    q23x3f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0084 : Tree := (.split [o23x3332, o23x3160, o23x3237,
    o23x3437, o23x3723, o23x3336, o23x3413, o23x3390,
   o23x3338, o23x3296, o23x3391, o23x2961, o23x3067, o23x3415, o23x3457, o23x3422, o23x3749,
   o23x3644, o23x3417, o23x3348, o23x3398, o23x3440, o23x3441, o23x3454, o23x2975, o23x3239,
   o23x3231, o23x3430, o23x3370, o23x3404, o23x3373, o23x3425, o23x3027, o23x3774, o23x3443,
   o23x3409, o23x3382, o23x3449, o23x3444, o23x3775, o23x3445] q23x3f3_part_0068 q23x3f3_part_0073
    q23x3f3_part_0078 q23x3f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0085 : Tree := (.leaf [o23x3501, o23x3049, o23x3763])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0086 : Tree := (.leaf
    [o23x3391,o23x3375,o23x3715,o23x3716,o23x3234])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0087 : Tree := (.leaf [o23x3160,o23x3049,o23x3397,o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0088 : Tree := (.leaf
    [o23x3501,o23x3049,o23x3301,o23x3397,o23x3480])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0089 : Tree := (.split [o23x3768, o23x3437, o23x3769,
    o23x3342,
   o23x3475, o23x2964, o23x3457, o23x3422, o23x3401, o23x3454, o23x3779, o23x3753, o23x3755,
   o23x3449] q23x3f3_part_0085 q23x3f3_part_0086 q23x3f3_part_0087 q23x3f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0090 : Tree := (.leaf [o23x3768,
   o23x3715, o23x3779])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0091 : Tree := (.leaf
    [o23x3644,o23x3069,o23x3071,o23x3715,o23x3451,o23x3382,o23x3445])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0092 : Tree := (.leaf [o23x3237,o23x3644,o23x3069,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0093 : Tree := (.leaf [o23x3397,o23x3779,o23x3382])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0094 : Tree := (.split [o23x3160, o23x3437, o23x2961,
    o23x3342, o23x2964, o23x3457, o23x3422, o23x3348,
   o23x3454, o23x3373, o23x3027, o23x3375, o23x3755, o23x3409, o23x3449] q23x3f3_part_0090
    q23x3f3_part_0091 q23x3f3_part_0092 q23x3f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0095 : Tree := (.leaf [o23x3386, o23x3457,
   o23x3407, o23x3755, o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0096 : Tree := (.leaf
    [o23x3130,o23x3457,o23x3441,o23x3371,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0097 : Tree := (.leaf
    [o23x3386,o23x3130,o23x3457,o23x3407,o23x3383,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0098 : Tree := (.leaf [o23x3386,o23x3407,o23x3383,o23x3473])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0099 : Tree := (.split [o23x3459, o23x3333, o23x3437,
    o23x3341, o23x3299, o23x3301, o23x3422, o23x3397,
   o23x3348, o23x3454, o23x3373, o23x3027, o23x3409, o23x3382] q23x3f3_part_0095 q23x3f3_part_0096
    q23x3f3_part_0097 q23x3f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0100 : Tree := (.leaf [o23x3501])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0101 : Tree := (.leaf [o23x3457,o23x3422,o23x3348,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0102 : Tree := (.leaf [o23x3348,o23x3409])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0103 : Tree := (.leaf [o23x3501,o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0104 : Tree := (.split [o23x3386, o23x3459, o23x3333,
    o23x3049, o23x3298, o23x3342, o23x3301, o23x3397,
   o23x3027, o23x3376, o23x3407] q23x3f3_part_0100 q23x3f3_part_0101 q23x3f3_part_0102
    q23x3f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0105 : Tree := (.split [o23x3468, o23x3332, o23x3469,
    o23x3336, o23x3426, o23x3296, o23x3340, o23x3776,
   o23x3514, o23x3415, o23x3393, o23x3394, o23x3343, o23x3749, o23x3417, o23x3750, o23x3347,
   o23x3017, o23x3398, o23x3440, o23x3110, o23x3111, o23x3713, o23x3471, o23x3430, o23x3370,
   o23x3404, o23x3455, o23x3425, o23x3467, o23x3474, o23x3380, o23x3458, o23x3754, o23x3777,
   o23x3410, o23x3778, o23x3757, o23x3384] q23x3f3_part_0089 q23x3f3_part_0094 q23x3f3_part_0099
    q23x3f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0106 : Tree := (.split [o23x3412, o23x3050, o23x3099,
    o23x3064, o23x3740, o23x3104, o23x3438, o23x3095,
   o23x3416, o23x3439, o23x3109, o23x3345, o23x3741, o23x3124, o23x3742, o23x3743, o23x3418,
   o23x3349, o23x3402, o23x3485, o23x3365, o23x3366, o23x3369, o23x3744, o23x3465, o23x3736,
   o23x3728, o23x3486, o23x3729, o23x3519, o23x3083, o23x3161, o23x3745, o23x3746, o23x3502,
   o23x3329, o23x3747, o23x3748] q23x3f3_part_0042 q23x3f3_part_0063 q23x3f3_part_0084
    q23x3f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0108 : Tree := (.leaf [o23x3814])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0109 : Tree := (.leaf [o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0110 : Tree := (.leaf [o23x3295])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0111 : Tree := (.split [o23x3035, o23x3733, o23x2950,
    o23x3616, o23x3813] q23x3f3_part_0107 q23x3f3_part_0108 q23x3f3_part_0109 q23x3f3_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0112 : Tree := (.leaf [o23x3733, o23x2950])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0113 : Tree := (.leaf [o23x3733,o23x3417,o23x3817])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0114 : Tree := (.leaf
    [o23x3295,o23x3818,o23x3417,o23x3819,o23x3307,o23x3466])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0115 : Tree := (.leaf [o23x3733,o23x2950])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0116 : Tree := (.split [o23x3035, o23x3772, o23x3814,
    o23x3769, o23x3815, o23x3813, o23x2986, o23x3816,
   o23x3209, o23x3270] q23x3f3_part_0112 q23x3f3_part_0113 q23x3f3_part_0114 q23x3f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0117 : Tree := (.leaf [o23x3035, o23x3733])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0118 : Tree := (.leaf [o23x3035,o23x3554,o23x2986])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0119 : Tree := (.leaf [o23x3103])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0120 : Tree := (.leaf [o23x3733,o23x3820,o23x3821])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0121 : Tree := (.split [o23x3295, o23x3772, o23x3426,
    o23x3814, o23x3818, o23x3769, o23x3417, o23x3741,
   o23x3819, o23x3307, o23x3483, o23x3402, o23x3366, o23x3317, o23x3517, o23x3370, o23x3466]
    q23x3f3_part_0117 q23x3f3_part_0118 q23x3f3_part_0119 q23x3f3_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0122 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0123 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0124 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0126 : Tree := (.split [o23x3733, o23x2950, o23x2951,
    o23x3295, o23x3063, o23x3814, o23x3820, o23x3818,
   o23x3821, o23x3370] q23x3f3_part_0122 q23x3f3_part_0123 q23x3f3_part_0124 q23x3f3_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0127 : Tree := (.split [o23x3793, o23x3702, o23x3723,
    o23x3477, o23x3511, o23x3274, o23x3433,
   o23x3438, o23x3520, o23x2960, o23x3571, o23x3758, o23x3794, o23x3795, o23x3759, o23x3796,
   o23x3277, o23x3478, o23x2964, o23x3457, o23x3344, o23x3797, o23x3798, o23x3081, o23x3799,
   o23x3800, o23x3113, o23x3461, o23x3801, o23x3802, o23x3803, o23x3804, o23x3075, o23x3313,
   o23x3521, o23x3516, o23x3805, o23x2980, o23x3404, o23x3806, o23x3807, o23x3101, o23x3808,
   o23x2987, o23x3752, o23x3809, o23x3502, o23x3810, o23x3811, o23x3812, o23x3756] q23x3f3_part_0111
    q23x3f3_part_0116 q23x3f3_part_0121 q23x3f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0128 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0129 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0130 : Tree := (.leaf [o23x3733,o23x3818])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0131 : Tree := (.leaf
    [o23x3295,o23x3818,o23x3794,o23x3393,o23x3478,o23x3344,o23x3101,o23x3467,o23x3209])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0132 : Tree := (.split [o23x3035, o23x3702, o23x3520,
    o23x3571, o23x3795, o23x3109,
   o23x3819, o23x3825, o23x3022, o23x3813, o23x3804, o23x3807, o23x2986, o23x3810, o23x3270]
    q23x3f3_part_0128 q23x3f3_part_0129 q23x3f3_part_0130 q23x3f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0133 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0134 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0136 : Tree := (.leaf [o23x3035])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0137 : Tree := (.split [o23x3412, o23x3733, o23x3064,
    o23x3088, o23x3705, o23x3571, o23x3095, o23x3393,
   o23x3416, o23x3422, o23x3349, o23x2974, o23x3766, o23x3158, o23x3270] q23x3f3_part_0133
    q23x3f3_part_0134 q23x3f3_part_0135 q23x3f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0138 : Tree := (.leaf [o23x3433, o23x3088, o23x3571,
    o23x3807])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0139 : Tree := (.leaf [o23x3332,o23x3571,o23x3715])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0140 : Tree := (.leaf [o23x3332,o23x3433,o23x3480,o23x3410])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0141 : Tree := (.leaf [o23x3386,o23x3571,o23x3480,o23x3410])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0142 : Tree := (.split [o23x3412, o23x3426, o23x3064,
    o23x3095, o23x3393, o23x3394, o23x3416, o23x3422,
   o23x3749, o23x3109, o23x3819, o23x3347, o23x3242, o23x3349, o23x3401, o23x3454, o23x3317,
   o23x3467, o23x3519, o23x3753] q23x3f3_part_0138 q23x3f3_part_0139 q23x3f3_part_0140
    q23x3f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0143 : Tree := (.leaf [o23x3035, o23x3520, o23x3794,
    o23x3797, o23x3101, o23x2986])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0144 : Tree := (.leaf
    [o23x3520,o23x3422,o23x3109,o23x3347,o23x3454,o23x3746])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0145 : Tree := (.leaf [o23x3386, o23x3103, o23x3422,
    o23x3109, o23x3480, o23x3347, o23x3428, o23x3313,
   o23x3753, o23x3746])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0146 : Tree := (.leaf
    [o23x3386,o23x3103,o23x3511,o23x3520,o23x3794,o23x3301,o23x3480,o23x3313,o23x3826])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0147 : Tree := (.split [o23x3295, o23x3702, o23x3426,
    o23x3818, o23x3433, o23x3571, o23x3393, o23x3394,
   o23x3344, o23x3819, o23x3113, o23x3483, o23x3804, o23x3317, o23x3370, o23x2980, o23x3807,
   o23x3467, o23x3519] q23x3f3_part_0143 q23x3f3_part_0144 q23x3f3_part_0145 q23x3f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0148 : Tree := (.split [o23x3793, o23x3050, o23x3723,
    o23x3772, o23x3814, o23x3274, o23x3438, o23x3769,
   o23x3822, o23x3758, o23x3759, o23x3415, o23x2964, o23x3457, o23x3345, o23x3417, o23x3741,
   o23x3307, o23x3823, o23x3461, o23x3803, o23x3075, o23x3402, o23x3521, o23x3366, o23x3737,
   o23x3824, o23x3425, o23x3466, o23x3808, o23x3752, o23x3502, o23x3755, o23x3432, o23x3449,
   o23x3771, o23x3756] q23x3f3_part_0132 q23x3f3_part_0137 q23x3f3_part_0142 q23x3f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0149 : Tree := (.leaf [o23x3772, o23x3520, o23x3571,
    o23x3568, o23x3113, o23x3516])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0150 : Tree := (.leaf
    [o23x3772,o23x3571,o23x3457,o23x3109,o23x3746,o23x3755])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0151 : Tree := (.leaf [o23x3336,o23x3772,o23x3109,o23x3365])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0152 : Tree := (.leaf [o23x3571,o23x3496])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0153 : Tree := (.split [o23x3793, o23x3274, o23x3769,
    o23x3822, o23x3759, o23x3301, o23x3277, o23x2964,
   o23x3827, o23x3803, o23x3313, o23x3805, o23x3807, o23x3808, o23x3408, o23x3490] q23x3f3_part_0149
    q23x3f3_part_0150 q23x3f3_part_0151 q23x3f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0154 : Tree := (.leaf [o23x3772, o23x3759, o23x3301,
    o23x3457, o23x3422,
   o23x3803, o23x3753, o23x3408, o23x3449, o23x3490])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0155 : Tree := (.leaf
    [o23x3412,o23x3772,o23x3759,o23x3301,o23x3457,o23x3422,o23x3753,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0156 : Tree := (.leaf
    [o23x3412,o23x3301,o23x3457,o23x3397,o23x3408,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0157 : Tree := (.leaf
    [o23x3772,o23x3759,o23x3301,o23x3803,o23x3408,o23x3490])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0158 : Tree := (.split [o23x3793, o23x3332, o23x3336,
    o23x3064, o23x3274, o23x3769, o23x3095, o23x2964,
   o23x3109, o23x3365, o23x3808] q23x3f3_part_0154 q23x3f3_part_0155 q23x3f3_part_0156
    q23x3f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0159 : Tree := (.leaf [o23x3274, o23x3769,
   o23x3827, o23x3808])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0160 : Tree := (.leaf [o23x3412,o23x3459,o23x3769])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0161 : Tree := (.leaf [o23x3294,o23x3385])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0162 : Tree := (.leaf [o23x3294,o23x3476,o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0163 : Tree := (.split [o23x3793, o23x3332, o23x3336,
    o23x3064, o23x3301, o23x3109, o23x3397, o23x3354,
   o23x3356, o23x3313, o23x3365, o23x3376, o23x3408, o23x3490] q23x3f3_part_0159 q23x3f3_part_0160
    q23x3f3_part_0161 q23x3f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0164 : Tree := (.leaf [o23x3822, o23x3515, o23x3807])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0165 : Tree := (.leaf [o23x3332,o23x3336,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0166 : Tree := (.leaf [o23x3332,o23x3459,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0167 : Tree := (.leaf [o23x3459,o23x3515,o23x3521])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0168 : Tree := (.split [o23x3294, o23x3476, o23x3301,
    o23x3277, o23x3313, o23x3365, o23x3805, o23x3808,
   o23x3408, o23x3490] q23x3f3_part_0164 q23x3f3_part_0165 q23x3f3_part_0166 q23x3f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0169 : Tree := (.split [o23x3386, o23x3103, o23x3050,
    o23x3426, o23x3460, o23x3477, o23x3388, o23x3433,
   o23x3438, o23x3298, o23x3776, o23x3342, o23x3415, o23x3393, o23x3394, o23x3416, o23x3343,
   o23x3749, o23x3345, o23x3417, o23x3741, o23x3124, o23x3819, o23x3480, o23x3711, o23x3743,
   o23x3461, o23x3428, o23x3400, o23x3402, o23x3366, o23x3317, o23x3517, o23x3425, o23x3466,
   o23x3374, o23x3467, o23x3519, o23x3779, o23x3826, o23x3502, o23x3432, o23x3410, o23x3812]
    q23x3f3_part_0153 q23x3f3_part_0158 q23x3f3_part_0163 q23x3f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0170 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0171 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0172 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0173 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0174 : Tree := (.split [o23x3733, o23x3522,
   o23x3063, o23x3702, o23x3571, o23x3554, o23x3829, o23x3830] q23x3f3_part_0170 q23x3f3_part_0171
    q23x3f3_part_0172 q23x3f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0175 : Tree := (.leaf [o23x3522, o23x3554,
   o23x3797, o23x3741])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0176 : Tree := (.leaf
    [o23x3793,o23x3772,o23x3769,o23x2960,o23x3393,o23x3741,o23x3113])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0177 : Tree := (.leaf [o23x3294,o23x3793,o23x3476,o23x3393])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0178 : Tree := (.leaf [o23x3294,o23x3522,o23x3476])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0179 : Tree := (.split [o23x3103, o23x3334, o23x3520,
    o23x3571, o23x3342, o23x3759, o23x3107, o23x3457,
   o23x3417, o23x3480, o23x3402, o23x3321, o23x3502, o23x3410] q23x3f3_part_0175 q23x3f3_part_0176
    q23x3f3_part_0177 q23x3f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0180 : Tree := (.leaf [o23x3520])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0181 : Tree := (.leaf [o23x3402])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0182 : Tree := (.leaf [o23x3459])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0183 : Tree := (.leaf [o23x3459,o23x3520])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0184 : Tree := (.split [o23x3294, o23x3476, o23x3103,
    o23x3334, o23x3512, o23x3494, o23x3342, o23x3393,
   o23x3480, o23x3502] q23x3f3_part_0180 q23x3f3_part_0181 q23x3f3_part_0182 q23x3f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0185 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0186 : Tree := (.split [o23x3386, o23x3723, o23x3426,
    o23x3814, o23x3477, o23x3818, o23x3511, o23x3274,
   o23x3433, o23x3438, o23x3707, o23x3758, o23x3828, o23x3415, o23x3277, o23x3394, o23x3416,
   o23x3515, o23x3496, o23x3343, o23x3344, o23x3568, o23x3819, o23x3827, o23x3479, o23x3307,
   o23x3461, o23x3803, o23x3483, o23x3087, o23x3313, o23x3521, o23x3516, o23x3317, o23x3805,
   o23x3517, o23x3370, o23x3404, o23x3807, o23x3425, o23x3466, o23x3808, o23x3752, o23x3809,
   o23x3325, o23x3408, o23x3810, o23x3432, o23x3811, o23x3812] q23x3f3_part_0174 q23x3f3_part_0179
    q23x3f3_part_0184 q23x3f3_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0187 : Tree := (.split [o23x3468, o23x3501, o23x3768,
    o23x3049, o23x3051, o23x3469, o23x3427, o23x3780,
   o23x3740, o23x3513, o23x3340, o23x3514, o23x3475, o23x3492, o23x3439, o23x3497, o23x3781,
   o23x3750, o23x3761, o23x3017, o23x3418, o23x3782, o23x3111, o23x3481, o23x3043, o23x3351,
   o23x3470, o23x3783, o23x3125, o23x3784, o23x3785, o23x3786, o23x3485, o23x3787, o23x3455,
   o23x3773, o23x3728, o23x3788, o23x3442, o23x3474, o23x3789, o23x3777, o23x3790, o23x3791,
   o23x3792] q23x3f3_part_0127 q23x3f3_part_0148 q23x3f3_part_0169 q23x3f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x3f3_part_0188 : Tree := (.split [] q23x3f3_part_0000 q23x3f3_part_0025
    q23x3f3_part_0106 q23x3f3_part_0187)

/-- Generated certificate tree. -/
noncomputable def q23x3f3 : Tree := q23x3f3_part_0188
theorem okq23x3f3 : (covered 23 dirs23 (1, 2, 4) (0, -1, 0) (1, 0, 1) q23x3f3 |||
  (sunMask% [
      "1z518/88z17/2z49/88008z14/2002z14/8z31/882z16/208z13/2z166/1z520/8z506/8040000",
      "1z631/8z131/80018z17/6z116/210000000006z18/80100000082100000008z24/44z16/808z1",
      "5/4z60/4008008z34/4z18/4z22/42001z15/40000802408z31/800000002z50/1000000001z24",
      "/801z41/8z59/12z13/410000080000094z39/5000000001z86/20402z30/201000018z12/1z28",
      "/14cz16/2000000900000080000001z155/40981z25/2z13/4000000102020000000001000009z",
      "41/8z95/8z37/4z40/84z26/44004z21/21z56/8z50/4z33/801z23/2z17/8z87/1z347/109001",
      "048008z18/2002z10/8z38/4z84/18z12/2z37/44z30/41z24/9c0000000004z16/20240000000",
      "6096084z12/14z20/4z162/10c0002e0100001908z10/b12200801z25/8820000448800224c410",
      "000000260004z44/1448000a0400000810012z80/100080000009004z10/511400000000808000",
      "044z14/1z19/808z11/42z10/9840000c20000018808z93/8420c0000000005083000000008418",
      "00020cz10/600001z138/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
