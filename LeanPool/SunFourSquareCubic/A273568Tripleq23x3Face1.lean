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


/-- Subdivision tree `q23x3f1` for the tripleq23x3face1 case. -/
noncomputable def q23x3f1_part_0000 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0001 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0002 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0003 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0004 : Tree := (.split [o23x3293, o23x3294, o23x3295,
    o23x3296, o23x3297, o23x3298, o23x3299,
    o23x3300, o23x3301, o23x3302, o23x3303, o23x3304, o23x3305, o23x3306, o23x3307, o23x3308,
    o23x3309, o23x3310, o23x3311, o23x3312, o23x3313, o23x3314, o23x3315, o23x3316, o23x3317,
    o23x3318, o23x3319, o23x3320, o23x3321, o23x3322, o23x3323, o23x3324, o23x3325, o23x3326,
    o23x3327, o23x3328, o23x3329, o23x3330] q23x3f1_part_0000 q23x3f1_part_0001 q23x3f1_part_0002
    q23x3f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0005 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0006 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0007 : Tree := (.leaf [o23x3421,o23x3064,o23x3422,o23x3423])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0008 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0009 : Tree := (.leaf [o23x3064,o23x3424,o23x3425])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0010 : Tree := (.split [o23x3412, o23x3413, o23x3130,
    o23x3414, o23x3415, o23x3416, o23x3417, o23x3418,
   o23x3117, o23x3419, o23x3420] q23x3f1_part_0006 q23x3f1_part_0007 q23x3f1_part_0008
    q23x3f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0011 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0012 : Tree := (.leaf [o23x3421, o23x3433,
   o23x3434, o23x3435])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0013 : Tree := (.leaf [o23x3117])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0014 : Tree := (.leaf [o23x3421,o23x3314])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0015 : Tree := (.leaf [o23x3433,o23x3436])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0016 : Tree := (.split [o23x3294, o23x3426, o23x3427,
    o23x3413, o23x3415, o23x3416, o23x3418, o23x3428,
   o23x3313, o23x3429, o23x3430, o23x3425, o23x3431, o23x3432] q23x3f1_part_0012 q23x3f1_part_0013
    q23x3f1_part_0014 q23x3f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0017 : Tree := (.split [o23x3385, o23x3386, o23x3387,
    o23x3103, o23x3388, o23x3389, o23x3390, o23x3391,
   o23x3297, o23x3392, o23x3301, o23x3393, o23x3394, o23x3395, o23x3396, o23x3397, o23x3398,
   o23x3399, o23x3400, o23x3401, o23x3402, o23x3403, o23x3239, o23x3404, o23x3405, o23x3320,
   o23x3406, o23x3322, o23x3407, o23x3408, o23x3409, o23x3410, o23x3411] q23x3f1_part_0005
    q23x3f1_part_0010 q23x3f1_part_0011 q23x3f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0018 : Tree := (.leaf [o23x3424])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0019 : Tree := (.leaf [o23x3159,o23x2961])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0020 : Tree := (.leaf [o23x3159,o23x3447])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0021 : Tree := (.leaf [o23x3424,o23x3425])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0022 : Tree := (.split [o23x3386,
   o23x3389, o23x3414, o23x3416, o23x3395, o23x3422, o23x3446, o23x3420, o23x3407] q23x3f1_part_0018
    q23x3f1_part_0019 q23x3f1_part_0020 q23x3f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0023 : Tree := (.leaf [o23x3395, o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0024 : Tree := (.leaf [o23x3450,o23x3451,o23x2994,o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0025 : Tree := (.leaf
    [o23x3147,o23x3395,o23x3450,o23x3420,o23x3451,o23x2994])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0026 : Tree := (.leaf [o23x3450,o23x3256])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0027 : Tree := (.split [o23x3159, o23x2961, o23x3416,
    o23x3448, o23x3422, o23x3069, o23x3071, o23x3231,
   o23x3447, o23x3449] q23x3f1_part_0023 q23x3f1_part_0024 q23x3f1_part_0025 q23x3f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0028 : Tree := (.leaf [o23x3128, o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0029 : Tree := (.leaf [o23x3147,o23x3416,o23x2994])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0030 : Tree := (.leaf [o23x3128,o23x3389,o23x3452,o23x3453])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0031 : Tree := (.leaf [o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0032 : Tree := (.split [o23x3159, o23x3155, o23x2961,
    o23x3395, o23x3422, o23x3069, o23x3446, o23x3420,
   o23x3447] q23x3f1_part_0028 q23x3f1_part_0029 q23x3f1_part_0030 q23x3f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0033 : Tree := (.leaf [o23x3386, o23x3389, o23x3420,
    o23x3407])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0034 : Tree := (.leaf
    [o23x2961,o23x3457,o23x3069,o23x3071,o23x3027,o23x3420,o23x3458,o23x3449])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0035 : Tree := (.leaf [o23x3386,o23x2961,o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0036 : Tree := (.leaf
    [o23x3386,o23x2961,o23x3027,o23x3407,o23x3458])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0037 : Tree := (.split [o23x3414, o23x3416, o23x3422,
    o23x3397, o23x3424, o23x3454, o23x3455, o23x3456,
   o23x3425] q23x3f1_part_0033 q23x3f1_part_0034 q23x3f1_part_0035 q23x3f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0038 : Tree := (.split [o23x3412, o23x3237, o23x3437,
    o23x3099, o23x3064, o23x3413, o23x3390, o23x3438,
   o23x3296, o23x3130, o23x3391, o23x3067, o23x3095, o23x3415, o23x3393, o23x3394, o23x3439,
   o23x3396, o23x3417, o23x3418, o23x3398, o23x3440, o23x3441, o23x3401, o23x3402, o23x3239,
   o23x3430, o23x3404, o23x3442, o23x3443, o23x3409, o23x3444, o23x3445] q23x3f1_part_0022
    q23x3f1_part_0027 q23x3f1_part_0032 q23x3f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0039 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0040 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0042 : Tree := (.leaf [o23x3148])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0044 : Tree := (.split [o23x3159, o23x3064, o23x3393,
    o23x3452, o23x3069, o23x3418, o23x3404, o23x3453] q23x3f1_part_0040 q23x3f1_part_0041
    q23x3f1_part_0042 q23x3f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0045 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0046 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0047 : Tree := (.split [o23x3412, o23x3128, o23x3155,
    o23x3389, o23x3413, o23x3390, o23x3296, o23x3391,
   o23x3415, o23x3439, o23x3395, o23x3422, o23x3396, o23x3399, o23x3441, o23x3072, o23x3401,
   o23x3402, o23x3117, o23x3239, o23x3419, o23x3406, o23x3420] q23x3f1_part_0039 q23x3f1_part_0044
    q23x3f1_part_0045 q23x3f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0048 : Tree := (.leaf [o23x3294, o23x3472, o23x3392])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0049 : Tree := (.leaf [o23x3064,o23x3109,o23x3409,o23x3473])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0050 : Tree := (.leaf [o23x3294,o23x3064,o23x3392,o23x3395])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0051 : Tree := (.leaf
    [o23x3294,o23x3064,o23x3298,o23x3458,o23x3473])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0052 : Tree := (.split [o23x3385, o23x3387, o23x3468,
    o23x3469, o23x3433, o23x3389, o23x3391, o23x3399, o23x3428,
   o23x3470, o23x3471, o23x3320] q23x3f1_part_0048 q23x3f1_part_0049 q23x3f1_part_0050
    q23x3f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0053 : Tree := (.leaf [o23x3468, o23x3389, o23x3130])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0054 : Tree := (.leaf [o23x3468,o23x3130,o23x3422,o23x3027])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0055 : Tree := (.leaf [o23x3389,o23x3130])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0056 : Tree := (.leaf [o23x3468,o23x3389])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0057 : Tree := (.split [o23x3412, o23x3064, o23x3391,
    o23x3067, o23x3109, o23x3471, o23x3458, o23x3409,
   o23x3445] q23x3f1_part_0053 q23x3f1_part_0054 q23x3f1_part_0055 q23x3f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0058 : Tree := (.leaf [o23x3395])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0059 : Tree := (.leaf [o23x3395,o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0060 : Tree := (.leaf [o23x3395,o23x3420])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0062 : Tree := (.split [o23x3412, o23x3064, o23x3389,
    o23x3130, o23x3391, o23x3067, o23x3399, o23x3409] q23x3f1_part_0058 q23x3f1_part_0059
    q23x3f1_part_0060 q23x3f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0063 : Tree := (.leaf [o23x3294,
   o23x3049, o23x3475, o23x3428])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0064 : Tree := (.leaf [o23x3412,o23x3049,o23x3409])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0065 : Tree := (.leaf [o23x3412,o23x3409])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0066 : Tree := (.leaf [o23x3412,o23x3294,o23x3049])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0067 : Tree := (.split [o23x3385, o23x3387, o23x3468,
    o23x3469, o23x3064, o23x3433, o23x3389, o23x3298,
   o23x3095, o23x3109, o23x3470, o23x3471, o23x3474, o23x3458, o23x3473] q23x3f1_part_0063
    q23x3f1_part_0064 q23x3f1_part_0065 q23x3f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0068 : Tree := (.split [o23x3386, o23x3103, o23x3459,
    o23x3099, o23x3460, o23x3427, o23x3388, o23x3413,
   o23x3438, o23x3296, o23x3414, o23x3301, o23x3415, o23x3393, o23x3394, o23x3416, o23x3439,
   o23x3397, o23x3417, o23x3424, o23x3418, o23x3398, o23x3440, o23x3461, o23x3400, o23x3462,
   o23x3463, o23x3401, o23x3402, o23x3464, o23x3239, o23x3465, o23x3430, o23x3404, o23x3455,
   o23x3425, o23x3466, o23x3467, o23x3083, o23x3407, o23x3432, o23x3410, o23x3444] q23x3f1_part_0052
    q23x3f1_part_0057 q23x3f1_part_0062 q23x3f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0069 : Tree := (.split [o23x3332, o23x3333, o23x3334,
    o23x3335, o23x3336, o23x3337, o23x3338, o23x3339,
   o23x3340, o23x3341, o23x3342, o23x3343, o23x3344, o23x3345, o23x3346, o23x3347, o23x3348,
   o23x3349, o23x3350, o23x3351, o23x3352, o23x3353, o23x3354, o23x3355, o23x3356, o23x3357,
   o23x3358, o23x3359, o23x3360, o23x3361, o23x3362, o23x3363, o23x3364, o23x3365, o23x3366,
   o23x3367, o23x3368, o23x3369, o23x3370, o23x3371, o23x3372, o23x3373, o23x3374, o23x3375,
   o23x3376, o23x3377, o23x3378, o23x3379, o23x3380, o23x3381, o23x3382, o23x3383, o23x3384]
    q23x3f1_part_0017 q23x3f1_part_0038 q23x3f1_part_0047 q23x3f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0070 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0071 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0072 : Tree := (.leaf [o23x3103, o23x3499, o23x3500])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0073 : Tree := (.leaf [o23x3103,o23x3501,o23x3049,o23x3502])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0074 : Tree := (.leaf [o23x3103,o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0075 : Tree := (.leaf [o23x3103,o23x3501,o23x3049,o23x3500])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0076 : Tree := (.split [o23x3493, o23x3494, o23x3495,
    o23x3496, o23x3497, o23x3399, o23x3498,
   o23x3322, o23x3431, o23x3330] q23x3f1_part_0072 q23x3f1_part_0073 q23x3f1_part_0074
    q23x3f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0077 : Tree := (.leaf [o23x3501,
   o23x3333])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0078 : Tree := (.leaf [o23x3501,o23x3333,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0079 : Tree := (.leaf [o23x3333,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0080 : Tree := (.leaf [o23x3501,o23x3064])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0081 : Tree := (.split [o23x3103, o23x3049, o23x3051,
    o23x3497, o23x3366, o23x3458, o23x3502] q23x3f1_part_0077 q23x3f1_part_0078 q23x3f1_part_0079
    q23x3f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0082 : Tree := (.leaf [o23x3051])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0083 : Tree := (.leaf [o23x3051,o23x3458])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0084 : Tree := (.leaf [o23x3099])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0085 : Tree := (.leaf [o23x3051,o23x3458])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0086 : Tree := (.split
    [o23x3103,o23x3333,o23x3341,o23x3399,o23x3366,o23x3503,o23x3467] q23x3f1_part_0082
    q23x3f1_part_0083 q23x3f1_part_0084 q23x3f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0087 : Tree := (.leaf [o23x3431])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0091 : Tree := (.split
    [o23x3103,o23x3501,o23x3049,o23x3051,o23x3497,o23x3502] q23x3f1_part_0087 q23x3f1_part_0088
    q23x3f1_part_0089 q23x3f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0092 : Tree := (.split [o23x3385, o23x3334, o23x3469,
    o23x3336, o23x3339, o23x3340, o23x3436, o23x3342,
   o23x3475, o23x3492, o23x3415, o23x3393, o23x3416, o23x3343, o23x3418, o23x3398, o23x3461,
   o23x3470, o23x3358, o23x3429, o23x3365, o23x3430, o23x3455, o23x3425, o23x3466, o23x3432,
   o23x3444] q23x3f1_part_0076 q23x3f1_part_0081 q23x3f1_part_0086 q23x3f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0093 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0094 : Tree := (.leaf [o23x3416])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0096 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0097 : Tree := (.split [o23x3293, o23x3421,
   o23x3499, o23x3508, o23x3496] q23x3f1_part_0093 q23x3f1_part_0094 q23x3f1_part_0095
    q23x3f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0098 : Tree := (.leaf [o23x3293, o23x3421, o23x3496])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0099 : Tree := (.leaf [o23x3429,o23x3406])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0100 : Tree := (.leaf [o23x3421,o23x3406,o23x3434])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0101 : Tree := (.leaf
    [o23x3475,o23x3496,o23x3509,o23x3429,o23x3498])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0102 : Tree := (.split [o23x3103, o23x3472, o23x3469,
    o23x3336, o23x3339, o23x3341, o23x3415, o23x3416,
   o23x3418, o23x3430, o23x3425, o23x3320] q23x3f1_part_0098 q23x3f1_part_0099 q23x3f1_part_0100
    q23x3f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0103 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0104 : Tree := (.leaf [o23x3336,o23x3416])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0105 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0106 : Tree := (.leaf [o23x3499,o23x3416,o23x3496])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0107 : Tree := (.split
    [o23x3293,o23x3421,o23x3341,o23x3303,o23x3434] q23x3f1_part_0103 q23x3f1_part_0104
    q23x3f1_part_0105 q23x3f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0108 : Tree := (.leaf [o23x3293, o23x3472, o23x3500])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0109 : Tree := (.leaf [o23x3103,o23x3429])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0110 : Tree := (.leaf [o23x3293,o23x3421])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0111 : Tree := (.leaf [o23x3293,o23x3510,o23x3500])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0112 : Tree := (.split [o23x3499, o23x3493, o23x3469,
    o23x3339, o23x3416, o23x3302, o23x3496, o23x3418,
   o23x3509, o23x3498, o23x3425, o23x3466, o23x3330] q23x3f1_part_0108 q23x3f1_part_0109
    q23x3f1_part_0110 q23x3f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0113 : Tree := (.split [o23x3385, o23x3333, o23x3337,
    o23x3504, o23x3505, o23x3297, o23x3506, o23x3494,
   o23x3343, o23x3398, o23x3399, o23x3358, o23x3359, o23x3311, o23x3365, o23x3366, o23x3503,
   o23x3405, o23x3322, o23x3507, o23x3431, o23x3435, o23x3432] q23x3f1_part_0097 q23x3f1_part_0102
    q23x3f1_part_0107 q23x3f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0114 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0115 : Tree := (.leaf [o23x3385, o23x3520, o23x3521])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0116 : Tree := (.leaf [o23x3521,o23x3502])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0117 : Tree := (.leaf [o23x3385])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0118 : Tree := (.leaf [o23x3520,o23x3457,o23x3521])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0119 : Tree := (.split [o23x3334, o23x3051, o23x3415,
    o23x3277, o23x3393, o23x3518, o23x3430, o23x3519] q23x3f1_part_0115 q23x3f1_part_0116
    q23x3f1_part_0117 q23x3f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0120 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0121 : Tree := (.leaf [o23x3334])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0122 : Tree := (.leaf [o23x3334,o23x3510,o23x3431])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0123 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0124 : Tree := (.split
    [o23x3385,o23x3522,o23x3499,o23x3500,o23x3519] q23x3f1_part_0120 q23x3f1_part_0121
    q23x3f1_part_0122 q23x3f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0125 : Tree := (.leaf [o23x3331])
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0126 : Tree := (.split [o23x3501, o23x3049, o23x3469,
    o23x3511, o23x3512, o23x3513, o23x3438, o23x3494,
   o23x3340, o23x3436, o23x3514, o23x3495, o23x3475, o23x3492, o23x3439, o23x3515, o23x3496,
   o23x3343, o23x3497, o23x3307, o23x3461, o23x3498, o23x3516, o23x3517, o23x3432] q23x3f1_part_0114
    q23x3f1_part_0119 q23x3f1_part_0124 q23x3f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0127 : Tree := (.split [o23x3294, o23x3386, o23x3476,
    o23x3459, o23x3335, o23x3426, o23x3460, o23x3427,
   o23x3477, o23x3388, o23x3433, o23x3389, o23x3296, o23x3298, o23x3301, o23x3478, o23x3479,
   o23x3480, o23x3481, o23x3428, o23x3482, o23x3400, o23x3483, o23x3484, o23x3313, o23x3403,
   o23x3315, o23x3485, o23x3370, o23x3404, o23x3486, o23x3321, o23x3474, o23x3376, o23x3380,
   o23x3407, o23x3381, o23x3487, o23x3408, o23x3488, o23x3489, o23x3490, o23x3491, o23x3329,
   o23x3473] q23x3f1_part_0071 q23x3f1_part_0092 q23x3f1_part_0113 q23x3f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x3f1_part_0128 : Tree := (.split [] q23x3f1_part_0004 q23x3f1_part_0069
    q23x3f1_part_0070 q23x3f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q23x3f1 : Tree := q23x3f1_part_0128
theorem okq23x3f1 : (covered 23 dirs23 (1, 2, 4) (-1, 0, 0) (0, 1, 1) q23x3f1 |||
  (sunMask% [
      "8200000004z3107/c030000018z15/4z17/14z24/8z100/c0002z268/208z26/1z28/4z60/8z19",
      "6/90000008z164/88z40/4z68/8080000002z116/2z298/2z47/2z205/2z340/1002z13/8z352/",
      "881z94/4z11/408z10/c4z14/8804z151/1cz40/620000018088z283/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
