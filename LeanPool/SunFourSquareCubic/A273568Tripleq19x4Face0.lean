/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x4f0` for the tripleq19x4face0 case. -/
noncomputable def q19x4f0Part0000 : Tree := (.leaf [o19x3441, o19x3442, o19x3443,
    o19x3444, o19x3445, o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0001 : Tree := (.leaf [o19x3447,o19x3448])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0002 : Tree := (.leaf
    [o19x3448,o19x3443,o19x3445,o19x3449,o19x3446])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0003 : Tree := (.leaf [o19x3450,o19x3442,o19x3443])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0004 : Tree := (.split [o19x3432, o19x3433, o19x3434,
    o19x3435, o19x3436, o19x3437, o19x3438,
    o19x3439, o19x3440] q19x4f0Part0000 q19x4f0Part0001 q19x4f0Part0002 q19x4f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0005 : Tree := (.leaf [o19x3437, o19x3438])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0007 : Tree := (.leaf [o19x3445,o19x3449,o19x3437,o19x3438])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0009 : Tree := (.split [o19x3451, o19x3433, o19x3452,
    o19x3453, o19x3454, o19x3455, o19x3447, o19x3435,
   o19x3456, o19x3457, o19x3448, o19x3458] q19x4f0Part0005 q19x4f0Part0006 q19x4f0Part0007
    q19x4f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0010 : Tree := (.leaf [o19x3435])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0011 : Tree := (.leaf [o19x3451,o19x3435,o19x3457,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0012 : Tree := (.leaf [o19x3461,o19x3457,o19x3460])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0013 : Tree := (.leaf [o19x3447,o19x3435,o19x3457])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0014 : Tree := (.split [o19x3433, o19x3452, o19x3434,
    o19x3459, o19x3456, o19x3448, o19x3436, o19x3445,
   o19x3449, o19x3437, o19x3438] q19x4f0Part0010 q19x4f0Part0011 q19x4f0Part0012
    q19x4f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0015 : Tree := (.leaf [o19x3432, o19x3442,
   o19x3443, o19x3463, o19x3464])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0016 : Tree := (.leaf [o19x3442,o19x3452,o19x3457])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0017 : Tree := (.leaf [o19x3442,o19x3452])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0018 : Tree := (.leaf
    [o19x3442,o19x3465,o19x3463,o19x3464,o19x3466])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0019 : Tree := (.split [o19x3450, o19x3462, o19x3455,
    o19x3447, o19x3439, o19x3440] q19x4f0Part0015 q19x4f0Part0016 q19x4f0Part0017
    q19x4f0Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0020 : Tree := (.split [o19x3400, o19x3401, o19x3402,
    o19x3403,
    o19x3404, o19x3405, o19x3406, o19x3407, o19x3408, o19x3409, o19x3410, o19x3411, o19x3412,
    o19x3413, o19x3414, o19x3415, o19x3416, o19x3417, o19x3418, o19x3419, o19x3420, o19x3421,
    o19x3422, o19x3423, o19x3424, o19x3425, o19x3426, o19x3427, o19x3428, o19x3429, o19x3430,
    o19x3431] q19x4f0Part0004 q19x4f0Part0009 q19x4f0Part0014 q19x4f0Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0021 : Tree := (.leaf [o19x3403, o19x3455, o19x3494,
    o19x3415, o19x3420, o19x3428])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0022 : Tree := (.leaf
    [o19x3495,o19x3455,o19x3496,o19x3497,o19x3498,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0023 : Tree := (.leaf
    [o19x3494,o19x3500,o19x3415,o19x3497,o19x3499,o19x3449,o19x3427])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0024 : Tree := (.leaf
    [o19x3495,o19x3501,o19x3455,o19x3415,o19x3499,o19x3420,o19x3502])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0025 : Tree := (.split [o19x3401,
   o19x3404, o19x3406, o19x3452, o19x3489, o19x3409, o19x3410, o19x3447, o19x3411, o19x3490,
   o19x3414, o19x3435, o19x3491, o19x3492, o19x3422, o19x3425, o19x3493, o19x3431] q19x4f0Part0021
    q19x4f0Part0022 q19x4f0Part0023 q19x4f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0026 : Tree := (.leaf [o19x3404, o19x3409, o19x3410,
    o19x3447, o19x3414, o19x3435, o19x3491])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0027 : Tree := (.leaf
    [o19x3507,o19x3508,o19x3491,o19x3509,o19x3510,o19x3511,o19x3512])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0028 : Tree := (.leaf
    [o19x3513,o19x3404,o19x3410,o19x3508,o19x3491,o19x3509,o19x3510,o19x3512])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0029 : Tree := (.leaf
    [o19x3501,o19x3455,o19x3447,o19x3514,o19x3511,o19x3515])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0030 : Tree := (.split [o19x3401, o19x3495, o19x3452,
    o19x3489, o19x3496, o19x3503, o19x3500, o19x3504,
   o19x3497, o19x3498, o19x3499, o19x3505, o19x3506, o19x3492, o19x3422, o19x3493] q19x4f0Part0026
    q19x4f0Part0027 q19x4f0Part0028 q19x4f0Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0031 : Tree := (.leaf [o19x3406,
   o19x3409, o19x3411, o19x3516, o19x3506, o19x3445, o19x3449, o19x3427, o19x3431, o19x3517])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0032 : Tree := (.leaf
    [o19x3513,o19x3496,o19x3516,o19x3509,o19x3506,o19x3510,o19x3512])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0033 : Tree := (.leaf
    [o19x3513,o19x3518,o19x3516,o19x3509,o19x3510,o19x3445,o19x3449,o19x3517])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0034 : Tree := (.leaf
    [o19x3495,o19x3406,o19x3409,o19x3496,o19x3435,o19x3506,o19x3431])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0035 : Tree := (.split [o19x3401, o19x3404, o19x3452,
    o19x3489, o19x3410, o19x3508, o19x3500, o19x3497,
   o19x3498, o19x3499, o19x3491, o19x3492, o19x3425, o19x3430, o19x3493] q19x4f0Part0031
    q19x4f0Part0032 q19x4f0Part0033 q19x4f0Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0036 : Tree := (.leaf [o19x3401,
   o19x3406, o19x3410, o19x3411, o19x3527])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0037 : Tree := (.leaf
    [o19x3528,o19x3529,o19x3530,o19x3531,o19x3532])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0038 : Tree := (.leaf
    [o19x3401,o19x3406,o19x3452,o19x3489,o19x3410,o19x3531])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0039 : Tree := (.leaf
    [o19x3408,o19x3529,o19x3530,o19x3533,o19x3534,o19x3535])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0040 : Tree := (.split [o19x3404, o19x3495, o19x3501,
    o19x3409, o19x3455, o19x3447, o19x3514, o19x3500,
   o19x3414, o19x3435, o19x3519, o19x3520, o19x3521, o19x3499, o19x3522, o19x3523, o19x3420,
   o19x3492, o19x3502, o19x3524, o19x3422, o19x3525, o19x3526, o19x3493] q19x4f0Part0036
    q19x4f0Part0037 q19x4f0Part0038 q19x4f0Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0041 : Tree := (.split [o19x3467, o19x3402, o19x3468,
    o19x3451, o19x3405, o19x3453, o19x3407, o19x3469,
   o19x3470, o19x3471, o19x3472, o19x3473, o19x3474, o19x3413, o19x3475, o19x3456, o19x3457,
   o19x3476, o19x3477, o19x3478, o19x3479, o19x3480, o19x3419, o19x3481, o19x3460, o19x3482,
   o19x3483, o19x3484, o19x3485, o19x3486, o19x3458, o19x3487, o19x3488] q19x4f0Part0025
    q19x4f0Part0030 q19x4f0Part0035 q19x4f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0042 : Tree := (.leaf [o19x3402, o19x3459, o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0043 : Tree := (.leaf [o19x3402])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0045 : Tree := (.leaf [o19x3402,o19x3459,o19x3437])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0046 : Tree := (.split [o19x3400, o19x3461, o19x3403,
    o19x3436, o19x3426, o19x3438, o19x3428, o19x3431,
   o19x3542] q19x4f0Part0042 q19x4f0Part0043 q19x4f0Part0044 q19x4f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0047 : Tree := (.leaf [o19x3400, o19x3461, o19x3402,
    o19x3544, o19x3431])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0048 : Tree := (.leaf
    [o19x3545,o19x3402,o19x3468,o19x3546,o19x3469,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0049 : Tree := (.leaf [o19x3400,o19x3545,o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0050 : Tree := (.leaf
    [o19x3402,o19x3468,o19x3469,o19x3500,o19x3547,o19x3480,o19x3431])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0051 : Tree := (.split [o19x3543, o19x3453, o19x3470,
    o19x3471, o19x3473, o19x3516, o19x3499, o19x3445,
   o19x3438, o19x3517] q19x4f0Part0047 q19x4f0Part0048 q19x4f0Part0049 q19x4f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0052 : Tree := (.leaf [o19x3550, o19x3551, o19x3552,
    o19x3426])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0053 : Tree := (.leaf [o19x3545,o19x3553])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0054 : Tree := (.leaf [o19x3545,o19x3551])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0055 : Tree := (.leaf [o19x3426])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0056 : Tree := (.split [o19x3400, o19x3461, o19x3544,
    o19x3548, o19x3549, o19x3445, o19x3431, o19x3542] q19x4f0Part0052 q19x4f0Part0053
    q19x4f0Part0054 q19x4f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0057 : Tree := (.leaf [o19x3400, o19x3468, o19x3455,
    o19x3414, o19x3435, o19x3436,
   o19x3438, o19x3428])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0058 : Tree := (.leaf
    [o19x3468,o19x3469,o19x3499,o19x3480,o19x3445,o19x3438])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0059 : Tree := (.leaf
    [o19x3400,o19x3468,o19x3436,o19x3438,o19x3428])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0060 : Tree := (.leaf
    [o19x3468,o19x3469,o19x3455,o19x3447,o19x3414,o19x3435])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0061 : Tree := (.split [o19x3402, o19x3403, o19x3453,
    o19x3471, o19x3490, o19x3473, o19x3547, o19x3554,
   o19x3422, o19x3431] q19x4f0Part0057 q19x4f0Part0058 q19x4f0Part0059 q19x4f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0062 : Tree := (.split [o19x3401, o19x3467, o19x3404,
    o19x3451, o19x3405, o19x3433, o19x3406, o19x3452,
   o19x3489, o19x3407, o19x3409, o19x3494, o19x3410, o19x3411, o19x3536, o19x3537, o19x3413,
   o19x3497, o19x3538, o19x3456, o19x3457, o19x3491, o19x3539, o19x3448, o19x3419, o19x3540,
   o19x3423, o19x3460, o19x3449, o19x3425, o19x3427, o19x3430, o19x3493, o19x3458, o19x3541]
    q19x4f0Part0046 q19x4f0Part0051 q19x4f0Part0056 q19x4f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0063 : Tree := (.leaf [o19x3434, o19x3465, o19x3466,
   o19x3440])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0064 : Tree := (.leaf [o19x3451,o19x3480,o19x3530,o19x3562])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0065 : Tree := (.leaf [o19x3451,o19x3440])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0066 : Tree := (.leaf [o19x3451,o19x3465,o19x3562,o19x3440])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0067 : Tree := (.split [o19x3450, o19x3561, o19x3442,
    o19x3406, o19x3410,
   o19x3514, o19x3417, o19x3419, o19x3463, o19x3464] q19x4f0Part0063 q19x4f0Part0064
    q19x4f0Part0065 q19x4f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0068 : Tree := (.leaf [o19x3450, o19x3561, o19x3410,
    o19x3463])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0069 : Tree := (.leaf
    [o19x3467,o19x3469,o19x3500,o19x3415,o19x3499,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0070 : Tree := (.leaf
    [o19x3467,o19x3469,o19x3410,o19x3500,o19x3415,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0071 : Tree := (.leaf
    [o19x3450,o19x3564,o19x3499,o19x3463,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0072 : Tree := (.split [o19x3563, o19x3406, o19x3501,
    o19x3529, o19x3411, o19x3514, o19x3480, o19x3419,
   o19x3502, o19x3524, o19x3530] q19x4f0Part0068 q19x4f0Part0069 q19x4f0Part0070
    q19x4f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0073 : Tree := (.leaf [o19x3561, o19x3452, o19x3424])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0074 : Tree := (.leaf
    [o19x3452,o19x3501,o19x3469,o19x3478,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0075 : Tree := (.leaf [o19x3561,o19x3452,o19x3494,o19x3480])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0076 : Tree := (.leaf [o19x3450,o19x3561,o19x3480,o19x3463])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0077 : Tree := (.split [o19x3467, o19x3403, o19x3451,
    o19x3406, o19x3410, o19x3411, o19x3514, o19x3415,
   o19x3457, o19x3476, o19x3419, o19x3425] q19x4f0Part0073 q19x4f0Part0074 q19x4f0Part0075
    q19x4f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0078 : Tree := (.leaf [o19x3442, o19x3564, o19x3419,
    o19x3440])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0079 : Tree := (.leaf [o19x3564])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0080 : Tree := (.leaf [o19x3442,o19x3419])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0081 : Tree := (.leaf [o19x3566,o19x3442,o19x3564])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0082 : Tree := (.split [o19x3450, o19x3561, o19x3563,
    o19x3451, o19x3406, o19x3514, o19x3465, o19x3480,
   o19x3463, o19x3565, o19x3464, o19x3562] q19x4f0Part0078 q19x4f0Part0079 q19x4f0Part0080
    q19x4f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0083 : Tree := (.split [o19x3401, o19x3402, o19x3404,
    o19x3495, o19x3405, o19x3462, o19x3453, o19x3407,
   o19x3454, o19x3408, o19x3470, o19x3409, o19x3455, o19x3447, o19x3471, o19x3537, o19x3555,
   o19x3412, o19x3556, o19x3413, o19x3414, o19x3475, o19x3435, o19x3416, o19x3522, o19x3523,
   o19x3420, o19x3492, o19x3421, o19x3557, o19x3422, o19x3558, o19x3559, o19x3427, o19x3527,
   o19x3429, o19x3493, o19x3560] q19x4f0Part0067 q19x4f0Part0072 q19x4f0Part0077
    q19x4f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0084 : Tree := (.split [o19x3362, o19x3363, o19x3364,
    o19x3365, o19x3366, o19x3367, o19x3368,
    o19x3369, o19x3370, o19x3371, o19x3372, o19x3373, o19x3374, o19x3375, o19x3376, o19x3377,
    o19x3378, o19x3379, o19x3380, o19x3381, o19x3382, o19x3383, o19x3384, o19x3385, o19x3386,
    o19x3387, o19x3388, o19x3389, o19x3390, o19x3391, o19x3392, o19x3393, o19x3394, o19x3395,
    o19x3396, o19x3397, o19x3398, o19x3399] q19x4f0Part0020 q19x4f0Part0041 q19x4f0Part0062
    q19x4f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0085 : Tree := (.leaf [o19x3402, o19x3368, o19x3507,
    o19x3508, o19x3477, o19x3378, o19x3510, o19x3608,
   o19x3385, o19x3422, o19x3609, o19x3610, o19x3611])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0086 : Tree := (.leaf [o19x3612, o19x3613, o19x3508,
    o19x3523, o19x3614, o19x3615, o19x3385, o19x3530,
   o19x3616, o19x3617, o19x3618, o19x3619])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0087 : Tree := (.leaf
    [o19x3545,o19x3507,o19x3620,o19x3378,o19x3510,o19x3608,o19x3618,o19x3609,o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0088 : Tree := (.leaf
    [o19x3621,o19x3402,o19x3612,o19x3523,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0089 : Tree := (.split [o19x3513, o19x3602, o19x3495,
    o19x3489, o19x3407, o19x3603,
   o19x3470, o19x3371, o19x3505, o19x3604, o19x3605, o19x3606, o19x3512, o19x3395, o19x3607]
    q19x4f0Part0085 q19x4f0Part0086 q19x4f0Part0087 q19x4f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0090 : Tree := (.leaf [o19x3545, o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0091 : Tree := (.leaf [o19x3545,o19x3634,o19x3635,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0092 : Tree := (.leaf [o19x3545,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0093 : Tree := (.leaf [o19x3621,o19x3633])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0094 : Tree := (.split [o19x3622, o19x3623, o19x3624,
    o19x3602, o19x3625, o19x3505, o19x3604, o19x3626,
   o19x3627, o19x3530, o19x3628, o19x3629, o19x3630, o19x3617, o19x3515, o19x3631, o19x3632]
    q19x4f0Part0090 q19x4f0Part0091 q19x4f0Part0092 q19x4f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0095 : Tree := (.leaf [o19x3602, o19x3495, o19x3603,
    o19x3639, o19x3640])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0096 : Tree := (.leaf
    [o19x3641,o19x3602,o19x3625,o19x3603,o19x3639,o19x3613,o19x3642,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0097 : Tree := (.leaf
    [o19x3641,o19x3625,o19x3639,o19x3516,o19x3642,o19x3640,o19x3553,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0098 : Tree := (.leaf
    [o19x3602,o19x3625,o19x3603,o19x3470,o19x3612,o19x3613,o19x3642,o19x3626,o19x3607])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0099 : Tree := (.split [o19x3545, o19x3513, o19x3507,
    o19x3620, o19x3637, o19x3604, o19x3510, o19x3608,
   o19x3628, o19x3629, o19x3617, o19x3512, o19x3618, o19x3392, o19x3638, o19x3609, o19x3610]
    q19x4f0Part0095 q19x4f0Part0096 q19x4f0Part0097 q19x4f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0100 : Tree := (.leaf [o19x3495,
   o19x3505, o19x3512])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0101 : Tree := (.leaf [o19x3622,o19x3625,o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0102 : Tree := (.leaf [o19x3495,o19x3646,o19x3512,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0103 : Tree := (.leaf [o19x3622,o19x3495])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0104 : Tree := (.split [o19x3621, o19x3624, o19x3602,
    o19x3407, o19x3603, o19x3470, o19x3612, o19x3633,
   o19x3644, o19x3604, o19x3523, o19x3515, o19x3534, o19x3619, o19x3607] q19x4f0Part0100
    q19x4f0Part0101 q19x4f0Part0102 q19x4f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0105 : Tree := (.split [o19x3467, o19x3594,
   o19x3468, o19x3365, o19x3366, o19x3451, o19x3453, o19x3370, o19x3536, o19x3472, o19x3503,
   o19x3500, o19x3475, o19x3504, o19x3372, o19x3456, o19x3499, o19x3457, o19x3595, o19x3480,
   o19x3419, o19x3383, o19x3596, o19x3597, o19x3531, o19x3598, o19x3599, o19x3600, o19x3601,
   o19x3493, o19x3458] q19x4f0Part0089 q19x4f0Part0094 q19x4f0Part0099 q19x4f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0108 : Tree := (.leaf [o19x3639])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0109 : Tree := (.leaf [o19x3621,o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0110 : Tree := (.split [o19x3454, o19x3500, o19x3626,
    o19x3657] q19x4f0Part0106 q19x4f0Part0107 q19x4f0Part0108 q19x4f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0111 : Tree := (.leaf [o19x3639])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0112 : Tree := (.leaf [o19x3639])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0113 : Tree := (.leaf [o19x3639])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0114 : Tree := (.leaf [o19x3621])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0115 : Tree := (.split
    [o19x3658,o19x3454,o19x3659,o19x3626,o19x3660] q19x4f0Part0111 q19x4f0Part0112
    q19x4f0Part0113 q19x4f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0116 : Tree := (.leaf [o19x3454,o19x3661,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0117 : Tree := (.leaf [o19x3454,o19x3662,o19x3659,o19x3661])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0118 : Tree := (.leaf [o19x3659,o19x3661,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0119 : Tree := (.leaf [o19x3454,o19x3659,o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0120 : Tree := (.split [o19x3639,o19x3629,o19x3660,o19x3657]
    q19x4f0Part0116 q19x4f0Part0117 q19x4f0Part0118 q19x4f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0121 : Tree := (.leaf [o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0122 : Tree := (.leaf [o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0123 : Tree := (.leaf [o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0124 : Tree := (.leaf [o19x3659])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0125 : Tree := (.split [o19x3621,o19x3663] q19x4f0Part0121
    q19x4f0Part0122 q19x4f0Part0123 q19x4f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0126 : Tree := (.split [o19x3622, o19x3623, o19x3647,
    o19x3634, o19x3648, o19x3624, o19x3366, o19x3635,
   o19x3649, o19x3650, o19x3651, o19x3625, o19x3652, o19x3653, o19x3457, o19x3654, o19x3655,
   o19x3656, o19x3627, o19x3530, o19x3598, o19x3617, o19x3515, o19x3600, o19x3631, o19x3636]
    q19x4f0Part0110 q19x4f0Part0115 q19x4f0Part0120 q19x4f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0127 : Tree := (.leaf [o19x3468,
   o19x3365, o19x3516, o19x3661, o19x3673, o19x3601])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0128 : Tree := (.leaf
    [o19x3622,o19x3647,o19x3635,o19x3661,o19x3627,o19x3660])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0129 : Tree := (.leaf
    [o19x3468,o19x3635,o19x3516,o19x3661,o19x3674,o19x3673])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0130 : Tree := (.leaf
    [o19x3647,o19x3468,o19x3365,o19x3635,o19x3627,o19x3601])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0131 : Tree := (.split [o19x3545, o19x3451, o19x3669,
    o19x3507, o19x3670, o19x3671, o19x3672,
   o19x3504, o19x3595, o19x3640, o19x3553, o19x3643, o19x3609, o19x3610] q19x4f0Part0127
    q19x4f0Part0128 q19x4f0Part0129 q19x4f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0136 : Tree := (.split [o19x3622, o19x3623, o19x3634,
    o19x3624, o19x3635, o19x3669, o19x3507, o19x3670,
   o19x3661, o19x3627, o19x3660, o19x3643, o19x3631, o19x3636] q19x4f0Part0132 q19x4f0Part0133
    q19x4f0Part0134 q19x4f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0137 : Tree := (.leaf [o19x3676, o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0138 : Tree := (.leaf [o19x3622,o19x3623,o19x3676])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0139 : Tree := (.leaf [o19x3622,o19x3676,o19x3678,o19x3677])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0140 : Tree := (.leaf [o19x3622,o19x3623,o19x3504,o19x3655])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0141 : Tree := (.split [o19x3545, o19x3635, o19x3451,
    o19x3669, o19x3507, o19x3670, o19x3671, o19x3613,
   o19x3516, o19x3661, o19x3627, o19x3674, o19x3675, o19x3553, o19x3660, o19x3643, o19x3609,
   o19x3610] q19x4f0Part0137 q19x4f0Part0138 q19x4f0Part0139 q19x4f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0142 : Tree := (.leaf [o19x3626])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0143 : Tree := (.leaf [o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0144 : Tree := (.leaf [o19x3661,o19x3660,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0145 : Tree := (.leaf [o19x3626,o19x3530])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0146 : Tree := (.split [o19x3622, o19x3623, o19x3634,
    o19x3624, o19x3635, o19x3454, o19x3507, o19x3653,
   o19x3627, o19x3598, o19x3600, o19x3631, o19x3636] q19x4f0Part0142 q19x4f0Part0143
    q19x4f0Part0144 q19x4f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0147 : Tree := (.split [o19x3467, o19x3641, o19x3594,
    o19x3513, o19x3648, o19x3366, o19x3664, o19x3665,
   o19x3625, o19x3666, o19x3370, o19x3639, o19x3536, o19x3620, o19x3472, o19x3667, o19x3652,
   o19x3500, o19x3372, o19x3642, o19x3499, o19x3457, o19x3604, o19x3480, o19x3383, o19x3628,
   o19x3629, o19x3630, o19x3657, o19x3617, o19x3515, o19x3599, o19x3632, o19x3618, o19x3668,
   o19x3619] q19x4f0Part0131 q19x4f0Part0136 q19x4f0Part0141 q19x4f0Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0148 : Tree := (.leaf [o19x3495,
   o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0149 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0150 : Tree := (.leaf [o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0151 : Tree := (.leaf [o19x3495,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0152 : Tree := (.split [o19x3645] q19x4f0Part0148
    q19x4f0Part0149 q19x4f0Part0150 q19x4f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0153 : Tree := (.leaf [o19x3635,o19x3625,o19x3645,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0154 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0155 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0156 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0157 : Tree := (.leaf [o19x3645])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0158 : Tree := (.split [o19x3635,o19x3625,o19x3636]
    q19x4f0Part0154 q19x4f0Part0155 q19x4f0Part0156 q19x4f0Part0157)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0160 : Tree := (.leaf [o19x3681,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0161 : Tree := (.leaf [o19x3635,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0162 : Tree := (.leaf [o19x3681])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0163 : Tree := (.split [o19x3625,o19x3645] q19x4f0Part0159
    q19x4f0Part0160 q19x4f0Part0161 q19x4f0Part0162)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0164 : Tree := (.split [o19x3621, o19x3622, o19x3623,
    o19x3624, o19x3679, o19x3651, o19x3663, o19x3501,
   o19x3370, o19x3633, o19x3680, o19x3604, o19x3655] q19x4f0Part0152 q19x4f0Part0153
    q19x4f0Part0158 q19x4f0Part0163)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0165 : Tree := (.split [o19x3567, o19x3568, o19x3563,
    o19x3569, o19x3570, o19x3571, o19x3572, o19x3469,
   o19x3471, o19x3573, o19x3574, o19x3555, o19x3496, o19x3575, o19x3576, o19x3577, o19x3497,
   o19x3416, o19x3375, o19x3578, o19x3579, o19x3580, o19x3377, o19x3581, o19x3509, o19x3582,
   o19x3583, o19x3584, o19x3585, o19x3524, o19x3557, o19x3586, o19x3587, o19x3426, o19x3588,
   o19x3589, o19x3590, o19x3591, o19x3592, o19x3593, o19x3396] q19x4f0Part0105 q19x4f0Part0126
    q19x4f0Part0147 q19x4f0Part0164)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0166 : Tree := (.leaf [o19x3400, o19x3544, o19x3409,
    o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0167 : Tree := (.leaf [o19x3555,o19x3692,o19x3693])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0168 : Tree := (.leaf [o19x3400,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0169 : Tree := (.leaf [o19x3400,o19x3370,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0170 : Tree := (.split [o19x3461, o19x3641, o19x3690,
    o19x3548, o19x3376, o19x3691,
   o19x3396, o19x3398] q19x4f0Part0166 q19x4f0Part0167 q19x4f0Part0168 q19x4f0Part0169)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0171 : Tree := (.leaf [o19x3461, o19x3641, o19x3398])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0172 : Tree := (.leaf
    [o19x3676,o19x3678,o19x3666,o19x3620,o19x3471,o19x3697,o19x3617,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0173 : Tree := (.leaf
    [o19x3461,o19x3676,o19x3641,o19x3678,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0174 : Tree := (.leaf
    [o19x3365,o19x3369,o19x3370,o19x3471,o19x3480,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0175 : Tree := (.split [o19x3694, o19x3469, o19x3695,
    o19x3555, o19x3548, o19x3499, o19x3580, o19x3640,
   o19x3584, o19x3692, o19x3696, o19x3396] q19x4f0Part0171 q19x4f0Part0172 q19x4f0Part0173
    q19x4f0Part0174)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0176 : Tree := (.leaf [o19x3676, o19x3698,
   o19x3690, o19x3691, o19x3396])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0177 : Tree := (.leaf [o19x3676,o19x3698,o19x3678,o19x3396])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0178 : Tree := (.leaf [o19x3676,o19x3698,o19x3678,o19x3691])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0179 : Tree := (.leaf [o19x3676,o19x3396])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0180 : Tree := (.split [o19x3461, o19x3641, o19x3555,
    o19x3548, o19x3692, o19x3693] q19x4f0Part0176 q19x4f0Part0177 q19x4f0Part0178
    q19x4f0Part0179)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0181 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0182 : Tree := (.leaf [o19x3468,o19x3471])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0183 : Tree := (.leaf [o19x3641,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0184 : Tree := (.leaf [o19x3468,o19x3471,o19x3430,o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0185 : Tree := (.split [o19x3461, o19x3365, o19x3368,
    o19x3469, o19x3369, o19x3370, o19x3555, o19x3548,
   o19x3376, o19x3379, o19x3396, o19x3398] q19x4f0Part0181 q19x4f0Part0182 q19x4f0Part0183
    q19x4f0Part0184)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0186 : Tree := (.split [o19x3545, o19x3364, o19x3404,
    o19x3546, o19x3367, o19x3543,
   o19x3433, o19x3686, o19x3452, o19x3489, o19x3669, o19x3639, o19x3687, o19x3518, o19x3516,
   o19x3538, o19x3688, o19x3377, o19x3491, o19x3689, o19x3582, o19x3445, o19x3553, o19x3392,
   o19x3393, o19x3517] q19x4f0Part0170 q19x4f0Part0175 q19x4f0Part0180 q19x4f0Part0185)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0187 : Tree := (.leaf [o19x3676, o19x3364, o19x3594,
    o19x3367, o19x3371, o19x3689])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0188 : Tree := (.leaf
    [o19x3676,o19x3694,o19x3594,o19x3604,o19x3585,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0189 : Tree := (.leaf
    [o19x3676,o19x3694,o19x3594,o19x3703,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0190 : Tree := (.leaf
    [o19x3676,o19x3694,o19x3594,o19x3370,o19x3371,o19x3604])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0191 : Tree := (.split [o19x3468, o19x3686, o19x3452,
    o19x3702, o19x3678, o19x3518,
   o19x3377, o19x3427] q19x4f0Part0187 q19x4f0Part0188 q19x4f0Part0189 q19x4f0Part0190)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0192 : Tree := (.leaf [o19x3452, o19x3484])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0193 : Tree := (.leaf [o19x3664,o19x3704,o19x3705])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0194 : Tree := (.leaf [o19x3452,o19x3705])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0195 : Tree := (.leaf [o19x3664,o19x3370,o19x3484])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0196 : Tree := (.split [o19x3676, o19x3594, o19x3569,
    o19x3678, o19x3625, o19x3642, o19x3604, o19x3377,
   o19x3654, o19x3585, o19x3674, o19x3631, o19x3618] q19x4f0Part0192 q19x4f0Part0193
    q19x4f0Part0194 q19x4f0Part0195)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0197 : Tree := (.leaf [o19x3694, o19x3686, o19x3703,
    o19x3707])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0198 : Tree := (.leaf [o19x3635,o19x3625,o19x3708,o19x3707])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0199 : Tree := (.leaf [o19x3694,o19x3708,o19x3703,o19x3707])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0200 : Tree := (.leaf [o19x3694,o19x3604,o19x3377,o19x3709])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0201 : Tree := (.split [o19x3676, o19x3594, o19x3452,
    o19x3678, o19x3518, o19x3706, o19x3578, o19x3674,
   o19x3618, o19x3705] q19x4f0Part0197 q19x4f0Part0198 q19x4f0Part0199 q19x4f0Part0200)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0202 : Tree := (.leaf [o19x3452, o19x3706,
   o19x3631])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0203 : Tree := (.leaf [o19x3664,o19x3578,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0204 : Tree := (.leaf [o19x3452,o19x3678,o19x3674])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0205 : Tree := (.leaf [o19x3452,o19x3504,o19x3578])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0206 : Tree := (.split [o19x3594, o19x3468, o19x3686,
    o19x3625, o19x3370, o19x3604, o19x3377, o19x3710,
   o19x3480, o19x3585, o19x3586, o19x3628, o19x3484, o19x3618] q19x4f0Part0202 q19x4f0Part0203
    q19x4f0Part0204 q19x4f0Part0205)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0207 : Tree := (.split [o19x3545, o19x3641, o19x3513,
    o19x3648, o19x3665, o19x3669, o19x3469, o19x3666,
   o19x3670, o19x3639, o19x3620, o19x3671, o19x3471, o19x3573, o19x3555, o19x3516, o19x3538,
   o19x3372, o19x3499, o19x3661, o19x3640, o19x3699, o19x3584, o19x3677, o19x3673, o19x3445,
   o19x3553, o19x3629, o19x3696, o19x3617, o19x3643, o19x3590, o19x3512, o19x3610, o19x3396,
   o19x3700, o19x3701] q19x4f0Part0191 q19x4f0Part0196 q19x4f0Part0201 q19x4f0Part0206)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0208 : Tree := (.leaf [o19x3715, o19x3691])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0209 : Tree := (.leaf [o19x3715,o19x3578,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0210 : Tree := (.leaf [o19x3715,o19x3578,o19x3716])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0211 : Tree := (.leaf [o19x3715,o19x3696,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0212 : Tree := (.split [o19x3461, o19x3641, o19x3404,
    o19x3714, o19x3698] q19x4f0Part0208 q19x4f0Part0209 q19x4f0Part0210 q19x4f0Part0211)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0213 : Tree := (.leaf [o19x3364, o19x3714, o19x3698,
    o19x3689])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0214 : Tree := (.leaf [o19x3594,o19x3708])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0215 : Tree := (.leaf [o19x3364,o19x3594,o19x3714,o19x3689])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0216 : Tree := (.leaf [o19x3594,o19x3686,o19x3689])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0217 : Tree := (.split [o19x3641, o19x3715, o19x3578,
    o19x3661, o19x3674, o19x3617, o19x3590, o19x3705,
   o19x3707] q19x4f0Part0213 q19x4f0Part0214 q19x4f0Part0215 q19x4f0Part0216)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0218 : Tree := (.leaf [o19x3404,
   o19x3717])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0219 : Tree := (.leaf [o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0220 : Tree := (.leaf [o19x3404,o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0221 : Tree := (.leaf [o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0222 : Tree := (.split [o19x3461, o19x3641, o19x3714,
    o19x3698, o19x3715, o19x3578, o19x3716] q19x4f0Part0218 q19x4f0Part0219 q19x4f0Part0220
    q19x4f0Part0221)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0223 : Tree := (.leaf [o19x3461, o19x3404])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0224 : Tree := (.leaf [o19x3661,o19x3377,o19x3701])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0225 : Tree := (.leaf [o19x3461,o19x3698,o19x3701])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0226 : Tree := (.leaf [o19x3371,o19x3661,o19x3377,o19x3701])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0227 : Tree := (.split [o19x3641, o19x3364, o19x3686,
    o19x3689, o19x3696, o19x3617, o19x3590, o19x3396] q19x4f0Part0223 q19x4f0Part0224
    q19x4f0Part0225 q19x4f0Part0226)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0228 : Tree := (.split [o19x3545, o19x3676, o19x3694,
    o19x3513, o19x3648, o19x3433, o19x3665, o19x3452,
   o19x3489, o19x3702, o19x3678, o19x3669, o19x3666, o19x3670, o19x3639, o19x3620, o19x3687,
   o19x3695, o19x3518, o19x3555, o19x3516, o19x3538, o19x3372, o19x3706, o19x3491, o19x3711,
   o19x3640, o19x3712, o19x3703, o19x3673, o19x3675, o19x3553, o19x3693, o19x3512, o19x3393,
   o19x3610, o19x3713] q19x4f0Part0212 q19x4f0Part0217 q19x4f0Part0222 q19x4f0Part0227)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0229 : Tree := (.leaf [o19x3404, o19x3543, o19x3470,
    o19x3518, o19x3376, o19x3449,
   o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0230 : Tree := (.leaf [o19x3669,o19x3470,o19x3710,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0231 : Tree := (.leaf
    [o19x3404,o19x3543,o19x3669,o19x3518,o19x3590])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0232 : Tree := (.leaf
    [o19x3402,o19x3404,o19x3470,o19x3492,o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0233 : Tree := (.split [o19x3545, o19x3364, o19x3365,
   o19x3367, o19x3368, o19x3369, o19x3516, o19x3706, o19x3379, o19x3689, o19x3445, o19x3553,
   o19x3517, o19x3398] q19x4f0Part0229 q19x4f0Part0230 q19x4f0Part0231 q19x4f0Part0232)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0234 : Tree := (.leaf [o19x3648, o19x3706, o19x3712,
    o19x3445, o19x3493, o19x3611])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0235 : Tree := (.leaf [o19x3648, o19x3625, o19x3578,
    o19x3697, o19x3673, o19x3628, o19x3445, o19x3618,
   o19x3493, o19x3638])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0236 : Tree := (.leaf
    [o19x3648,o19x3706,o19x3697,o19x3712,o19x3673,o19x3628,o19x3445,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0237 : Tree := (.leaf
    [o19x3603,o19x3470,o19x3637,o19x3628,o19x3618,o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0238 : Tree := (.split [o19x3545, o19x3594, o19x3365,
    o19x3669, o19x3639, o19x3620, o19x3516, o19x3475,
   o19x3504, o19x3604, o19x3710, o19x3640, o19x3553, o19x3617, o19x3590, o19x3610] q19x4f0Part0234
    q19x4f0Part0235 q19x4f0Part0236 q19x4f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0239 : Tree := (.leaf [o19x3694, o19x3364, o19x3365,
    o19x3518, o19x3689, o19x3517])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0240 : Tree := (.leaf [o19x3594,o19x3365,o19x3697,o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0241 : Tree := (.leaf
    [o19x3364,o19x3678,o19x3518,o19x3697,o19x3689,o19x3617,o19x3517])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0242 : Tree := (.leaf [o19x3364,o19x3365,o19x3689,o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0243 : Tree := (.split [o19x3545, o19x3648, o19x3367,
    o19x3702, o19x3669, o19x3639, o19x3620, o19x3516,
   o19x3706, o19x3710, o19x3640, o19x3584, o19x3445, o19x3553, o19x3427, o19x3590, o19x3610,
   o19x3719] q19x4f0Part0239 q19x4f0Part0240 q19x4f0Part0241 q19x4f0Part0242)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0244 : Tree := (.leaf [o19x3545, o19x3364, o19x3402,
   o19x3368, o19x3369, o19x3706, o19x3379, o19x3689, o19x3506, o19x3398])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0245 : Tree := (.leaf [o19x3545, o19x3594, o19x3495,
    o19x3579, o19x3604, o19x3614, o19x3506, o19x3553,
   o19x3600, o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0246 : Tree := (.leaf [o19x3545, o19x3364, o19x3367,
    o19x3669, o19x3516, o19x3706, o19x3688, o19x3379,
   o19x3380, o19x3445, o19x3553])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0247 : Tree := (.leaf [o19x3721, o19x3402, o19x3495,
    o19x3368, o19x3477, o19x3379, o19x3380, o19x3506,
   o19x3422, o19x3600, o19x3485, o19x3398])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0248 : Tree := (.split [o19x3365, o19x3720, o19x3603,
    o19x3470, o19x3503, o19x3475, o19x3504, o19x3492,
   o19x3384, o19x3590, o19x3493, o19x3611, o19x3607] q19x4f0Part0244 q19x4f0Part0245
    q19x4f0Part0246 q19x4f0Part0247)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0249 : Tree := (.split [o19x3513, o19x3468, o19x3686,
    o19x3452, o19x3489, o19x3407, o19x3469, o19x3370,
   o19x3471, o19x3371, o19x3573, o19x3555, o19x3496, o19x3576, o19x3577, o19x3500, o19x3538,
   o19x3372, o19x3499, o19x3377, o19x3491, o19x3480, o19x3385, o19x3597, o19x3718, o19x3484,
   o19x3512, o19x3392, o19x3458, o19x3593, o19x3396] q19x4f0Part0233 q19x4f0Part0238
    q19x4f0Part0243 q19x4f0Part0248)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0250 : Tree := (.split [o19x3401, o19x3362, o19x3467,
    o19x3366, o19x3563, o19x3451, o19x3405, o19x3571,
   o19x3507, o19x3536, o19x3472, o19x3575, o19x3508, o19x3497, o19x3682, o19x3456, o19x3498,
   o19x3457, o19x3378, o19x3478, o19x3509, o19x3419, o19x3683, o19x3684, o19x3510, o19x3383,
   o19x3608, o19x3524, o19x3685, o19x3587, o19x3460, o19x3657, o19x3599, o19x3668, o19x3395,
   o19x3609, o19x3541] q19x4f0Part0186 q19x4f0Part0207 q19x4f0Part0228 q19x4f0Part0249)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0251 : Tree := (.leaf [o19x3450, o19x3404, o19x3377,
   o19x3378, o19x3733, o19x3381, o19x3463, o19x3562])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0252 : Tree := (.leaf [o19x3450, o19x3499, o19x3463])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0253 : Tree := (.leaf
    [o19x3602,o19x3571,o19x3496,o19x3499,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0254 : Tree := (.leaf
    [o19x3602,o19x3496,o19x3499,o19x3377,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0255 : Tree := (.leaf [o19x3450,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0256 : Tree := (.split [o19x3567, o19x3624, o19x3469,
    o19x3612, o19x3536, o19x3734, o19x3735, o19x3562] q19x4f0Part0252 q19x4f0Part0253
    q19x4f0Part0254 q19x4f0Part0255)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0257 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0258 : Tree := (.leaf
    [o19x3528,o19x3612,o19x3496,o19x3735,o19x3736])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0259 : Tree := (.leaf [o19x3363,o19x3528])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0260 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0261 : Tree := (.split [o19x3469, o19x3536, o19x3371,
    o19x3374, o19x3499, o19x3522, o19x3377, o19x3733,
   o19x3381, o19x3388, o19x3562, o19x3560, o19x3398] q19x4f0Part0257 q19x4f0Part0258
    q19x4f0Part0259 q19x4f0Part0260)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0262 : Tree := (.leaf
    [o19x3450,o19x3400,o19x3567,o19x3612,o19x3463,o19x3737])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0263 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x3365,
   o19x3566, o19x3453, o19x3702, o19x3408, o19x3470, o19x3409, o19x3455, o19x3529, o19x3369,
   o19x3447, o19x3435, o19x3372, o19x3373, o19x3520, o19x3730, o19x3523, o19x3379, o19x3731,
   o19x3732, o19x3420, o19x3533, o19x3534, o19x3396] q19x4f0Part0251 q19x4f0Part0256
    q19x4f0Part0261 q19x4f0Part0262)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0264 : Tree := (.leaf [o19x3455, o19x3745])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0265 : Tree := (.leaf [o19x3622,o19x3583])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0266 : Tree := (.leaf [o19x3721,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0267 : Tree := (.leaf [o19x3622,o19x3746])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0268 : Tree := (.split [o19x3474, o19x3435, o19x3420,
    o19x3743, o19x3744,
   o19x3396] q19x4f0Part0264 q19x4f0Part0265 q19x4f0Part0266 q19x4f0Part0267)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0269 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0270 : Tree := (.leaf [o19x3681,o19x3625])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0272 : Tree := (.leaf [o19x3746])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0273 : Tree := (.split [o19x3622,o19x3623,o19x3604,o19x3583]
    q19x4f0Part0269 q19x4f0Part0270 q19x4f0Part0271 q19x4f0Part0272)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0278 : Tree := (.split [o19x3622,o19x3623,o19x3604,o19x3583]
    q19x4f0Part0274 q19x4f0Part0275 q19x4f0Part0276 q19x4f0Part0277)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0279 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0280 : Tree := (.leaf [o19x3583])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0281 : Tree := (.leaf [o19x3583])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0282 : Tree := (.leaf [o19x3747])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0283 : Tree := (.split [o19x3622,o19x3623,o19x3604,o19x3746]
    q19x4f0Part0279 q19x4f0Part0280 q19x4f0Part0281 q19x4f0Part0282)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0284 : Tree := (.split [o19x3621, o19x3567, o19x3362,
    o19x3738, o19x3624, o19x3602, o19x3739, o19x3566,
   o19x3571, o19x3469, o19x3470, o19x3612, o19x3529, o19x3370, o19x3536, o19x3734, o19x3496,
   o19x3500, o19x3644, o19x3579, o19x3740, o19x3377, o19x3595, o19x3523, o19x3741, o19x3444,
   o19x3589, o19x3534, o19x3742] q19x4f0Part0268 q19x4f0Part0273 q19x4f0Part0278
    q19x4f0Part0283)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0285 : Tree := (.leaf [o19x3408, o19x3398])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0286 : Tree := (.leaf [o19x3602,o19x3612,o19x3595,o19x3444])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0287 : Tree := (.leaf [o19x3612,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0288 : Tree := (.leaf [o19x3408,o19x3612,o19x3595,o19x3444])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0289 : Tree := (.split [o19x3467, o19x3721, o19x3566,
   o19x3409, o19x3455, o19x3529, o19x3369, o19x3447, o19x3371, o19x3435, o19x3520, o19x3377,
   o19x3523, o19x3733, o19x3381, o19x3420, o19x3534] q19x4f0Part0285 q19x4f0Part0286
    q19x4f0Part0287 q19x4f0Part0288)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0290 : Tree := (.leaf [o19x3721,
   o19x3380, o19x3381, o19x3420])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0291 : Tree := (.leaf [o19x3623,o19x3529,o19x3604])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0292 : Tree := (.leaf [o19x3529,o19x3505,o19x3604,o19x3381])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0293 : Tree := (.leaf [o19x3738,o19x3529,o19x3644,o19x3604])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0294 : Tree := (.split [o19x3567, o19x3467, o19x3624,
    o19x3602, o19x3566, o19x3612, o19x3578, o19x3579,
   o19x3377, o19x3595, o19x3523, o19x3581, o19x3552, o19x3591, o19x3534] q19x4f0Part0290
    q19x4f0Part0291 q19x4f0Part0292 q19x4f0Part0293)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0295 : Tree := (.leaf [o19x3455, o19x3529, o19x3369,
    o19x3447, o19x3380,
   o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0296 : Tree := (.leaf
    [o19x3602,o19x3578,o19x3579,o19x3604,o19x3552,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0297 : Tree := (.leaf [o19x3602,o19x3498,o19x3578,o19x3380])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0298 : Tree := (.leaf
    [o19x3602,o19x3529,o19x3578,o19x3523,o19x3380,o19x3420,o19x3591,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0299 : Tree := (.split [o19x3363, o19x3467, o19x3721,
    o19x3612, o19x3371, o19x3377, o19x3595, o19x3379,
   o19x3419, o19x3381, o19x3460] q19x4f0Part0295 q19x4f0Part0296 q19x4f0Part0297
    q19x4f0Part0298)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0300 : Tree := (.leaf [o19x3408, o19x3377, o19x3381])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0301 : Tree := (.leaf [o19x3467,o19x3377])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0302 : Tree := (.leaf [o19x3467,o19x3377,o19x3381])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0303 : Tree := (.leaf [o19x3408,o19x3377])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0304 : Tree := (.split [o19x3567, o19x3721, o19x3624,
    o19x3602, o19x3566, o19x3612, o19x3455, o19x3529,
   o19x3435, o19x3579, o19x3740, o19x3595, o19x3523, o19x3379, o19x3444, o19x3420, o19x3534]
    q19x4f0Part0300 q19x4f0Part0301 q19x4f0Part0302 q19x4f0Part0303)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0305 : Tree := (.split [o19x3621, o19x3362, o19x3528,
    o19x3365, o19x3571, o19x3453, o19x3469, o19x3470,
   o19x3370, o19x3536, o19x3496, o19x3474, o19x3503, o19x3500, o19x3504, o19x3372, o19x3456,
   o19x3499, o19x3748, o19x3732, o19x3749, o19x3396] q19x4f0Part0289 q19x4f0Part0294
    q19x4f0Part0299 q19x4f0Part0304)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0306 : Tree := (.leaf [o19x3737])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0307 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0308 : Tree := (.leaf [o19x3737])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0309 : Tree := (.leaf [o19x3737])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0310 : Tree := (.split [o19x3751, o19x3400, o19x3463]
    q19x4f0Part0306 q19x4f0Part0307 q19x4f0Part0308 q19x4f0Part0309)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0311 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0312 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0313 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0314 : Tree := (.leaf [o19x3751,o19x3622])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0315 : Tree := (.split
    [o19x3469,o19x3496,o19x3752,o19x3377,o19x3655,o19x3746] q19x4f0Part0311 q19x4f0Part0312
    q19x4f0Part0313 q19x4f0Part0314)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0316 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0317 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0318 : Tree := (.leaf [o19x3377])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0319 : Tree := (.leaf [o19x3751])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0320 : Tree := (.split [o19x3400,o19x3469,o19x3595,o19x3396]
    q19x4f0Part0316 q19x4f0Part0317 q19x4f0Part0318 q19x4f0Part0319)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0321 : Tree := (.leaf [o19x3737])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0322 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0323 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0324 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0325 : Tree := (.split [o19x3751,o19x3400,o19x3655]
    q19x4f0Part0321 q19x4f0Part0322 q19x4f0Part0323 q19x4f0Part0324)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0326 : Tree := (.split [o19x3621, o19x3567, o19x3362,
    o19x3721, o19x3624, o19x3602, o19x3739, o19x3566,
   o19x3453, o19x3470, o19x3612, o19x3455, o19x3529, o19x3536, o19x3734, o19x3474, o19x3750,
   o19x3435, o19x3579, o19x3740, o19x3523, o19x3735, o19x3741, o19x3444, o19x3420, o19x3745,
   o19x3743, o19x3534] q19x4f0Part0310 q19x4f0Part0315 q19x4f0Part0320 q19x4f0Part0325)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0327 : Tree := (.split [o19x3402, o19x3468, o19x3679,
    o19x3563, o19x3495, o19x3451, o19x3368, o19x3407,
   o19x3501, o19x3472, o19x3555, o19x3556, o19x3475, o19x3416, o19x3519, o19x3521, o19x3682,
   o19x3680, o19x3477, o19x3509, o19x3480, o19x3722, o19x3605, o19x3596, o19x3524, o19x3723,
   o19x3385, o19x3422, o19x3530, o19x3724, o19x3696, o19x3558, o19x3559, o19x3482, o19x3426,
   o19x3515, o19x3725, o19x3601, o19x3485, o19x3726, o19x3493, o19x3727, o19x3395, o19x3607,
   o19x3728, o19x3729, o19x3535, o19x3719] q19x4f0Part0263 q19x4f0Part0284 q19x4f0Part0305
    q19x4f0Part0326)
/-- Generated certificate helper. -/
noncomputable def q19x4f0Part0328 : Tree := (.split [] q19x4f0Part0084 q19x4f0Part0165
    q19x4f0Part0250 q19x4f0Part0327)

/-- Generated certificate tree. -/
noncomputable def q19x4f0 : Tree := q19x4f0Part0328
theorem okq19x4f0 : (covered 19 dirs19 (2, 1, 4) (1, 0, 0) (0, 1, 1) q19x4f0 |||
  (sunMask% [
      "40000011208000290000040000040000001z66/1449000066401043200000048018z56/6020000",
      "000015404000061200050100000e2604000002z53/2004000010020000201z85/1020000481z11",
      "/4z215/43080000184141000000209080cz160/9001204000000200000008z10/2z51/10780800",
      "000f010201z11/40780c034f010000009z55/8z26/8z95/2z160/8z40/29e9c000022430042048",
      "00400000000218861203800800cz52/103000180400000000d400000000015028z70/148000002",
      "400100240000001z72/1c24z13/41380e2c1c000002z54/104z13/4z14/2z90/10482z235/1z12",
      "6/28z20/8z18/12420000003z11/146040030004z24/4z24/1808z12/84061018000c0c000018b",
      "810200009z326/2800008z23/4z45/814000000444824b8300002z24/205z10/1z10/100000002",
      "z11/2400902000000000408000008000000000141z10/41z22/8z10/11a0000014920000249030",
      "024800000528z34/4z46/2810000000022400480002000000001z62/1z106/48000048z10/4z11",
      "4/2z14/1z169/4z22/80002138c0000000002208022z10/1040000310108000001010000000001",
      "242z19/4200001z52/80058000000000a8b000e000000000141800cb001618019z161/404z15/4",
      "3000008z54/2z74/10400000021z91/8z56/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
