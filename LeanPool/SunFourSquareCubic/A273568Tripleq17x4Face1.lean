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


/-- Subdivision tree `q17x4f1` for the tripleq17x4face1 case. -/
noncomputable def q17x4f1_part_0000 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0001 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0002 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0003 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0004 : Tree := (.leaf [o17x3450])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0005 : Tree := (.split [o17x3435, o17x3436, o17x3437,
   o17x3438, o17x3439, o17x3440, o17x3441, o17x3442, o17x3443, o17x3444, o17x3445, o17x3446,
   o17x3447, o17x3448, o17x3449] q17x4f1_part_0001 q17x4f1_part_0002 q17x4f1_part_0003
    q17x4f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0006 : Tree := (.leaf [o17x3435, o17x3436, o17x3437,
    o17x3441, o17x3443, o17x3446])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0007 : Tree := (.leaf [o17x3435,o17x3464,o17x3465])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0008 : Tree := (.leaf [o17x3435,o17x3437,o17x3443,o17x3448])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0009 : Tree := (.leaf
    [o17x3441,o17x3443,o17x3466,o17x3467,o17x3464,o17x3446,o17x3468])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0010 : Tree := (.split [o17x3334, o17x3451, o17x3452,
    o17x3453, o17x3439, o17x3440, o17x3454, o17x3455,
   o17x3456, o17x3457, o17x3458, o17x3459, o17x3460, o17x3461, o17x3462, o17x3463] q17x4f1_part_0006
    q17x4f1_part_0007 q17x4f1_part_0008 q17x4f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0011 : Tree := (.leaf [o17x3435, o17x3436, o17x3334,
    o17x3469, o17x3437, o17x3439, o17x3470, o17x3471,
   o17x3454, o17x3443, o17x3472, o17x3460, o17x3448])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0012 : Tree := (.leaf [o17x3436, o17x3450, o17x3480,
    o17x3481,
   o17x3439, o17x3440, o17x3482, o17x3461])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0013 : Tree := (.leaf [o17x3452, o17x3453, o17x3439,
    o17x3440, o17x3483, o17x3484, o17x3455, o17x3485,
   o17x3459, o17x3461])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0014 : Tree := (.leaf [o17x3435,o17x3436,o17x3481,o17x3440])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0015 : Tree := (.leaf
    [o17x3480,o17x3481,o17x3483,o17x3484,o17x3486,o17x3448,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0016 : Tree := (.split [o17x3451, o17x3473, o17x3474,
    o17x3441, o17x3442, o17x3454, o17x3443, o17x3475,
   o17x3467, o17x3464, o17x3446, o17x3476, o17x3477, o17x3447, o17x3478, o17x3458, o17x3472,
   o17x3479, o17x3462, o17x3463, o17x3468] q17x4f1_part_0012 q17x4f1_part_0013 q17x4f1_part_0014
    q17x4f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0017 : Tree := (.split [o17x3411,
   o17x3412, o17x3413, o17x3414, o17x3415, o17x3416, o17x3417, o17x3418, o17x3419, o17x3420,
   o17x3421, o17x3422, o17x3423, o17x3424, o17x3425, o17x3426, o17x3427, o17x3428, o17x3429,
   o17x3430, o17x3431, o17x3432, o17x3433, o17x3434] q17x4f1_part_0005 q17x4f1_part_0010
    q17x4f1_part_0011 q17x4f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0018 : Tree := (.leaf [o17x3418, o17x3499])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0019 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0020 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0021 : Tree := (.leaf [o17x3311,o17x3474])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0022 : Tree := (.split [o17x3334, o17x3469, o17x3466,
    o17x3498, o17x3465] q17x4f1_part_0018 q17x4f1_part_0019 q17x4f1_part_0020 q17x4f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0023 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0024 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0025 : Tree := (.leaf [o17x3469,o17x3486])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0026 : Tree := (.leaf [o17x3334,o17x3500])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0027 : Tree := (.leaf [o17x3334,o17x3500])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0028 : Tree := (.leaf [o17x3486])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0029 : Tree := (.split
    [o17x3269,o17x3311,o17x3474,o17x3244,o17x3476,o17x3465] q17x4f1_part_0025 q17x4f1_part_0026
    q17x4f1_part_0027 q17x4f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0030 : Tree := (.split [o17x3488, o17x3258, o17x3451,
    o17x3453, o17x3413, o17x3414, o17x3489, o17x3490,
   o17x3420, o17x3491, o17x3492, o17x3421, o17x3454, o17x3455, o17x3493, o17x3485, o17x3494,
   o17x3495, o17x3425, o17x3426, o17x3429, o17x3496, o17x3497, o17x3479, o17x3460, o17x3463]
    q17x4f1_part_0022 q17x4f1_part_0023 q17x4f1_part_0024 q17x4f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0031 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0032 : Tree := (.leaf [o17x3473, o17x3442,
   o17x3506, o17x3477, o17x3447, o17x3507, o17x3459, o17x3430])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0033 : Tree := (.leaf [o17x3269,o17x3368,o17x3455])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0034 : Tree := (.leaf
    [o17x3453,o17x3466,o17x3455,o17x3485,o17x3456,o17x3508,o17x3459,o17x3432,o17x3472])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0035 : Tree := (.leaf [o17x3269,o17x3509,o17x3477,o17x3447])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0036 : Tree := (.split [o17x3480, o17x3413, o17x3483,
    o17x3484, o17x3486, o17x3422, o17x3467,
   o17x3504, o17x3427, o17x3428, o17x3505, o17x3487, o17x3434] q17x4f1_part_0032 q17x4f1_part_0033
    q17x4f1_part_0034 q17x4f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0038 : Tree := (.leaf [o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0039 : Tree := (.leaf [o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0040 : Tree := (.leaf [o17x3510])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0041 : Tree := (.split
    [o17x3269,o17x3368,o17x3258,o17x3483,o17x3490,o17x3455,o17x3486] q17x4f1_part_0037
    q17x4f1_part_0038 q17x4f1_part_0039 q17x4f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0042 : Tree := (.leaf [o17x3439, o17x3440, o17x3483,
   o17x3441, o17x3484, o17x3422, o17x3467, o17x3446, o17x3432, o17x3461, o17x3505])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0043 : Tree := (.leaf
    [o17x3368,o17x3258,o17x3440,o17x3483,o17x3278,o17x3490,o17x3446,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0044 : Tree := (.leaf
    [o17x3368,o17x3334,o17x3258,o17x3469,o17x3483,o17x3490,o17x3461])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0045 : Tree := (.leaf
    [o17x3269,o17x3368,o17x3258,o17x3483,o17x3486,o17x3467])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0046 : Tree := (.split [o17x3452, o17x3453, o17x3413,
    o17x3466, o17x3455, o17x3485, o17x3456, o17x3508,
   o17x3504, o17x3427, o17x3498, o17x3459, o17x3434] q17x4f1_part_0042 q17x4f1_part_0043
    q17x4f1_part_0044 q17x4f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0047 : Tree := (.leaf [o17x3477])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0050 : Tree := (.leaf [o17x3477])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0051 : Tree := (.split [o17x3269, o17x3368, o17x3480,
    o17x3371, o17x3455, o17x3486, o17x3467, o17x3505,
   o17x3487] q17x4f1_part_0047 q17x4f1_part_0048 q17x4f1_part_0049 q17x4f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0052 : Tree := (.split [o17x3411, o17x3501, o17x3451,
    o17x3502, o17x3474, o17x3414, o17x3415, o17x3416,
   o17x3417, o17x3420, o17x3421, o17x3454, o17x3464, o17x3494, o17x3495, o17x3476, o17x3425,
   o17x3478, o17x3458, o17x3479, o17x3465, o17x3460, o17x3462, o17x3463, o17x3503, o17x3468,
   o17x3433] q17x4f1_part_0036 q17x4f1_part_0041 q17x4f1_part_0046 q17x4f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0053 : Tree := (.split [o17x3378, o17x3379, o17x3380,
    o17x3381, o17x3382, o17x3383, o17x3384, o17x3385,
   o17x3386, o17x3387, o17x3388, o17x3389, o17x3390, o17x3391, o17x3392, o17x3393, o17x3394,
   o17x3395, o17x3396, o17x3397, o17x3398, o17x3399, o17x3400, o17x3401, o17x3402, o17x3403,
   o17x3404, o17x3405, o17x3406, o17x3407, o17x3408, o17x3409, o17x3410] q17x4f1_part_0017
    q17x4f1_part_0030 q17x4f1_part_0031 q17x4f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0054 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0055 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0056 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0057 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0058 : Tree := (.split [o17x3435, o17x3378, o17x3379,
    o17x3439, o17x3511, o17x3470, o17x3471, o17x3417,
   o17x3512, o17x3513, o17x3514, o17x3482, o17x3515, o17x3485, o17x3516, o17x3517, o17x3457,
   o17x3518, o17x3519, o17x3520, o17x3425, o17x3521, o17x3448, o17x3522, o17x3461, o17x3523,
   o17x3524] q17x4f1_part_0054 q17x4f1_part_0055 q17x4f1_part_0056 q17x4f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0059 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0060 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0061 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0062 : Tree := (.leaf [o17x3231, o17x3560, o17x3210])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0063 : Tree := (.leaf [o17x3436,o17x3231,o17x3301,o17x3561])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0064 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0065 : Tree := (.leaf [o17x3231,o17x3301,o17x3560,o17x3561])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0066 : Tree := (.split [o17x3285, o17x3557, o17x3417,
    o17x3362, o17x3507, o17x3184, o17x3558, o17x3559] q17x4f1_part_0062 q17x4f1_part_0063
    q17x4f1_part_0064 q17x4f1_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0067 : Tree := (.split [o17x3375, o17x3539, o17x3480,
    o17x3540,
   o17x3481, o17x3541, o17x3473, o17x3152, o17x3542, o17x3232, o17x3543, o17x3544, o17x3482,
   o17x3444, o17x3486, o17x3545, o17x3546, o17x3547, o17x3548, o17x3549, o17x3550, o17x3551,
   o17x3552, o17x3553, o17x3554, o17x3487, o17x3555, o17x3556, o17x3468] q17x4f1_part_0059
    q17x4f1_part_0060 q17x4f1_part_0061 q17x4f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0068 : Tree := (.leaf [o17x3578])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0069 : Tree := (.leaf [o17x3555])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0071 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0072 : Tree := (.split [o17x3411, o17x3539, o17x3574,
    o17x3285, o17x3473,
   o17x3575, o17x3576, o17x3577] q17x4f1_part_0068 q17x4f1_part_0069 q17x4f1_part_0070
    q17x4f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0073 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0074 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0075 : Tree := (.leaf [o17x3368])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0076 : Tree := (.leaf [o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0077 : Tree := (.split
    [o17x3269,o17x3273,o17x3371,o17x3509,o17x3575,o17x3579] q17x4f1_part_0073 q17x4f1_part_0074
    q17x4f1_part_0075 q17x4f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0078 : Tree := (.leaf [o17x3450, o17x3285, o17x3481,
    o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0079 : Tree := (.leaf [o17x3269,o17x3509,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0080 : Tree := (.leaf [o17x3450])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0081 : Tree := (.leaf [o17x3269,o17x3539,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0082 : Tree := (.split [o17x3411, o17x3273, o17x3574,
    o17x3473, o17x3580, o17x3401, o17x3577, o17x3581] q17x4f1_part_0078 q17x4f1_part_0079
    q17x4f1_part_0080 q17x4f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0083 : Tree := (.leaf [o17x3269,o17x3488,o17x3539,o17x3349])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0084 : Tree := (.split [o17x3145, o17x3381, o17x3480,
    o17x3383, o17x3484, o17x3387, o17x3417, o17x3362,
   o17x3389, o17x3562, o17x3543, o17x3563, o17x3506, o17x3486, o17x3394, o17x3395, o17x3564,
   o17x3565, o17x3464, o17x3545, o17x3425, o17x3566, o17x3398, o17x3507, o17x3478, o17x3567,
   o17x3568, o17x3569, o17x3406, o17x3570, o17x3552, o17x3571, o17x3554, o17x3487, o17x3468,
   o17x3572, o17x3433, o17x3573] q17x4f1_part_0072 q17x4f1_part_0077 q17x4f1_part_0082
    q17x4f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0085 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0086 : Tree := (.leaf [o17x3436, o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0087 : Tree := (.leaf [o17x3484,o17x3569,o17x3430])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0088 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0089 : Tree := (.leaf [o17x3540,o17x3484,o17x3376,o17x3569])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0090 : Tree := (.split [o17x3378, o17x3381, o17x3387,
    o17x3389, o17x3395, o17x3464, o17x3478, o17x3580,
   o17x3487, o17x3468] q17x4f1_part_0086 q17x4f1_part_0087 q17x4f1_part_0088 q17x4f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0091 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0092 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0093 : Tree := (.leaf [o17x3285,o17x3569])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0094 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0095 : Tree := (.leaf [o17x3436,o17x3285,o17x3550,o17x3551])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0096 : Tree := (.split [o17x3539, o17x3381, o17x3540,
    o17x3152, o17x3387, o17x3542, o17x3232, o17x3570,
   o17x3552, o17x3487, o17x3468] q17x4f1_part_0092 q17x4f1_part_0093 q17x4f1_part_0094
    q17x4f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0097 : Tree := (.split [o17x3145, o17x3411, o17x3574,
    o17x3450, o17x3481, o17x3473, o17x3383, o17x3417,
   o17x3421, o17x3482, o17x3444, o17x3582, o17x3393, o17x3565, o17x3425, o17x3398, o17x3583,
   o17x3584, o17x3401, o17x3577, o17x3406] q17x4f1_part_0085 q17x4f1_part_0090 q17x4f1_part_0091
    q17x4f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0098 : Tree := (.leaf [o17x3231])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0099 : Tree := (.leaf [o17x3269,o17x3488])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0100 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0101 : Tree := (.leaf [o17x3269,o17x3560])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0102 : Tree := (.split [o17x3542, o17x3587, o17x3544,
    o17x3360, o17x3588,
   o17x3184, o17x3551] q17x4f1_part_0098 q17x4f1_part_0099 q17x4f1_part_0100 q17x4f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0103 : Tree := (.leaf [o17x3269,o17x3488,o17x3349])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0104 : Tree := (.leaf [o17x3269,o17x3551])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0105 : Tree := (.leaf [o17x3269,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0106 : Tree := (.leaf [o17x3574,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0107 : Tree := (.leaf [o17x3269,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0108 : Tree := (.split [o17x3488,o17x3544,o17x3569]
    q17x4f1_part_0104 q17x4f1_part_0105 q17x4f1_part_0106 q17x4f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0109 : Tree := (.leaf [o17x3269,o17x3488,o17x3575])
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0110 : Tree := (.split [o17x3145, o17x3539, o17x3301,
    o17x3381, o17x3480, o17x3285, o17x3473, o17x3152,
   o17x3417, o17x3362, o17x3562, o17x3543, o17x3578, o17x3506, o17x3486, o17x3151, o17x3546,
   o17x3576, o17x3507, o17x3567, o17x3561, o17x3585, o17x3586, o17x3552, o17x3553, o17x3554,
   o17x3487, o17x3468, o17x3581] q17x4f1_part_0102 q17x4f1_part_0103 q17x4f1_part_0108
    q17x4f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0111 : Tree := (.split [o17x3525, o17x3412, o17x3451,
    o17x3502, o17x3474, o17x3441, o17x3415, o17x3442,
   o17x3416, o17x3418, o17x3419, o17x3420, o17x3526, o17x3390, o17x3443, o17x3475, o17x3422,
   o17x3527, o17x3528, o17x3467, o17x3529, o17x3397, o17x3446, o17x3530, o17x3477, o17x3447,
   o17x3531, o17x3458, o17x3532, o17x3533, o17x3534, o17x3535, o17x3536, o17x3472, o17x3537,
   o17x3462, o17x3538, o17x3524, o17x3434] q17x4f1_part_0067 q17x4f1_part_0084 q17x4f1_part_0097
    q17x4f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x4f1_part_0112 : Tree := (.split [] q17x4f1_part_0000 q17x4f1_part_0053
    q17x4f1_part_0058 q17x4f1_part_0111)

/-- Generated certificate tree. -/
noncomputable def q17x4f1 : Tree := q17x4f1_part_0112
theorem okq17x4f1 : (covered 17 dirs17 (2, 1, 4) (-1, 0, 0) (0, 1, 1) q17x4f1 |||
  (sunMask% [
      "62z11/8802z21/142z13/420001z217/1z142/140000000008z57/c2400000000200009z347/10",
      "0000000060000004z15/204004z113/8z27/248z21/2z102/2200a00000008z13/108z18/4z115",
      "/8z312/2001z11/8z87/2040400000004z13/8z253/800000014001z242/400000002z26/8802z",
      "22/54081000000001000000a001z13/a0008z170/2z351/104z10/2z404/100"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
