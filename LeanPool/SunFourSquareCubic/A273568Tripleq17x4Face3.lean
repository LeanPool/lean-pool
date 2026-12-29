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
noncomputable def q17x4f3 : Tree :=
  (.split [] (.split [o17x3236, o17x3291, o17x3295, o17x3484, o17x3357, o17x3362, o17x3372,
    o17x3562, o17x3358, o17x3563, o17x3121, o17x3376, o17x3245, o17x3259, o17x3711, o17x3476,
    o17x3576, o17x3712, o17x3169, o17x3713, o17x3714, o17x3196, o17x3304, o17x3373, o17x3715,
    o17x3348, o17x3307, o17x3716, o17x3559, o17x3717, o17x3308, o17x3366, o17x3718] (.split
    [o17x3269, o17x3063, o17x3345, o17x3155, o17x3371, o17x3106, o17x3190, o17x3286, o17x3287,
    o17x3266, o17x3139, o17x3611, o17x3198, o17x3587, o17x3073, o17x3076, o17x3160, o17x3634,
    o17x3079, o17x3206, o17x3719, o17x3351, o17x3233, o17x3354, o17x3720, o17x3374, o17x3193,
    o17x3364, o17x3365, o17x3133, o17x3572, o17x3102] (.leaf [o17x3375, o17x3103])
 (.leaf [o17x3375,o17x3272])
 (.leaf [o17x3375,o17x3272])
 (.leaf [o17x3375,o17x3103]))
 (.split [o17x3269, o17x3272, o17x3273, o17x3063, o17x3285, o17x3202, o17x3190, o17x3241,
   o17x3286, o17x3500, o17x3076, o17x3160, o17x3346, o17x3206, o17x3719, o17x3081, o17x3233,
   o17x3215, o17x3721, o17x3193] (.leaf [o17x3368, o17x3155])
 (.leaf [o17x3107,o17x3299,o17x3300])
 (.leaf [o17x3368,o17x3483])
 (.leaf [o17x3368,o17x3483]))
 (.split [o17x3269, o17x3272, o17x3488, o17x3273, o17x3286, o17x3474, o17x3483, o17x3722,
   o17x3723, o17x3356] (.split [o17x3063, o17x3500, o17x3720, o17x3374] (.leaf [o17x3375])
 (.leaf [o17x3233])
 (.leaf [o17x3375])
 (.leaf [o17x3375]))
 (.split [o17x3063,o17x3241,o17x3500,o17x3233] (.leaf [o17x3346])
 (.leaf [o17x3346])
 (.leaf [o17x3346])
 (.leaf []))
 (.split [o17x3292, o17x3202, o17x3241, o17x3500, o17x3724, o17x3725, o17x3467, o17x3726] (.leaf
   [o17x3063])
 (.leaf [o17x3063])
 (.leaf [o17x3389,o17x3296])
 (.leaf [o17x3375]))
 (.leaf [o17x3375]))
 (.split [o17x3375, o17x3488, o17x3063, o17x3525, o17x3290, o17x3301, o17x3266, o17x3572] (.leaf
   [o17x3103])
 (.split [o17x3354,o17x3102] (.leaf [o17x3155,o17x3138,o17x3087,o17x3303])
 (.leaf [o17x3272])
 (.leaf [o17x3272])
 (.leaf [o17x3116]))
 (.split [o17x3398] (.leaf [o17x3438,o17x3116])
 (.leaf [o17x3272])
 (.leaf [o17x3272])
 (.leaf [o17x3438,o17x3394,o17x3727,o17x3728]))
 (.split [o17x3438,o17x3116,o17x3326,o17x3728] (.leaf [o17x3103])
 (.leaf [o17x3103])
 (.leaf [])
 (.leaf [o17x3103]))))
 (.split [o17x3269, o17x3272, o17x3273, o17x3285, o17x3292, o17x3202, o17x3241, o17x3295,
   o17x3500, o17x3267, o17x3729, o17x3506, o17x3376, o17x3296, o17x3575, o17x3424, o17x3233,
   o17x3723, o17x3299, o17x3305, o17x3730] (.split [o17x3236, o17x3237, o17x3189, o17x3286,
   o17x3144, o17x3346, o17x3121, o17x3321, o17x3081] (.leaf [o17x3107, o17x3076, o17x3562,
   o17x3563, o17x3300, o17x3193])
 (.split [o17x3137,o17x3069,o17x3562,o17x3297,o17x3193] (.leaf [])
 (.leaf [o17x3304])
 (.leaf [o17x3488])
 (.leaf [o17x3488]))
 (.split [o17x3488,o17x3297,o17x3476] (.leaf [o17x3239])
 (.leaf [o17x3239])
 (.leaf [o17x3493])
 (.leaf [o17x3474]))
 (.leaf [o17x3488,o17x3076,o17x3562,o17x3213]))
 (.split [o17x3236, o17x3189, o17x3155, o17x3414, o17x3363, o17x3203, o17x3081, o17x3297,
   o17x3298, o17x3304] (.leaf [o17x3237, o17x3239, o17x3069, o17x3316, o17x3193])
 (.leaf [o17x3488,o17x3237,o17x3239,o17x3504])
 (.split [o17x3488,o17x3495,o17x3504,o17x3399] (.leaf [o17x3237,o17x3239])
 (.leaf [o17x3237,o17x3239])
 (.leaf [])
 (.leaf []))
 (.split [o17x3488,o17x3237,o17x3504] (.leaf [o17x3239])
 (.leaf [o17x3239])
 (.leaf [])
 (.leaf [])))
 (.split [o17x3488, o17x3189, o17x3155, o17x3371, o17x3414, o17x3493, o17x3495, o17x3298,
   o17x3731, o17x3732, o17x3399, o17x3465, o17x3355, o17x3733] (.split [o17x3203] (.leaf
   [o17x3237, o17x3474])
 (.leaf [])
 (.leaf [o17x3474,o17x3386])
 (.leaf [o17x3474,o17x3386,o17x3476]))
 (.split [o17x3203] (.leaf [])
 (.leaf [])
 (.leaf [o17x3386])
 (.leaf [o17x3386]))
 (.split [o17x3386] (.leaf [o17x3474,o17x3203])
 (.leaf [o17x3203])
 (.leaf [o17x3474])
 (.leaf [o17x3474,o17x3203]))
 (.split [o17x3474,o17x3386,o17x3203] (.leaf [o17x3476])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x3476,o17x3734])))
 (.split [o17x3488, o17x3371, o17x3474, o17x3563, o17x3735, o17x3493, o17x3736, o17x3476] (.split
   [o17x3236, o17x3286, o17x3203, o17x3562, o17x3346] (.leaf [o17x3063])
 (.leaf [o17x3237])
 (.leaf [o17x3414,o17x3724,o17x3399])
 (.leaf [o17x3063]))
 (.split [o17x3236,o17x3414,o17x3203,o17x3399] (.leaf [o17x3237])
 (.leaf [o17x3237])
 (.leaf [o17x3386,o17x3248])
 (.leaf [o17x3237]))
 (.split [o17x3414, o17x3724, o17x3731, o17x3399, o17x3737, o17x3465, o17x3355] (.leaf [o17x3203,
   o17x3734])
 (.leaf [o17x3203,o17x3248])
 (.leaf [o17x3734])
 (.leaf [o17x3734]))
 (.split [o17x3724, o17x3399, o17x3734, o17x3465, o17x3733] (.leaf [o17x3236, o17x3286, o17x3389,
   o17x3346])
 (.leaf [o17x3236,o17x3286,o17x3414])
 (.leaf [o17x3414,o17x3389,o17x3731,o17x3737])
 (.leaf [o17x3236,o17x3286,o17x3389]))))
 (.split [o17x3269, o17x3273, o17x3738, o17x3258, o17x3501, o17x3371, o17x3474, o17x3414,
   o17x3489, o17x3509, o17x3278, o17x3417, o17x3739, o17x3372, o17x3358, o17x3563, o17x3492,
   o17x3466, o17x3493, o17x3725, o17x3395, o17x3456, o17x3740, o17x3494, o17x3495, o17x3741,
   o17x3424, o17x3399, o17x3742, o17x3743, o17x3465, o17x3744, o17x3745, o17x3571, o17x3746,
   o17x3747] (.split [o17x3488, o17x3285, o17x3349, o17x3490, o17x3491, o17x3264, o17x3724,
   o17x3722, o17x3748, o17x3476, o17x3723, o17x3734, o17x3348, o17x3497, o17x3737, o17x3254,
   o17x3749] (.split [o17x3272, o17x3292, o17x3202, o17x3389, o17x3735, o17x3376] (.leaf
   [o17x3444, o17x3546])
 (.leaf [o17x3546,o17x3733])
 (.leaf [o17x3731,o17x3730])
 (.leaf [o17x3444,o17x3546]))
 (.split [o17x3292, o17x3202, o17x3287, o17x3500, o17x3244, o17x3735, o17x3376, o17x3731,
   o17x3730] (.leaf [o17x3272, o17x3389])
 (.leaf [o17x3272,o17x3750,o17x3355])
 (.leaf [o17x3389,o17x3392,o17x3464])
 (.leaf [o17x3272,o17x3389]))
 (.split [o17x3202, o17x3500, o17x3389, o17x3735, o17x3464, o17x3510, o17x3731] (.leaf [o17x3381,
   o17x3392, o17x3751])
 (.leaf [o17x3292,o17x3287,o17x3392])
 (.leaf [o17x3381,o17x3752,o17x3562,o17x3392])
 (.leaf [o17x3381,o17x3562,o17x3392]))
 (.split [o17x3381,o17x3202,o17x3389,o17x3562,o17x3731,o17x3751] (.leaf [o17x3525])
 (.leaf [o17x3735,o17x3510])
 (.leaf [o17x3480,o17x3753,o17x3510])
 (.leaf [o17x3525,o17x3510])))
 (.split [o17x3488, o17x3451, o17x3202, o17x3752, o17x3287, o17x3500, o17x3729, o17x3244,
   o17x3350, o17x3735, o17x3454, o17x3296, o17x3722, o17x3731, o17x3750, o17x3305, o17x3497,
   o17x3730, o17x3254, o17x3749] (.split [o17x3292, o17x3349, o17x3392, o17x3376, o17x3298,
   o17x3476, o17x3734] (.leaf [o17x3272])
 (.leaf [o17x3272])
 (.leaf [o17x3272])
 (.leaf [o17x3464]))
 (.split [o17x3272,o17x3189,o17x3392,o17x3248] (.leaf [])
 (.leaf [])
 (.leaf [o17x3678])
 (.leaf [o17x3464]))
 (.split [o17x3272,o17x3392,o17x3464] (.leaf [o17x3376])
 (.leaf [o17x3219,o17x3189])
 (.leaf [])
 (.leaf [o17x3476]))
 (.split [o17x3349,o17x3392,o17x3464,o17x3476,o17x3734] (.leaf [o17x3292,o17x3376])
 (.leaf [o17x3272,o17x3376])
 (.leaf [o17x3272])
 (.leaf [o17x3381])))
 (.split [o17x3488, o17x3381, o17x3451, o17x3384, o17x3244, o17x3389, o17x3491, o17x3454,
   o17x3392, o17x3296, o17x3394, o17x3464, o17x3731, o17x3497, o17x3479, o17x3460, o17x3749,
   o17x3408] (.split [o17x3752, o17x3349, o17x3562, o17x3476, o17x3348] (.leaf [])
 (.leaf [o17x3202,o17x3730])
 (.leaf [o17x3754])
 (.leaf [o17x3754]))
 (.split [o17x3272,o17x3752,o17x3287] (.leaf [o17x3377])
 (.leaf [o17x3377])
 (.leaf [o17x3377])
 (.leaf [o17x3377]))
 (.leaf [o17x3377])
 (.split [o17x3378,o17x3379,o17x3420,o17x3476] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x3368, o17x3381, o17x3451, o17x3387, o17x3349, o17x3350, o17x3389, o17x3562,
   o17x3491, o17x3454, o17x3394, o17x3731, o17x3575, o17x3476, o17x3755, o17x3404, o17x3348,
   o17x3537, o17x3505, o17x3406, o17x3462] (.split [o17x3488, o17x3525, o17x3510] (.leaf
   [o17x3751])
 (.leaf [o17x3420,o17x3392,o17x3479,o17x3460])
 (.leaf [o17x3420,o17x3392,o17x3479,o17x3460])
 (.leaf [o17x3420,o17x3392,o17x3479]))
 (.split [o17x3488,o17x3480,o17x3420,o17x3392,o17x3510,o17x3479,o17x3460] (.leaf [o17x3379])
 (.leaf [])
 (.leaf [o17x3379])
 (.leaf [o17x3379]))
 (.split [o17x3378,o17x3379,o17x3420,o17x3392,o17x3510,o17x3479,o17x3460] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x3488,o17x3525,o17x3420,o17x3392,o17x3479,o17x3460] (.leaf [])
 (.leaf [o17x3510])
 (.leaf [])
 (.leaf []))))
 (.split [o17x3488, o17x3301, o17x3381, o17x3285, o17x3371, o17x3293, o17x3382, o17x3739,
   o17x3756, o17x3349, o17x3757, o17x3758, o17x3491, o17x3264, o17x3725, o17x3464, o17x3494,
   o17x3423, o17x3575, o17x3561, o17x3569, o17x3276, o17x3234, o17x3759, o17x3496, o17x3537,
   o17x3760, o17x3761, o17x3356, o17x3369, o17x3762, o17x3763, o17x3370, o17x3579, o17x3468]
   (.split [o17x3375, o17x3525, o17x3290, o17x3291, o17x3562, o17x3360, o17x3578, o17x3444,
   o17x3486, o17x3376, o17x3582, o17x3259, o17x3394, o17x3764, o17x3546, o17x3398, o17x3723,
   o17x3765, o17x3503, o17x3706] (.leaf [o17x3539, o17x3198, o17x3766])
 (.split [o17x3201,o17x3438,o17x3727] (.leaf [o17x3539])
 (.leaf [o17x3273])
 (.leaf [o17x3539])
 (.leaf [o17x3539]))
 (.leaf [o17x3539,o17x3766,o17x3727])
 (.leaf [o17x3539,o17x3766,o17x3235]))
 (.split [o17x3269, o17x3273, o17x3509, o17x3563, o17x3724, o17x3486, o17x3394, o17x3467,
   o17x3726, o17x3722, o17x3732, o17x3546, o17x3767, o17x3476, o17x3723, o17x3742, o17x3348,
   o17x3743, o17x3751, o17x3727, o17x3487, o17x3359] (.leaf [o17x3375, o17x3272])
 (.split [o17x3272, o17x3501, o17x3202, o17x3562, o17x3492, o17x3444, o17x3259, o17x3303,
   o17x3465] (.leaf [o17x3375])
 (.leaf [o17x3286,o17x3735])
 (.leaf [o17x3525,o17x3398])
 (.leaf [o17x3375]))
 (.split [o17x3525, o17x3738, o17x3480, o17x3501, o17x3753, o17x3562, o17x3519, o17x3398,
   o17x3571, o17x3706] (.leaf [o17x3768, o17x3202, o17x3259, o17x3303])
 (.leaf [o17x3202,o17x3444,o17x3303])
 (.leaf [o17x3145])
 (.leaf [o17x3145]))
 (.leaf [o17x3539,o17x3525,o17x3768,o17x3753,o17x3562]))
 (.split [o17x3269, o17x3273, o17x3525, o17x3480, o17x3412, o17x3451, o17x3509, o17x3390,
   o17x3562, o17x3486, o17x3394, o17x3467, o17x3545, o17x3519, o17x3397, o17x3398, o17x3769,
   o17x3535, o17x3465, o17x3727, o17x3571, o17x3487, o17x3503, o17x3706, o17x3433] (.leaf
   [o17x3145, o17x3539])
 (.leaf [o17x3145,o17x3539])
 (.leaf [o17x3145,o17x3387,o17x3447,o17x3434])
 (.leaf [o17x3145,o17x3539]))
 (.leaf [o17x3269, o17x3145, o17x3539, o17x3525, o17x3415, o17x3766, o17x3444, o17x3486,
   o17x3527, o17x3546, o17x3770, o17x3727])))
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
