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


/-- Subdivision tree `q19x4f3` for the tripleq19x4face3 case. -/
noncomputable def q19x4f3 : Tree :=
  (.split [] (.split [o19x3567, o19x3634, o19x3681, o19x3402, o19x3738, o19x3624, o19x3468,
    o19x3602, o19x3566, o19x3649, o19x4069, o19x3938, o19x3734, o19x3750, o19x3827, o19x3644,
    o19x4070, o19x3579, o19x3740, o19x3655, o19x4071, o19x3871, o19x4072, o19x3645, o19x3746,
    o19x3626, o19x3598, o19x3745, o19x3600, o19x3743, o19x4073, o19x4074, o19x4075, o19x3742]
    (.split [o19x3621, o19x3362, o19x3721, o19x3792, o19x3739, o19x3495, o19x3874, o19x3501,
    o19x3470, o19x3455, o19x3555, o19x3667, o19x3474, o19x3752, o19x3682, o19x4076, o19x4077,
    o19x3509, o19x3741, o19x4078, o19x3444, o19x3558, o19x3718] (.split [o19x3751, o19x3400]
    (.leaf [])
 (.leaf [o19x3747])
 (.leaf [o19x3747])
 (.leaf [o19x3747]))
 (.leaf [o19x3751,o19x3622])
 (.leaf [o19x3751,o19x3622])
 (.leaf [o19x3751,o19x3400,o19x3747]))
 (.split [o19x3621, o19x3622, o19x3623, o19x3362, o19x3679, o19x3563, o19x3752, o19x3377,
   o19x3509, o19x3444] (.leaf [o19x3747])
 (.split [o19x3583] (.leaf [o19x3747])
 (.leaf [o19x3604])
 (.leaf [o19x3747])
 (.leaf [o19x3747]))
 (.leaf [o19x3747])
 (.leaf [o19x3747]))
 (.split [o19x3621, o19x3622, o19x3856, o19x3623, o19x3913, o19x3792, o19x3495, o19x3752,
   o19x3475, o19x4079] (.leaf [o19x3362, o19x4080])
 (.leaf [o19x3362,o19x3509])
 (.split [] (.leaf [o19x3362,o19x4080])
 (.leaf [o19x3362,o19x3584])
 (.leaf [o19x3584])
 (.leaf [o19x3751]))
 (.leaf [o19x3751]))
 (.split [o19x3751, o19x3856, o19x3362, o19x3891, o19x3647, o19x3658, o19x3792, o19x3739,
   o19x3914, o19x3917, o19x3455] (.leaf [o19x3400])
 (.leaf [o19x3682,o19x4081])
 (.leaf [o19x3442,o19x4078])
 (.leaf [o19x3442,o19x3790])))
 (.split [o19x3621, o19x3622, o19x3623, o19x3624, o19x3635, o19x3649, o19x3650, o19x3651,
   o19x3663, o19x3501, o19x3918, o19x3752, o19x3475, o19x3655, o19x4082, o19x3844, o19x4078,
   o19x4083, o19x4084, o19x3873, o19x3584, o19x4085, o19x3743] (.split [o19x3567, o19x3568,
   o19x3681, o19x3602, o19x3679, o19x3644, o19x4070, o19x3578, o19x3579, o19x3377, o19x4086,
   o19x3509] (.leaf [o19x3739, o19x3645])
 (.leaf [o19x3569,o19x3625])
 (.split [o19x3856] (.leaf [o19x3625])
 (.leaf [o19x3625])
 (.leaf [o19x3625])
 (.leaf [o19x3645]))
 (.leaf [o19x3856,o19x3645]))
 (.split [o19x3567, o19x3648, o19x3366, o19x3569, o19x3572, o19x3469, o19x3625, o19x4023,
   o19x3575, o19x4087, o19x3659, o19x3375, o19x3578, o19x3579, o19x3654, o19x4072, o19x3509,
   o19x4088] (.leaf [o19x3568])
 (.leaf [o19x3856])
 (.leaf [o19x3856])
 (.leaf [o19x3856]))
 (.split [o19x3856, o19x3648, o19x3914, o19x3566, o19x3569, o19x4087, o19x3500, o19x3764,
   o19x3867, o19x3766, o19x3659, o19x3631, o19x4089, o19x3512] (.split [o19x3567, o19x3366,
   o19x3572, o19x3575] (.leaf [o19x3568])
 (.leaf [o19x3571])
 (.leaf [o19x3767])
 (.leaf [o19x3828]))
 (.split [o19x3366,o19x3572,o19x3575,o19x3767] (.leaf [o19x3567])
 (.leaf [o19x3567])
 (.leaf [])
 (.leaf []))
 (.split [o19x3575,o19x3803,o19x3767,o19x4090] (.leaf [o19x3828,o19x3759])
 (.leaf [o19x3572,o19x4091])
 (.leaf [o19x3828,o19x3759,o19x3859])
 (.leaf [o19x3828,o19x3759,o19x3859]))
 (.split [o19x3828,o19x3759,o19x4092] (.leaf [o19x4093])
 (.leaf [])
 (.leaf [o19x4093])
 (.leaf [o19x4093])))
 (.split [o19x3856, o19x3681, o19x3914, o19x3495, o19x3566, o19x4087, o19x3500, o19x4070,
   o19x3867, o19x3766, o19x3735, o19x4089] (.split [o19x3567, o19x3602] (.leaf [o19x3679])
 (.leaf [o19x3679])
 (.leaf [o19x3679])
 (.leaf [o19x3362,o19x3792]))
 (.split [o19x3602,o19x3569,o19x3861] (.leaf [o19x3568])
 (.leaf [o19x3568])
 (.leaf [o19x3375])
 (.leaf [o19x3568]))
 (.split [o19x3648,o19x3569,o19x3921] (.leaf [o19x3567])
 (.leaf [o19x3567])
 (.leaf [o19x3759])
 (.leaf [o19x3759]))
 (.split [o19x3792,o19x3569,o19x3720,o19x3872,o19x4094] (.leaf [o19x3602])
 (.leaf [o19x3602])
 (.leaf [o19x3556])
 (.leaf [o19x4095]))))
 (.split [o19x3621, o19x3623, o19x3868, o19x3594, o19x3828, o19x3857, o19x3914, o19x3758,
   o19x3566, o19x4093, o19x3663, o19x3870, o19x3918, o19x3503, o19x3752, o19x3921, o19x3867,
   o19x4096, o19x3861, o19x3844, o19x3616, o19x4097, o19x4098, o19x4099, o19x4100, o19x3865,
   o19x4101, o19x3780, o19x3725, o19x3589, o19x3632, o19x4102, o19x3618, o19x3911, o19x4103,
   o19x3742, o19x4104] (.split [o19x3856, o19x3681, o19x3913, o19x3826, o19x3569, o19x3501,
   o19x3941, o19x3841, o19x3576, o19x4087, o19x3475, o19x3504, o19x3854, o19x4105, o19x3872,
   o19x4106, o19x3907] (.split [o19x3622, o19x3738, o19x3650, o19x4095, o19x3642, o19x3584]
   (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x3624, o19x3759, o19x3650, o19x3651, o19x3859, o19x3763, o19x3500, o19x3638,
   o19x3929] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x3648, o19x3829, o19x3859, o19x3613, o19x3763, o19x3853, o19x4091, o19x4107] (.leaf
   [o19x4108])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x3757,o19x3829,o19x3859,o19x4108,o19x3853] (.leaf [o19x3891,o19x3642,o19x3912])
 (.leaf [o19x3648,o19x4107,o19x3638])
 (.leaf [o19x3817,o19x4107,o19x3839])
 (.leaf [o19x3891,o19x3815,o19x3817])))
 (.split [o19x3856, o19x3648, o19x3624, o19x3826, o19x3759, o19x3635, o19x3569, o19x3501,
   o19x3859, o19x3613, o19x3841, o19x3576, o19x4109, o19x3763, o19x4087, o19x4091, o19x4110,
   o19x4111, o19x4089, o19x4112, o19x4113, o19x3929] (.split [o19x3650, o19x3651] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x3622,o19x3650] (.leaf [])
 (.leaf [])
 (.leaf [o19x4041])
 (.leaf []))
 (.split [o19x3622,o19x3650] (.leaf [])
 (.leaf [o19x3545])
 (.leaf [o19x4029])
 (.leaf []))
 (.split [] (.leaf [o19x3650])
 (.leaf [o19x3622,o19x3650])
 (.leaf [o19x3622,o19x3650])
 (.leaf [])))
 (.split [o19x3856, o19x3757, o19x3648, o19x3829, o19x3826, o19x3569, o19x3859, o19x3613,
   o19x3841, o19x3824, o19x3862, o19x4110, o19x3771, o19x3851, o19x3774, o19x3839, o19x3783,
   o19x4112] (.split [o19x3869, o19x4087, o19x4107] (.leaf [])
 (.leaf [])
 (.leaf [o19x3754])
 (.leaf [o19x3754]))
 (.split [o19x3622,o19x4109,o19x4087,o19x4071] (.leaf [o19x3753])
 (.leaf [o19x3753])
 (.leaf [o19x3753])
 (.leaf [o19x3753]))
 (.leaf [o19x3753])
 (.leaf [o19x3754,o19x3755,o19x3869,o19x3809]))
 (.split [o19x3747, o19x3757, o19x3829, o19x3869, o19x3826, o19x3792, o19x3859, o19x3860,
   o19x3942, o19x3763, o19x3853, o19x3854, o19x3824, o19x3842, o19x3771, o19x4114, o19x3630,
   o19x4115] (.split [o19x3856, o19x3891, o19x3794, o19x3815, o19x3817, o19x4108] (.leaf
   [o19x3882])
 (.leaf [])
 (.leaf [o19x3814])
 (.leaf [o19x3814]))
 (.split [o19x3856, o19x3569, o19x3613, o19x4087, o19x4110, o19x4107, o19x3839] (.leaf [o19x3755,
   o19x3817])
 (.leaf [o19x3648,o19x3504])
 (.leaf [o19x3755,o19x3817])
 (.leaf [o19x3755,o19x3817]))
 (.split [o19x3754,o19x3755,o19x3794,o19x3815] (.leaf [])
 (.leaf [o19x3809])
 (.leaf [o19x3809])
 (.leaf [o19x3801]))
 (.leaf [o19x3856,o19x3891,o19x3814,o19x3794,o19x3815,o19x3817,o19x3613])))
 (.split [o19x3856, o19x3658, o19x3757, o19x3681, o19x3913, o19x3826, o19x3792, o19x3857,
   o19x4095, o19x3646, o19x3938, o19x3734, o19x4108, o19x3514, o19x3827, o19x3504, o19x3867,
   o19x3853, o19x4105, o19x3836, o19x4114, o19x3851, o19x3645, o19x3774, o19x3925, o19x3906,
   o19x4116, o19x4117, o19x3790] (.split [o19x3751, o19x3891, o19x3647, o19x3634, o19x3624,
   o19x3914, o19x3495, o19x3916, o19x3761, o19x3917, o19x3455, o19x4118, o19x4119, o19x3562]
   (.leaf [o19x3602, o19x4120])
 (.leaf [o19x3528])
 (.leaf [o19x3621,o19x3941])
 (.leaf [o19x3602,o19x3941,o19x4051]))
 (.split [o19x3621, o19x3623, o19x3914, o19x3495, o19x3650, o19x3760, o19x3663, o19x3501,
   o19x3761, o19x3941, o19x3503, o19x3475, o19x3854, o19x3844, o19x3872, o19x4078, o19x4121,
   o19x3745, o19x3780, o19x4122, o19x3725, o19x3589, o19x4123, o19x4124, o19x4125] (.leaf
   [o19x3751, o19x3622])
 (.split [o19x3622,o19x3738,o19x3649,o19x4069,o19x3644] (.leaf [o19x3751])
 (.leaf [o19x3584])
 (.leaf [o19x3891])
 (.leaf [o19x3751]))
 (.split [o19x3891,o19x3569,o19x3817,o19x3859,o19x3870,o19x3642] (.leaf [o19x3915])
 (.leaf [])
 (.leaf [o19x3450])
 (.leaf [o19x3450]))
 (.leaf [o19x3847,o19x3891,o19x3859,o19x4118]))
 (.split [o19x3621, o19x3623, o19x3891, o19x3828, o19x3869, o19x3794, o19x3815, o19x3663,
   o19x3817, o19x4126, o19x3870, o19x3761, o19x3860, o19x3802, o19x3854, o19x3834, o19x3835,
   o19x3824, o19x3844, o19x3872, o19x3865, o19x3589, o19x3910] (.leaf [o19x3450])
 (.leaf [o19x3450])
 (.leaf [o19x3450])
 (.leaf [o19x3450]))
 (.leaf [o19x3621, o19x3450, o19x3847, o19x3891, o19x3914, o19x3815, o19x3860, o19x3455,
   o19x3895, o19x3909])))
theorem okq19x4f3 : (covered 19 dirs19 (2, 1, 4) (0, -1, 0) (1, 0, 1) q19x4f3 |||
  (sunMask% [
      "2z11/8z65/208z26/8z12/2001z19/1z39/4z18/8z288/1z2219/8z400/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
