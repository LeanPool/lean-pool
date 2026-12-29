/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x6f4` for the tripleq17x6face4 case. -/
noncomputable def q17x6f4 : Tree :=
  (.split [] (.split [o17x3142, o17x3768, o17x3066, o17x4346, o17x3105, o17x4285, o17x3223,
    o17x3557, o17x4412, o17x4288, o17x3109, o17x3205, o17x3266, o17x3117, o17x4292, o17x3603,
    o17x3232, o17x4424, o17x3578, o17x4428, o17x4486, o17x4476, o17x3772, o17x4277, o17x3765,
    o17x3692, o17x3774, o17x4493, o17x4322, o17x3700, o17x3716, o17x4300, o17x4547, o17x4631,
    o17x3100] (.split [o17x4301, o17x3104, o17x4303, o17x3065, o17x3108, o17x4369, o17x4268,
    o17x3110, o17x4307, o17x4427, o17x4289, o17x4290, o17x3207, o17x4271, o17x4485, o17x4293,
    o17x4294, o17x3214, o17x4507, o17x4482] (.split [o17x4267, o17x3183] (.leaf [])
 (.leaf [])
 (.leaf [o17x4345])
 (.leaf []))
 (.split [o17x4267,o17x3152,o17x3582] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x4345,o17x4267])
 (.split [o17x4345] (.leaf [o17x4267])
 (.leaf [o17x4267])
 (.leaf [o17x4267])
 (.leaf [o17x4267])))
 (.split [o17x3104, o17x3237, o17x4303, o17x3065, o17x4337, o17x3143, o17x4284, o17x4266,
   o17x3152, o17x4268, o17x4427, o17x4289, o17x3207, o17x4271, o17x4293, o17x3582, o17x3083,
   o17x3087, o17x3214, o17x4276, o17x4507] (.split [o17x4301, o17x4267, o17x4307, o17x4485,
   o17x4334, o17x4545] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x4330,o17x4423,o17x4331,o17x4267,o17x3349])
 (.split [o17x4301,o17x4345,o17x4510,o17x4307,o17x4485,o17x4545] (.leaf [o17x4267])
 (.leaf [o17x4267])
 (.leaf [])
 (.leaf [o17x3778]))
 (.split [o17x4301,o17x4330,o17x3778,o17x4629] (.leaf [o17x4331])
 (.leaf [o17x4331])
 (.leaf [o17x4345])
 (.leaf [o17x4331])))
 (.split [o17x4301, o17x3104, o17x4345, o17x4510, o17x3779, o17x4307, o17x4289, o17x4290,
   o17x4489, o17x3207, o17x4485, o17x4293, o17x4294, o17x3604, o17x3605, o17x3214, o17x4632,
   o17x3672, o17x3373, o17x4507, o17x4482, o17x4633, o17x4499, o17x3434] (.split [o17x3065,
   o17x3645] (.leaf [o17x4303, o17x3110])
 (.leaf [o17x4303,o17x4268,o17x3110])
 (.leaf [])
 (.leaf [o17x4303,o17x4511]))
 (.split [o17x4303,o17x3065,o17x4369,o17x4634] (.leaf [o17x4268])
 (.leaf [o17x4268])
 (.leaf [o17x4511])
 (.leaf [o17x4268]))
 (.split [o17x3589,o17x3669,o17x4341,o17x4511] (.leaf [o17x4398,o17x3645])
 (.leaf [o17x4303,o17x3065,o17x3645])
 (.leaf [o17x4625,o17x4398,o17x4512])
 (.leaf [o17x4303,o17x4625,o17x4635]))
 (.split [o17x4303,o17x4427,o17x4511,o17x4635,o17x4562] (.leaf [o17x3065,o17x4369])
 (.leaf [o17x3375,o17x3065,o17x4369])
 (.leaf [o17x3375,o17x4543])
 (.leaf [o17x3375,o17x4543])))
 (.split [o17x4301, o17x4303, o17x4345, o17x3143, o17x4510, o17x3778, o17x3152, o17x4369,
   o17x3779, o17x4634, o17x4307, o17x4427, o17x4289, o17x4485, o17x3757, o17x4635, o17x3373,
   o17x4562] (.leaf [o17x3065, o17x4268, o17x4489, o17x3207, o17x4271, o17x4293, o17x3582])
 (.leaf [o17x3375,o17x3104,o17x3065,o17x4337,o17x3207,o17x4271,o17x4545])
 (.leaf [o17x3375,o17x3065,o17x4543,o17x4489,o17x3214,o17x4511,o17x3572])
 (.split [o17x3375,o17x4337,o17x4489,o17x3582,o17x3214] (.leaf [o17x3104])
 (.leaf [o17x3753])
 (.leaf [o17x3065])
 (.leaf [o17x3753]))))
 (.split [o17x4423, o17x4548, o17x4337, o17x3143, o17x3371, o17x4266, o17x4288, o17x4347,
   o17x4268, o17x4490, o17x3266, o17x3116, o17x4421, o17x4559, o17x4560, o17x4414, o17x3634,
   o17x3781, o17x3582, o17x4636, o17x3326, o17x3782, o17x3351, o17x4422, o17x3800, o17x4480,
   o17x3765, o17x3561, o17x4405, o17x4350, o17x4557, o17x4372, o17x4547, o17x4420, o17x4618]
   (.split [o17x4330, o17x3237, o17x4331, o17x4303, o17x3066, o17x4346, o17x3105, o17x3138,
   o17x3223, o17x3152, o17x3779, o17x4427, o17x3207, o17x4271, o17x3349, o17x4424, o17x3784,
   o17x4348, o17x4392, o17x4417, o17x3097] (.leaf [o17x3104, o17x3142, o17x3065, o17x3155,
   o17x4293])
 (.split [o17x3375,o17x3155,o17x3778,o17x4425,o17x3757,o17x3548] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x3375,o17x3104,o17x3541,o17x4307] (.leaf [o17x3065])
 (.leaf [o17x3301])
 (.leaf [o17x3301])
 (.leaf [o17x3301]))
 (.split [o17x3375,o17x3301,o17x3438,o17x3778,o17x3757,o17x3548] (.leaf [o17x3155])
 (.leaf [o17x3155])
 (.leaf [o17x4307])
 (.leaf [])))
 (.split [o17x3375, o17x4330, o17x3237, o17x4331, o17x3223, o17x4351, o17x3778, o17x3152,
   o17x3779, o17x3157, o17x4309, o17x3207, o17x4271, o17x3349, o17x3757, o17x3372, o17x3562,
   o17x3784, o17x3546, o17x3284] (.split [o17x3155, o17x4427, o17x4424] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x3155,o17x4374] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x3301]))
 (.split [o17x3301] (.leaf [o17x3155])
 (.leaf [o17x3155])
 (.leaf [o17x3155])
 (.leaf [o17x3155]))
 (.leaf [o17x3301,o17x3155]))
 (.split [o17x3375, o17x3237, o17x3301, o17x4346, o17x3438, o17x3280, o17x3778, o17x3152,
   o17x3779, o17x4307, o17x3157, o17x4427, o17x4289, o17x4485, o17x3757, o17x3609, o17x4475,
   o17x4637] (.leaf [o17x4301, o17x4330, o17x4331, o17x3066, o17x3207, o17x4271, o17x3548])
 (.leaf [o17x4331,o17x3223,o17x3207,o17x4271,o17x3349,o17x3753,o17x4424])
 (.split [o17x4301,o17x3066,o17x3753,o17x4424,o17x4417] (.leaf [o17x4489])
 (.leaf [o17x4330])
 (.leaf [o17x4489])
 (.leaf [o17x4331]))
 (.leaf [o17x4301,o17x4331,o17x3415,o17x3753,o17x4638,o17x4417]))
 (.split [o17x3375, o17x4330, o17x3301, o17x3438, o17x4567, o17x3779, o17x4289, o17x4564,
   o17x4271, o17x3349, o17x3757, o17x3372, o17x3753, o17x4619, o17x4475, o17x3784, o17x3546,
   o17x4639, o17x3790, o17x4583, o17x4417, o17x4640, o17x4604] (.split [o17x3237, o17x4331,
   o17x3280, o17x3157] (.leaf [o17x3223])
 (.leaf [o17x3223])
 (.leaf [o17x3223])
 (.leaf [o17x3487]))
 (.split [o17x4331,o17x4403] (.leaf [o17x3237,o17x3223,o17x4351])
 (.leaf [o17x3237,o17x4351])
 (.leaf [o17x3237,o17x3487])
 (.leaf []))
 (.split [o17x3237,o17x3152,o17x3609,o17x4637,o17x3487] (.leaf [o17x4301,o17x4331,o17x3157])
 (.leaf [o17x4331,o17x3157])
 (.leaf [o17x4301,o17x3415])
 (.leaf [o17x4301,o17x3415]))
 (.split [o17x4594,o17x4550,o17x3274,o17x3487] (.leaf [o17x3237,o17x4331,o17x4403])
 (.leaf [o17x3293,o17x4403])
 (.leaf [o17x3237,o17x3441,o17x4637])
 (.leaf [o17x3293,o17x3441,o17x3545]))))
 (.split [o17x3375, o17x4423, o17x4548, o17x3143, o17x4510, o17x3438, o17x4543, o17x3109,
   o17x4427, o17x4559, o17x3526, o17x3210, o17x3421, o17x3122, o17x4475, o17x3786, o17x3787,
   o17x4584, o17x4641, o17x4642, o17x4643, o17x4479, o17x4511, o17x3791, o17x4483, o17x4631,
   o17x4538, o17x4623] (.split [o17x4301, o17x4345, o17x3066, o17x3105, o17x3138, o17x4625,
   o17x3779, o17x4307, o17x4290, o17x4489, o17x3604, o17x4428, o17x4644, o17x4480, o17x4537,
   o17x3128, o17x4300] (.split [o17x4412, o17x3214] (.leaf [o17x4490])
 (.leaf [o17x4346])
 (.leaf [])
 (.leaf [o17x4346]))
 (.split [o17x4346,o17x4412] (.leaf [o17x3214])
 (.leaf [o17x3214])
 (.leaf [])
 (.leaf []))
 (.split [o17x4329,o17x3482] (.leaf [o17x4412])
 (.leaf [o17x4412])
 (.leaf [o17x4496])
 (.leaf []))
 (.split [o17x4346,o17x4329] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x4301, o17x4345, o17x4346, o17x3105, o17x4266, o17x3138, o17x3778, o17x3152,
   o17x3779, o17x3415, o17x4489, o17x4329, o17x4413, o17x4645] (.split [o17x4625] (.leaf
   [o17x4284])
 (.leaf [o17x4284])
 (.leaf [o17x4412])
 (.leaf [o17x4284]))
 (.split [o17x4284] (.leaf [o17x3753,o17x3214])
 (.leaf [o17x3753,o17x3214])
 (.leaf [o17x4625])
 (.leaf [o17x3753,o17x3487]))
 (.split [o17x4542] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x3487]))
 (.leaf [o17x4542,o17x3487]))
 (.split [o17x4345, o17x3480, o17x4542, o17x4402, o17x3105, o17x4285, o17x3540, o17x3589,
   o17x3614, o17x4489, o17x3513, o17x3604, o17x3482, o17x3696, o17x4621, o17x4524, o17x3683,
   o17x4637, o17x4646, o17x3797, o17x3517, o17x3400, o17x4537, o17x4300, o17x4544] (.split
   [o17x4301, o17x3779, o17x4480] (.leaf [o17x3377])
 (.leaf [o17x3377])
 (.leaf [o17x3377])
 (.leaf [o17x3377]))
 (.split [o17x4301,o17x3779,o17x4329,o17x4480] (.leaf [])
 (.leaf [o17x4266])
 (.leaf [o17x3377])
 (.leaf [o17x3377]))
 (.leaf [o17x3377])
 (.leaf [o17x3377]))
 (.split [o17x4301, o17x3480, o17x4542, o17x4346, o17x3105, o17x3778, o17x3152, o17x3779,
   o17x3415, o17x4329, o17x4413, o17x3209, o17x4340, o17x3428, o17x3400] (.split [o17x4345,
   o17x4266] (.leaf [])
 (.leaf [o17x3487])
 (.leaf [o17x3524])
 (.leaf [o17x3487]))
 (.leaf [o17x4345,o17x4266,o17x3487])
 (.leaf [o17x3377])
 (.split [o17x3487] (.leaf [o17x4345,o17x4266])
 (.leaf [o17x4266])
 (.leaf [o17x3377])
 (.leaf [o17x3377]))))
 (.split [o17x4301, o17x3142, o17x3768, o17x4346, o17x4510, o17x3438, o17x3152, o17x3415,
   o17x4421, o17x4647, o17x4329, o17x3603, o17x4335, o17x4645, o17x3800, o17x3507, o17x3714,
   o17x3791, o17x3373, o17x4648, o17x4649, o17x3631, o17x4650, o17x3374, o17x3559, o17x3407,
   o17x3487, o17x4623] (.split [o17x3375, o17x3301, o17x3143, o17x4284, o17x3105, o17x4266,
   o17x3778, o17x4543, o17x4427, o17x4289, o17x3209, o17x3753, o17x3421] (.split [o17x3138]
   (.leaf [o17x4489, o17x4511])
 (.leaf [o17x4489,o17x4417])
 (.leaf [o17x4489,o17x4511])
 (.leaf [o17x3441]))
 (.split [o17x3441] (.leaf [o17x3138])
 (.leaf [o17x3138])
 (.leaf [o17x3138])
 (.leaf [o17x3116]))
 (.leaf [o17x3480,o17x4511])
 (.split [o17x3480] (.leaf [])
 (.leaf [])
 (.leaf [o17x4511])
 (.leaf [])))
 (.split [o17x3375, o17x3301, o17x3285, o17x4284, o17x4266, o17x4567, o17x3441, o17x4289,
   o17x4564, o17x3753, o17x3562, o17x3326, o17x3561, o17x3716, o17x3176, o17x4651] (.split
   [o17x3143, o17x3116] (.leaf [o17x4417])
 (.leaf [o17x4417])
 (.leaf [])
 (.leaf []))
 (.split [o17x3116,o17x4417] (.leaf [o17x3143])
 (.leaf [o17x3557])
 (.leaf [o17x3143])
 (.leaf []))
 (.split [o17x3143,o17x3210] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x3210,o17x4446] (.leaf [o17x3116])
 (.leaf [o17x3116])
 (.leaf [])
 (.leaf [o17x4574])))
 (.split [o17x3375, o17x3480, o17x4542, o17x3143, o17x4266, o17x4543, o17x4307, o17x4427,
   o17x4289, o17x4413, o17x3209, o17x3210, o17x3506, o17x4652, o17x4470] (.leaf [o17x3301,
   o17x3105, o17x4511])
 (.split [o17x3301,o17x3105] (.leaf [o17x4511])
 (.leaf [])
 (.leaf [o17x4511])
 (.leaf [o17x4451]))
 (.split [o17x4511] (.leaf [o17x3105])
 (.leaf [o17x3301,o17x3105])
 (.leaf [o17x4455])
 (.leaf [o17x4455]))
 (.leaf [o17x4455]))
 (.split [o17x3301, o17x3480, o17x4542, o17x3285, o17x3371, o17x4266, o17x4567, o17x4580,
   o17x4550, o17x4564, o17x4444, o17x3753, o17x3696, o17x4446, o17x4621, o17x3531, o17x3561,
   o17x4572, o17x4615, o17x4635, o17x3535, o17x4628, o17x4454, o17x3497, o17x4470] (.split
   [o17x3375, o17x4594, o17x3210, o17x3716] (.leaf [o17x3105])
 (.leaf [])
 (.leaf [o17x4455])
 (.leaf [o17x4455]))
 (.split [o17x3375,o17x4594,o17x3716] (.leaf [o17x4455])
 (.leaf [o17x4455])
 (.leaf [o17x4455])
 (.leaf [o17x4455]))
 (.leaf [o17x4455])
 (.leaf [o17x4455]))))
theorem okq17x6f4 : (covered 17 dirs17 (3, 0, 1) (0, 0, 1) (1, 1, 0) q17x6f4 |||
  (sunMask% [
      "810000002z97/2z1036/112z10/8z20/681028101020000004z59/a00000004z72/81z10/4z173",
      "/1c01000018022008004z369/408z15/4z19/206z15/2z95/64084810204000000004z52/19400",
      "00012800a000000002z62/48002z73/100000020008z25/1008z113/1z75/1z12/404z97/42z36",
      "/4008002z23/2080000001z38/4z342/102z12/8z251/1z68/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
