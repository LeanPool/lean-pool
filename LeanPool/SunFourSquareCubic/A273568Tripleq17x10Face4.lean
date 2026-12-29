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


/-- Subdivision tree `q17x10f4` for the tripleq17x10face4 case. -/
noncomputable def q17x10f4 : Tree :=
  (.split [] (.split [o17x5531, o17x3145, o17x3154, o17x5512, o17x5533, o17x3195, o17x5725,
    o17x3115, o17x3679, o17x5605, o17x3074, o17x3119, o17x5586, o17x5587, o17x3591, o17x3771,
    o17x3124, o17x6000, o17x5638, o17x3693, o17x3132, o17x5910, o17x6001, o17x5916, o17x3728]
    (.split [o17x3103, o17x5641, o17x3345, o17x5534, o17x3067, o17x3592, o17x3199, o17x5838,
    o17x5809, o17x5813, o17x3136] (.leaf [o17x5517])
 (.leaf [o17x5517])
 (.split [] (.leaf [o17x5517])
 (.leaf [o17x5517])
 (.leaf [])
 (.leaf []))
 (.leaf [o17x5517]))
 (.split [o17x3345, o17x5534, o17x5513, o17x5514, o17x5517, o17x3169, o17x3171, o17x5845,
   o17x5651, o17x3235, o17x5736, o17x3271, o17x3136] (.leaf [o17x5541, o17x5511, o17x3199,
   o17x5838])
 (.leaf [o17x5539,o17x5541,o17x5743])
 (.leaf [o17x3103,o17x5692,o17x3199,o17x5838])
 (.leaf [o17x5681]))
 (.split [o17x3103, o17x5534, o17x3106, o17x3602, o17x5875, o17x5911, o17x3120, o17x3543,
   o17x3317, o17x5734, o17x5651, o17x5801, o17x5838, o17x5809] (.split [o17x5641, o17x3345,
   o17x3067, o17x3140, o17x3199] (.leaf [])
 (.leaf [])
 (.leaf [o17x5724])
 (.leaf [o17x5724]))
 (.split [o17x3199,o17x3136] (.leaf [o17x5641,o17x3345,o17x3067])
 (.leaf [o17x3345,o17x3067])
 (.leaf [o17x5724,o17x3067,o17x3140,o17x3544])
 (.leaf [o17x5724,o17x3544]))
 (.split [o17x5724,o17x5657,o17x3140,o17x3638,o17x5633] (.leaf [o17x3199,o17x3136])
 (.leaf [o17x3199,o17x3136])
 (.leaf [])
 (.leaf [o17x3544]))
 (.split [o17x5724,o17x5657,o17x3544] (.leaf [o17x3140,o17x3199,o17x3638])
 (.leaf [o17x3199,o17x3136])
 (.leaf [o17x3638,o17x5633])
 (.leaf [o17x5964,o17x3638])))
 (.split [o17x3103, o17x5534, o17x5681, o17x5875, o17x5911, o17x5692, o17x3543, o17x3544,
   o17x3775, o17x3780, o17x5813] (.split [o17x5513, o17x3602, o17x3317, o17x5845, o17x5801,
   o17x3136] (.leaf [o17x3067, o17x5517])
 (.leaf [o17x5517])
 (.leaf [])
 (.leaf [o17x5517]))
 (.split [o17x3345,o17x5517,o17x3317,o17x3136] (.leaf [])
 (.leaf [o17x5743])
 (.leaf [])
 (.leaf [o17x5743]))
 (.split [o17x5724,o17x3068,o17x3602,o17x3317,o17x5809] (.leaf [o17x3136])
 (.leaf [o17x3136])
 (.leaf [o17x5915])
 (.leaf [o17x5915]))
 (.split [o17x3345,o17x5724,o17x3420,o17x5845] (.leaf [o17x3136])
 (.leaf [o17x3450])
 (.leaf [])
 (.leaf [o17x5731]))))
 (.split [o17x3103, o17x3345, o17x5743, o17x5513, o17x5681, o17x3069, o17x5695, o17x5875,
   o17x3139, o17x3118, o17x3616, o17x5692, o17x3544, o17x3771, o17x3226, o17x3588, o17x5948,
   o17x5543, o17x5520, o17x3640, o17x3170, o17x3171, o17x3569, o17x5845, o17x3344, o17x3130,
   o17x5528, o17x5559, o17x3356, o17x5964, o17x3133, o17x3230, o17x5688, o17x5870] (.split
   [o17x3145, o17x5539, o17x3063, o17x5540, o17x3154, o17x5534, o17x5514, o17x5518, o17x3679,
   o17x5619, o17x5561, o17x5587, o17x3576, o17x3124, o17x5679] (.leaf [o17x3269])
 (.leaf [o17x3269])
 (.leaf [o17x3269])
 (.leaf [o17x3269]))
 (.leaf [o17x3269,o17x3145,o17x3236,o17x3063])
 (.split [o17x3145, o17x5512, o17x3195, o17x5861, o17x3679, o17x5619, o17x3074, o17x5561,
   o17x5587, o17x5836, o17x5837, o17x3206, o17x3785, o17x3151, o17x3802, o17x3705, o17x6002,
   o17x3124, o17x5679, o17x6000, o17x5677, o17x5858, o17x5915, o17x6003, o17x3780, o17x3581]
   (.leaf [o17x5531, o17x5533, o17x5534, o17x5517])
 (.leaf [o17x3236,o17x3063,o17x3154,o17x5811,o17x5792,o17x5556,o17x5560,o17x3259,o17x3566])
 (.leaf [o17x5531,o17x5533,o17x5811,o17x5792])
 (.split [o17x5533, o17x5791, o17x5811, o17x5792, o17x3350, o17x3360, o17x3444, o17x3259,
   o17x3423, o17x5591, o17x5807, o17x6004, o17x3555] (.leaf [o17x3063, o17x3154, o17x5560,
   o17x5956])
 (.leaf [o17x3236,o17x3063,o17x3291])
 (.leaf [o17x5731])
 (.leaf [o17x5731])))
 (.split [o17x3063, o17x3291, o17x3641, o17x3695, o17x5792, o17x5861, o17x5601, o17x5619,
   o17x3611, o17x5606, o17x3350, o17x3160, o17x5836, o17x3444, o17x5560, o17x3259, o17x3206,
   o17x3785, o17x5796, o17x3576, o17x3169, o17x5683, o17x5872, o17x5868, o17x5885, o17x5847,
   o17x5915, o17x3503] (.leaf [o17x3269, o17x3145, o17x3236])
 (.leaf [o17x3269,o17x3236,o17x3121])
 (.split [o17x3145,o17x5512,o17x5877,o17x3802,o17x5677,o17x3780] (.leaf [o17x3236])
 (.leaf [o17x3236])
 (.leaf [o17x5561,o17x5587])
 (.leaf [o17x3236]))
 (.leaf [o17x5738,o17x5732,o17x5703,o17x3236])))
 (.split [o17x5531, o17x3145, o17x5724, o17x5533, o17x3702, o17x3602, o17x3115, o17x3679,
   o17x5875, o17x3632, o17x3543, o17x3360, o17x5727, o17x5806, o17x5807, o17x5717, o17x5914,
   o17x5733, o17x3127, o17x5915, o17x3558, o17x3792, o17x3793, o17x3552, o17x5916] (.split
   [o17x3103, o17x5512, o17x3560, o17x3119, o17x3120, o17x5734, o17x3794, o17x3197, o17x3638,
   o17x5809, o17x5722] (.split [o17x3068, o17x5798, o17x3317, o17x3694] (.leaf [o17x5534,
   o17x3195, o17x3140])
 (.leaf [o17x5534,o17x3195,o17x3140,o17x3544])
 (.leaf [o17x5641,o17x5534,o17x3140])
 (.leaf [o17x5534,o17x3195,o17x3544]))
 (.split [o17x3195,o17x3068,o17x3514,o17x3544,o17x3317,o17x6001] (.leaf [o17x5534])
 (.leaf [o17x5534,o17x5964])
 (.leaf [o17x5964,o17x3694])
 (.leaf [o17x5731]))
 (.split [o17x5641,o17x3514,o17x3544,o17x5709,o17x3694] (.leaf [o17x3068,o17x3140])
 (.leaf [o17x3068])
 (.leaf [o17x5731])
 (.leaf [o17x5731]))
 (.leaf [o17x5731]))
 (.split [o17x3103, o17x5512, o17x3195, o17x3560, o17x3119, o17x3120, o17x3544, o17x6005,
   o17x5964, o17x3462, o17x6003] (.split [o17x3075, o17x3771, o17x6001, o17x5809, o17x3728]
   (.leaf [o17x5534, o17x3068, o17x3317])
 (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731]))
 (.leaf [o17x5731])
 (.leaf [o17x5731])
 (.leaf [o17x5731]))
 (.leaf [o17x5731])
 (.leaf [o17x5731]))
 (.leaf [o17x5731]))
theorem okq17x10f4 : (covered 17 dirs17 (5, 2, 5) (0, 0, 1) (1, 1, 0) q17x10f4 |||
  (sunMask% [
      "1z1135/2z24/4z1047/1z109/c00202481201z14/2z246/2z77/10800000004z624/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
