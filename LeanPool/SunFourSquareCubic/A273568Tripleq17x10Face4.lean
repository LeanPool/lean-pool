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
noncomputable def q17x10f4Part0000 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0001 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0002 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0003 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0006 : Tree := (.split [] q17x10f4Part0002
    q17x10f4Part0003 q17x10f4Part0004 q17x10f4Part0005)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0007 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0008 : Tree := (.split [o17x3103, o17x5641, o17x3345,
    o17x5534, o17x3067, o17x3592, o17x3199, o17x5838,
    o17x5809, o17x5813, o17x3136] q17x10f4Part0000 q17x10f4Part0001 q17x10f4Part0006
    q17x10f4Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0009 : Tree := (.leaf [o17x5541, o17x5511, o17x3199,
   o17x5838])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0010 : Tree := (.leaf [o17x5539,o17x5541,o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0011 : Tree := (.leaf [o17x3103,o17x5692,o17x3199,o17x5838])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0012 : Tree := (.leaf [o17x5681])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0013 : Tree := (.split [o17x3345, o17x5534, o17x5513,
    o17x5514, o17x5517, o17x3169, o17x3171, o17x5845,
   o17x5651, o17x3235, o17x5736, o17x3271, o17x3136] q17x10f4Part0009 q17x10f4Part0010
    q17x10f4Part0011 q17x10f4Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0016 : Tree := (.leaf [o17x5724])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0017 : Tree := (.leaf [o17x5724])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0018 : Tree := (.split [o17x5641, o17x3345,
   o17x3067, o17x3140, o17x3199] q17x10f4Part0014 q17x10f4Part0015 q17x10f4Part0016
    q17x10f4Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0019 : Tree := (.leaf [o17x5641,o17x3345,o17x3067])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0020 : Tree := (.leaf [o17x3345,o17x3067])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0021 : Tree := (.leaf [o17x5724,o17x3067,o17x3140,o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0022 : Tree := (.leaf [o17x5724,o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0023 : Tree := (.split [o17x3199,o17x3136]
    q17x10f4Part0019 q17x10f4Part0020 q17x10f4Part0021 q17x10f4Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0024 : Tree := (.leaf [o17x3199,o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0025 : Tree := (.leaf [o17x3199,o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0027 : Tree := (.leaf [o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0028 : Tree := (.split
    [o17x5724,o17x5657,o17x3140,o17x3638,o17x5633] q17x10f4Part0024 q17x10f4Part0025
    q17x10f4Part0026 q17x10f4Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0029 : Tree := (.leaf [o17x3140,o17x3199,o17x3638])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0030 : Tree := (.leaf [o17x3199,o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0031 : Tree := (.leaf [o17x3638,o17x5633])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0032 : Tree := (.leaf [o17x5964,o17x3638])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0033 : Tree := (.split [o17x5724,o17x5657,o17x3544]
    q17x10f4Part0029 q17x10f4Part0030 q17x10f4Part0031 q17x10f4Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0034 : Tree := (.split [o17x3103, o17x5534, o17x3106,
    o17x3602, o17x5875, o17x5911, o17x3120, o17x3543,
   o17x3317, o17x5734, o17x5651, o17x5801, o17x5838, o17x5809] q17x10f4Part0018 q17x10f4Part0023
    q17x10f4Part0028 q17x10f4Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0035 : Tree := (.leaf [o17x3067, o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0036 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0038 : Tree := (.leaf [o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0039 : Tree := (.split [o17x5513, o17x3602, o17x3317,
    o17x5845, o17x5801,
   o17x3136] q17x10f4Part0035 q17x10f4Part0036 q17x10f4Part0037 q17x10f4Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0041 : Tree := (.leaf [o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0043 : Tree := (.leaf [o17x5743])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0044 : Tree := (.split [o17x3345,o17x5517,o17x3317,o17x3136]
    q17x10f4Part0040 q17x10f4Part0041 q17x10f4Part0042 q17x10f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0045 : Tree := (.leaf [o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0046 : Tree := (.leaf [o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0047 : Tree := (.leaf [o17x5915])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0048 : Tree := (.leaf [o17x5915])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0049 : Tree := (.split
    [o17x5724,o17x3068,o17x3602,o17x3317,o17x5809] q17x10f4Part0045 q17x10f4Part0046
    q17x10f4Part0047 q17x10f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0050 : Tree := (.leaf [o17x3136])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0051 : Tree := (.leaf [o17x3450])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0053 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0054 : Tree := (.split [o17x3345,o17x5724,o17x3420,o17x5845]
    q17x10f4Part0050 q17x10f4Part0051 q17x10f4Part0052 q17x10f4Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0055 : Tree := (.split [o17x3103, o17x5534, o17x5681,
    o17x5875, o17x5911, o17x5692, o17x3543, o17x3544,
   o17x3775, o17x3780, o17x5813] q17x10f4Part0039 q17x10f4Part0044 q17x10f4Part0049
    q17x10f4Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0056 : Tree := (.split [o17x5531, o17x3145, o17x3154,
    o17x5512, o17x5533, o17x3195, o17x5725,
    o17x3115, o17x3679, o17x5605, o17x3074, o17x3119, o17x5586, o17x5587, o17x3591, o17x3771,
    o17x3124, o17x6000, o17x5638, o17x3693, o17x3132, o17x5910, o17x6001, o17x5916, o17x3728]
    q17x10f4Part0008 q17x10f4Part0013 q17x10f4Part0034 q17x10f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0057 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0058 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0059 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0060 : Tree := (.leaf [o17x3269])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0061 : Tree := (.split [o17x3145, o17x5539, o17x3063,
    o17x5540, o17x3154, o17x5534, o17x5514, o17x5518, o17x3679,
   o17x5619, o17x5561, o17x5587, o17x3576, o17x3124, o17x5679] q17x10f4Part0057 q17x10f4Part0058
    q17x10f4Part0059 q17x10f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0062 : Tree := (.leaf [o17x3269,o17x3145,o17x3236,o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0063 : Tree := (.leaf [o17x5531, o17x5533, o17x5534,
    o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0064 : Tree := (.leaf
    [o17x3236,o17x3063,o17x3154,o17x5811,o17x5792,o17x5556,o17x5560,o17x3259,o17x3566])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0065 : Tree := (.leaf [o17x5531,o17x5533,o17x5811,o17x5792])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0066 : Tree := (.leaf [o17x3063, o17x3154, o17x5560,
   o17x5956])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0067 : Tree := (.leaf [o17x3236,o17x3063,o17x3291])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0068 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0069 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0070 : Tree := (.split [o17x5533, o17x5791, o17x5811,
    o17x5792, o17x3350, o17x3360, o17x3444, o17x3259,
   o17x3423, o17x5591, o17x5807, o17x6004, o17x3555] q17x10f4Part0066 q17x10f4Part0067
    q17x10f4Part0068 q17x10f4Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0071 : Tree := (.split [o17x3145, o17x5512, o17x3195,
    o17x5861, o17x3679, o17x5619, o17x3074, o17x5561,
   o17x5587, o17x5836, o17x5837, o17x3206, o17x3785, o17x3151, o17x3802, o17x3705, o17x6002,
   o17x3124, o17x5679, o17x6000, o17x5677, o17x5858, o17x5915, o17x6003, o17x3780, o17x3581]
    q17x10f4Part0063 q17x10f4Part0064 q17x10f4Part0065 q17x10f4Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0072 : Tree := (.leaf [o17x3269, o17x3145, o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0073 : Tree := (.leaf [o17x3269,o17x3236,o17x3121])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0074 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0075 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0076 : Tree := (.leaf [o17x5561,o17x5587])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0077 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0078 : Tree := (.split
    [o17x3145,o17x5512,o17x5877,o17x3802,o17x5677,o17x3780] q17x10f4Part0074 q17x10f4Part0075
    q17x10f4Part0076 q17x10f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0079 : Tree := (.leaf [o17x5738,o17x5732,o17x5703,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0080 : Tree := (.split [o17x3063, o17x3291, o17x3641,
    o17x3695, o17x5792, o17x5861, o17x5601, o17x5619,
   o17x3611, o17x5606, o17x3350, o17x3160, o17x5836, o17x3444, o17x5560, o17x3259, o17x3206,
   o17x3785, o17x5796, o17x3576, o17x3169, o17x5683, o17x5872, o17x5868, o17x5885, o17x5847,
   o17x5915, o17x3503] q17x10f4Part0072 q17x10f4Part0073 q17x10f4Part0078 q17x10f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0081 : Tree := (.split [o17x3103, o17x3345, o17x5743,
    o17x5513, o17x5681, o17x3069, o17x5695, o17x5875,
   o17x3139, o17x3118, o17x3616, o17x5692, o17x3544, o17x3771, o17x3226, o17x3588, o17x5948,
   o17x5543, o17x5520, o17x3640, o17x3170, o17x3171, o17x3569, o17x5845, o17x3344, o17x3130,
   o17x5528, o17x5559, o17x3356, o17x5964, o17x3133, o17x3230, o17x5688, o17x5870]
    q17x10f4Part0061 q17x10f4Part0062 q17x10f4Part0071 q17x10f4Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0082 : Tree := (.leaf [o17x5534,
   o17x3195, o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0083 : Tree := (.leaf [o17x5534,o17x3195,o17x3140,o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0084 : Tree := (.leaf [o17x5641,o17x5534,o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0085 : Tree := (.leaf [o17x5534,o17x3195,o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0086 : Tree := (.split [o17x3068, o17x5798, o17x3317,
    o17x3694] q17x10f4Part0082 q17x10f4Part0083 q17x10f4Part0084 q17x10f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0087 : Tree := (.leaf [o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0088 : Tree := (.leaf [o17x5534,o17x5964])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0089 : Tree := (.leaf [o17x5964,o17x3694])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0090 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0091 : Tree := (.split
    [o17x3195,o17x3068,o17x3514,o17x3544,o17x3317,o17x6001] q17x10f4Part0087 q17x10f4Part0088
    q17x10f4Part0089 q17x10f4Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0092 : Tree := (.leaf [o17x3068,o17x3140])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0093 : Tree := (.leaf [o17x3068])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0094 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0095 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0096 : Tree := (.split
    [o17x5641,o17x3514,o17x3544,o17x5709,o17x3694] q17x10f4Part0092 q17x10f4Part0093
    q17x10f4Part0094 q17x10f4Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0097 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0098 : Tree := (.split [o17x3103, o17x5512, o17x3560,
    o17x3119, o17x3120, o17x5734, o17x3794, o17x3197, o17x3638,
   o17x5809, o17x5722] q17x10f4Part0086 q17x10f4Part0091 q17x10f4Part0096 q17x10f4Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0099 : Tree := (.leaf [o17x5534, o17x3068, o17x3317])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0100 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0101 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0102 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0103 : Tree := (.split [o17x3075, o17x3771, o17x6001,
    o17x5809, o17x3728] q17x10f4Part0099 q17x10f4Part0100 q17x10f4Part0101 q17x10f4Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0104 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0105 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0106 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0107 : Tree := (.split [o17x3103, o17x5512, o17x3195,
    o17x3560, o17x3119, o17x3120, o17x3544, o17x6005,
   o17x5964, o17x3462, o17x6003] q17x10f4Part0103 q17x10f4Part0104 q17x10f4Part0105
    q17x10f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0108 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0109 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0110 : Tree := (.split [o17x5531, o17x3145, o17x5724,
    o17x5533, o17x3702, o17x3602, o17x3115, o17x3679,
   o17x5875, o17x3632, o17x3543, o17x3360, o17x5727, o17x5806, o17x5807, o17x5717, o17x5914,
   o17x5733, o17x3127, o17x5915, o17x3558, o17x3792, o17x3793, o17x3552, o17x5916]
    q17x10f4Part0098 q17x10f4Part0107 q17x10f4Part0108 q17x10f4Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0111 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f4Part0112 : Tree := (.split [] q17x10f4Part0056
    q17x10f4Part0081 q17x10f4Part0110 q17x10f4Part0111)

/-- Generated certificate tree. -/
noncomputable def q17x10f4 : Tree := q17x10f4Part0112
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
