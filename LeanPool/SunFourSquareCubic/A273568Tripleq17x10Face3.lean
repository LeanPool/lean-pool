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


/-- Subdivision tree `q17x10f3` for the tripleq17x10face3 case. -/
noncomputable def q17x10f3_part_0000 : Tree := (.leaf [o17x3103,
    o17x5652, o17x5699])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0001 : Tree := (.leaf [o17x5699,o17x3177])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0002 : Tree := (.leaf [o17x3177])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0003 : Tree := (.leaf [o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0004 : Tree := (.leaf [o17x5701,o17x5699])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0005 : Tree := (.split [o17x5652,o17x3489,o17x5678,o17x3089]
    q17x10f3_part_0001 q17x10f3_part_0002 q17x10f3_part_0003 q17x10f3_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0010 : Tree := (.split
    [o17x5652,o17x5700,o17x5701,o17x5590,o17x5603,o17x3356] q17x10f3_part_0006 q17x10f3_part_0007
    q17x10f3_part_0008 q17x10f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0011 : Tree := (.leaf [o17x3103,o17x5699,o17x3640])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0012 : Tree := (.split [o17x3269, o17x3063, o17x3345,
    o17x5743, o17x5513,
    o17x3190, o17x3286, o17x5565, o17x5516, o17x5518, o17x3139, o17x5628, o17x3198, o17x3587,
    o17x3073, o17x5692, o17x5659, o17x3544, o17x5560, o17x5622, o17x5796, o17x5520, o17x5594,
    o17x3769, o17x3193, o17x5964, o17x5581, o17x3364, o17x3365, o17x3133] q17x10f3_part_0000
    q17x10f3_part_0005 q17x10f3_part_0010 q17x10f3_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0017 : Tree := (.split [o17x5743, o17x5513, o17x3242,
    o17x5520, o17x5689, o17x3762] q17x10f3_part_0013 q17x10f3_part_0014 q17x10f3_part_0015
    q17x10f3_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0018 : Tree := (.leaf [o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0021 : Tree := (.leaf [o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0022 : Tree := (.split
    [o17x3106,o17x3242,o17x3243,o17x3296,o17x3135] q17x10f3_part_0018 q17x10f3_part_0019
    q17x10f3_part_0020 q17x10f3_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0023 : Tree := (.leaf [o17x3106,o17x3762,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0024 : Tree := (.leaf [o17x3488,o17x3106,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0025 : Tree := (.leaf [o17x5645,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0026 : Tree := (.leaf
    [o17x3488,o17x5513,o17x5701,o17x3356,o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0027 : Tree := (.split [o17x3242,o17x3243,o17x3296,o17x5850]
    q17x10f3_part_0023 q17x10f3_part_0024 q17x10f3_part_0025 q17x10f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0028 : Tree := (.leaf [o17x3242,o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0029 : Tree := (.leaf [o17x3242,o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0030 : Tree := (.leaf [o17x3488,o17x3242,o17x5701])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0031 : Tree := (.leaf [o17x3488,o17x5701,o17x3564])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0032 : Tree := (.split [o17x5743,o17x5513,o17x5796,o17x5520]
    q17x10f3_part_0028 q17x10f3_part_0029 q17x10f3_part_0030 q17x10f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0033 : Tree := (.split [o17x3269, o17x3063, o17x5568,
    o17x5532, o17x3202, o17x3190, o17x5652, o17x3241,
   o17x3286, o17x5565, o17x5516, o17x3500, o17x3489, o17x5628, o17x3198, o17x5952, o17x3073,
   o17x5659, o17x3346, o17x3079, o17x5622, o17x3089, o17x5576, o17x3769, o17x5697, o17x5544,
   o17x3193, o17x3216, o17x5581, o17x3364, o17x3365, o17x5958, o17x5596, o17x5597]
    q17x10f3_part_0017 q17x10f3_part_0022 q17x10f3_part_0027 q17x10f3_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0034 : Tree := (.leaf [o17x3073, o17x5590, o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0035 : Tree := (.leaf [o17x3381,o17x3241,o17x5590])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0036 : Tree := (.leaf [o17x3381,o17x3241,o17x5590])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0037 : Tree := (.leaf [o17x5703,o17x5713])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0038 : Tree := (.split [o17x3063, o17x5743, o17x3202,
   o17x5887, o17x5565, o17x5516, o17x3500, o17x3198, o17x3564, o17x5796, o17x5520, o17x3769,
   o17x3720, o17x5596, o17x5597] q17x10f3_part_0034 q17x10f3_part_0035 q17x10f3_part_0036
    q17x10f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0039 : Tree := (.leaf [o17x5887, o17x3242, o17x3243,
    o17x5796])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0040 : Tree := (.leaf [o17x5739,o17x5645,o17x3243,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0041 : Tree := (.leaf [o17x5739,o17x5645,o17x3243,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0042 : Tree := (.leaf [o17x5739,o17x5864])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0043 : Tree := (.split [o17x3063, o17x3381, o17x3202,
    o17x3241, o17x5565, o17x5516, o17x3500, o17x5590,
   o17x3769, o17x5852, o17x3235, o17x5596] q17x10f3_part_0039 q17x10f3_part_0040 q17x10f3_part_0041
    q17x10f3_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0044 : Tree := (.leaf [o17x5703, o17x5565, o17x3543,
    o17x5590, o17x3769, o17x5864])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0045 : Tree := (.leaf
    [o17x3063,o17x5645,o17x5880,o17x3243,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0046 : Tree := (.leaf
    [o17x5703,o17x3412,o17x3243,o17x3493,o17x3296])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0047 : Tree := (.leaf
    [o17x5703,o17x5880,o17x3543,o17x5713,o17x3769])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0048 : Tree := (.split [o17x3381, o17x5739, o17x3202,
    o17x3241, o17x3500, o17x3724, o17x3725, o17x3564,
   o17x5852, o17x5544] q17x10f3_part_0044 q17x10f3_part_0045 q17x10f3_part_0046 q17x10f3_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0049 : Tree := (.leaf [o17x3202, o17x3198, o17x5596])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0050 : Tree := (.leaf [o17x5739,o17x3202,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0051 : Tree := (.leaf [o17x5739,o17x3202,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0052 : Tree := (.leaf [o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0053 : Tree := (.split [o17x5703, o17x5743, o17x5887,
    o17x3543, o17x3725, o17x3564, o17x5713, o17x5796,
   o17x5520, o17x3769, o17x5578, o17x3743, o17x3762] q17x10f3_part_0049 q17x10f3_part_0050
    q17x10f3_part_0051 q17x10f3_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0054 : Tree := (.split [o17x3269, o17x3488, o17x5568,
    o17x5532, o17x5853, o17x3286, o17x3489, o17x5952,
   o17x3587, o17x5701, o17x3350, o17x5569, o17x5692, o17x5659, o17x3491, o17x5622, o17x3247,
   o17x5850, o17x5603, o17x5885, o17x3356, o17x5958] q17x10f3_part_0038 q17x10f3_part_0043
    q17x10f3_part_0048 q17x10f3_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0055 : Tree := (.leaf [o17x3103, o17x5703, o17x5565,
    o17x5622, o17x3640])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0056 : Tree := (.leaf [o17x3345, o17x5700, o17x3073,
    o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0057 : Tree := (.leaf
    [o17x3489,o17x5700,o17x3073,o17x5544,o17x3193,o17x5597])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0058 : Tree := (.leaf [o17x5703])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0059 : Tree := (.leaf [o17x5703,o17x3345,o17x5700])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0060 : Tree := (.split [o17x5513, o17x3286, o17x5565,
    o17x3544, o17x5622, o17x5713, o17x3247, o17x3640,
   o17x5603, o17x5596] q17x10f3_part_0056 q17x10f3_part_0057 q17x10f3_part_0058 q17x10f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0061 : Tree := (.leaf [o17x3345,
   o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0062 : Tree := (.leaf [o17x5565,o17x3544,o17x5596])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0063 : Tree := (.leaf [o17x3379,o17x3743])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0064 : Tree := (.leaf [o17x3379,o17x3544,o17x3743])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0065 : Tree := (.split [o17x5703, o17x3543, o17x3725,
    o17x5713, o17x3247, o17x5874, o17x3640] q17x10f3_part_0061 q17x10f3_part_0062 q17x10f3_part_0063
    q17x10f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0066 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0067 : Tree := (.leaf [o17x3103])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0069 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0070 : Tree := (.split [o17x5703, o17x3345, o17x5700,
    o17x3544, o17x3725, o17x3206, o17x5713, o17x3640] q17x10f3_part_0066 q17x10f3_part_0067
    q17x10f3_part_0068 q17x10f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0071 : Tree := (.split [o17x3488, o17x3063, o17x3290,
    o17x5743, o17x5887, o17x5855, o17x3198, o17x5952,
   o17x3587, o17x5701, o17x3350, o17x5692, o17x3160, o17x5560, o17x3564, o17x5796, o17x5520,
   o17x3769, o17x5869, o17x5578, o17x5579, o17x5812, o17x3344, o17x3356, o17x3762]
    q17x10f3_part_0055 q17x10f3_part_0060 q17x10f3_part_0065 q17x10f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0072 : Tree := (.split [o17x3236, o17x5566, o17x5541,
    o17x3291, o17x5695, o17x5542, o17x5606,
    o17x3563, o17x3121, o17x3376, o17x3245, o17x3259, o17x5840, o17x5693, o17x3270, o17x5883,
    o17x3711, o17x3476, o17x3576, o17x5690, o17x5623, o17x3713, o17x5843, o17x3196, o17x5547,
    o17x3715, o17x5673, o17x5847, o17x5687, o17x3307, o17x5626, o17x3271, o17x5688, o17x3717,
    o17x3256, o17x3366, o17x3718] q17x10f3_part_0012 q17x10f3_part_0033 q17x10f3_part_0054
    q17x10f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0073 : Tree := (.leaf [o17x3063, o17x3069, o17x5938])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0074 : Tree := (.leaf [o17x3069,o17x5612,o17x5938,o17x3279])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0075 : Tree := (.leaf
    [o17x5739,o17x3069,o17x5612,o17x5938,o17x5604])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0076 : Tree := (.leaf [o17x3063,o17x5626])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0077 : Tree := (.split [o17x3106, o17x3563, o17x3079,
    o17x5595,
   o17x5596, o17x5821] q17x10f3_part_0073 q17x10f3_part_0074 q17x10f3_part_0075 q17x10f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0078 : Tree := (.leaf [o17x3106])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0079 : Tree := (.leaf [o17x5919,o17x5627,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0080 : Tree := (.leaf [o17x5645,o17x5627,o17x5610])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0081 : Tree := (.leaf [o17x5739,o17x5645,o17x3563])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0082 : Tree := (.split [o17x3069, o17x5612, o17x5938,
    o17x3490, o17x3279, o17x5604, o17x5595, o17x5582,
   o17x5596, o17x5821] q17x10f3_part_0078 q17x10f3_part_0079 q17x10f3_part_0080 q17x10f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0085 : Tree := (.leaf [o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0086 : Tree := (.leaf [o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0087 : Tree := (.split
    [o17x5739,o17x5645,o17x5612,o17x5627,o17x3563,o17x5604,o17x5996,o17x5582] q17x10f3_part_0083
    q17x10f3_part_0084 q17x10f3_part_0085 q17x10f3_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0088 : Tree := (.leaf [o17x3063,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0089 : Tree := (.leaf [o17x5645,o17x3566,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0090 : Tree := (.leaf [o17x5645,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0091 : Tree := (.leaf [o17x3063,o17x5645,o17x3493])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0092 : Tree := (.split
    [o17x3488,o17x5739,o17x3563,o17x3079,o17x5852] q17x10f3_part_0088 q17x10f3_part_0089
    q17x10f3_part_0090 q17x10f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0093 : Tree := (.split [o17x3236, o17x5566, o17x5568,
    o17x5532, o17x5602, o17x5652,
   o17x3286, o17x5565, o17x5628, o17x5542, o17x3242, o17x5952, o17x5613, o17x5851, o17x5569,
   o17x3121, o17x5622, o17x5840, o17x5549, o17x3316, o17x5697, o17x5581, o17x3235, o17x3271,
   o17x5689, o17x3763, o17x5597, o17x3256] q17x10f3_part_0077 q17x10f3_part_0082 q17x10f3_part_0087
    q17x10f3_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0094 : Tree := (.leaf [o17x3286, o17x5628, o17x5596])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0095 : Tree := (.leaf [o17x3488,o17x5511,o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0096 : Tree := (.leaf [o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0097 : Tree := (.leaf [o17x5739,o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0098 : Tree := (.split [o17x3069, o17x3121, o17x3336,
    o17x3316, o17x5583, o17x3763] q17x10f3_part_0094 q17x10f3_part_0095 q17x10f3_part_0096
    q17x10f3_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0099 : Tree := (.leaf [o17x3069,
   o17x3121])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0100 : Tree := (.leaf [o17x3069,o17x3310])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0101 : Tree := (.leaf [o17x5739,o17x5779])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0102 : Tree := (.leaf [o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0103 : Tree := (.split [o17x3488, o17x5511, o17x3336,
    o17x5935, o17x3504, o17x5929, o17x5583] q17x10f3_part_0099 q17x10f3_part_0100 q17x10f3_part_0101
    q17x10f3_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0104 : Tree := (.leaf [o17x5935])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0105 : Tree := (.leaf [o17x5779])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0106 : Tree := (.leaf [o17x5779])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0107 : Tree := (.leaf [o17x5935,o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0108 : Tree := (.split [o17x5739,o17x5853,o17x3504,o17x5929]
    q17x10f3_part_0104 q17x10f3_part_0105 q17x10f3_part_0106 q17x10f3_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0109 : Tree := (.leaf [o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0110 : Tree := (.leaf [o17x3316])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0111 : Tree := (.leaf [o17x5852,o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0112 : Tree := (.leaf [o17x3563])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0113 : Tree := (.split [o17x5739,o17x5853,o17x3736,o17x3504]
    q17x10f3_part_0109 q17x10f3_part_0110 q17x10f3_part_0111 q17x10f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0114 : Tree := (.split [o17x3236, o17x5566, o17x5568,
    o17x5645, o17x5532, o17x5599, o17x5602, o17x5652,
   o17x5565, o17x5612, o17x5627, o17x5781, o17x5952, o17x3490, o17x5613, o17x3203, o17x5588,
   o17x5622, o17x5549, o17x3279, o17x3304, o17x5610, o17x5604, o17x5996, o17x3177, o17x5582,
   o17x5597] q17x10f3_part_0098 q17x10f3_part_0103 q17x10f3_part_0108 q17x10f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0116 : Tree := (.leaf [o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0117 : Tree := (.leaf [o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0119 : Tree := (.split [o17x3363, o17x5569, o17x3736,
    o17x5689] q17x10f3_part_0115 q17x10f3_part_0116 q17x10f3_part_0117 q17x10f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0124 : Tree := (.split
    [o17x5779,o17x3363,o17x3203,o17x5929,o17x5689] q17x10f3_part_0120 q17x10f3_part_0121
    q17x10f3_part_0122 q17x10f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0129 : Tree := (.split
    [o17x5779,o17x5977,o17x5929,o17x5689,o17x3661] q17x10f3_part_0125 q17x10f3_part_0126
    q17x10f3_part_0127 q17x10f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0130 : Tree := (.leaf [o17x5977])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0131 : Tree := (.leaf [o17x5779])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0132 : Tree := (.leaf [o17x5779])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0133 : Tree := (.leaf [o17x5977])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0134 : Tree := (.split [o17x3363,o17x5569,o17x3736,o17x5689]
    q17x10f3_part_0130 q17x10f3_part_0131 q17x10f3_part_0132 q17x10f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0135 : Tree := (.split [o17x3488, o17x5539, o17x5739,
    o17x5645, o17x5853, o17x5652, o17x5612, o17x5627,
   o17x3739, o17x5781, o17x5952, o17x3490, o17x5613, o17x3493, o17x5588, o17x3270, o17x5883,
   o17x3495, o17x5549, o17x5852, o17x5604] q17x10f3_part_0119 q17x10f3_part_0124 q17x10f3_part_0129
    q17x10f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0136 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0137 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0138 : Tree := (.leaf [o17x5880])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0139 : Tree := (.leaf [o17x3063])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0140 : Tree := (.split [o17x3236, o17x3286, o17x5549,
    o17x5689] q17x10f3_part_0136 q17x10f3_part_0137 q17x10f3_part_0138 q17x10f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0141 : Tree := (.leaf [o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0142 : Tree := (.leaf [o17x5582])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0143 : Tree := (.leaf [o17x3495])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0144 : Tree := (.leaf [o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0145 : Tree := (.split
    [o17x3236,o17x5565,o17x5627,o17x3739,o17x5549,o17x5689] q17x10f3_part_0141 q17x10f3_part_0142
    q17x10f3_part_0143 q17x10f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0148 : Tree := (.leaf [o17x5977])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0149 : Tree := (.leaf [o17x3491])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0150 : Tree := (.split
    [o17x5539,o17x5880,o17x5887,o17x5855,o17x3724,o17x5588,o17x5689] q17x10f3_part_0146
    q17x10f3_part_0147 q17x10f3_part_0148 q17x10f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0151 : Tree := (.leaf [o17x3236,
   o17x3381, o17x3286])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0152 : Tree := (.leaf [o17x3236,o17x3286,o17x5689])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0153 : Tree := (.leaf [o17x3381,o17x5891])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0154 : Tree := (.leaf [o17x5703,o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0155 : Tree := (.split [o17x3201, o17x5880, o17x5855,
    o17x3491, o17x3724, o17x5544, o17x5997] q17x10f3_part_0151 q17x10f3_part_0152 q17x10f3_part_0153
    q17x10f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0156 : Tree := (.split [o17x3488, o17x5739, o17x5645,
    o17x5602, o17x5853, o17x3474, o17x5952, o17x3587,
   o17x3490, o17x5613, o17x3363, o17x5569, o17x3563, o17x3493, o17x5622, o17x3270, o17x3736,
   o17x3732, o17x5842, o17x5884, o17x3566, o17x5852, o17x5776, o17x5885, o17x5604, o17x5864,
   o17x3271, o17x3256] q17x10f3_part_0140 q17x10f3_part_0145 q17x10f3_part_0150 q17x10f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0157 : Tree := (.split [o17x3269, o17x3202, o17x3190,
    o17x3241, o17x5881, o17x5516, o17x3500, o17x3489,
   o17x3509, o17x3243, o17x3350, o17x5653, o17x5659, o17x5546, o17x3376, o17x3296, o17x5693,
   o17x5841, o17x5871, o17x3575, o17x3424, o17x3303, o17x5574, o17x5850, o17x3299, o17x5552,
   o17x5577, o17x5673, o17x3730, o17x3460, o17x5687, o17x3216, o17x3307, o17x3365, o17x5616,
   o17x5958, o17x3366] q17x10f3_part_0093 q17x10f3_part_0114 q17x10f3_part_0135 q17x10f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0158 : Tree := (.leaf [o17x3201, o17x3286,
   o17x5574])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0159 : Tree := (.leaf [o17x5567,o17x5516,o17x5574,o17x5777])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0160 : Tree := (.leaf [o17x5738,o17x5918])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0161 : Tree := (.leaf [o17x3201])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0162 : Tree := (.split [o17x5703, o17x5645, o17x3202,
    o17x3500,
   o17x3376, o17x3296, o17x3732, o17x5577, o17x3521, o17x5958] q17x10f3_part_0158 q17x10f3_part_0159
    q17x10f3_part_0160 q17x10f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0163 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0164 : Tree := (.leaf [o17x5918,o17x5516,o17x5613])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0165 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0166 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0167 : Tree := (.split [o17x5567, o17x5645, o17x3202,
    o17x3190, o17x3500, o17x5781, o17x3243, o17x5653,
   o17x3376, o17x5588, o17x5984, o17x5977, o17x5574, o17x3521, o17x5777, o17x5958]
    q17x10f3_part_0163 q17x10f3_part_0164 q17x10f3_part_0165 q17x10f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0168 : Tree := (.leaf [o17x3381])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0169 : Tree := (.leaf [o17x3190])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0170 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0171 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0172 : Tree := (.split
    [o17x5738,o17x5918,o17x5645,o17x5747,o17x3202,o17x5653,o17x5896] q17x10f3_part_0168
    q17x10f3_part_0169 q17x10f3_part_0170 q17x10f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0173 : Tree := (.leaf [o17x3519])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0174 : Tree := (.leaf [o17x5918])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0175 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0176 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0177 : Tree := (.split
    [o17x5738,o17x5703,o17x3202,o17x5770,o17x3732,o17x5896] q17x10f3_part_0173 q17x10f3_part_0174
    q17x10f3_part_0175 q17x10f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0178 : Tree := (.split [o17x3488, o17x5602, o17x5853,
    o17x5881, o17x3756,
   o17x3758, o17x3350, o17x3363, o17x5569, o17x3491, o17x3724, o17x5693, o17x3564, o17x3270,
   o17x3247, o17x5871, o17x3575, o17x3767, o17x3715, o17x5885, o17x5846, o17x5847, o17x5925,
   o17x5864, o17x5691, o17x5790, o17x3256] q17x10f3_part_0162 q17x10f3_part_0167 q17x10f3_part_0172
    q17x10f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0179 : Tree := (.leaf [o17x5539, o17x5516, o17x5608])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0180 : Tree := (.leaf [o17x5539,o17x5599,o17x5516,o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0181 : Tree := (.leaf [o17x5747,o17x5929])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0182 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0183 : Tree := (.split [o17x5567, o17x3190, o17x5952,
    o17x3363, o17x5569, o17x3376, o17x5577, o17x5846] q17x10f3_part_0179 q17x10f3_part_0180
    q17x10f3_part_0181 q17x10f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0184 : Tree := (.leaf [o17x5539,
   o17x5516, o17x5952, o17x3363, o17x5569])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0185 : Tree := (.leaf [o17x5539,o17x5516,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0186 : Tree := (.leaf [o17x5539,o17x3678,o17x5998])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0187 : Tree := (.leaf [o17x5747,o17x5569,o17x3715])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0188 : Tree := (.split [o17x5567, o17x5599, o17x3190,
    o17x5659, o17x3376, o17x5577, o17x5929] q17x10f3_part_0184 q17x10f3_part_0185 q17x10f3_part_0186
    q17x10f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0189 : Tree := (.leaf [o17x5569, o17x5659, o17x3376,
    o17x3715])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0190 : Tree := (.leaf [o17x3219,o17x5659,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0191 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0192 : Tree := (.leaf [o17x5738])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0193 : Tree := (.split [o17x3381, o17x5747, o17x3190,
    o17x3384, o17x3732, o17x5929, o17x3479, o17x5972] q17x10f3_part_0189 q17x10f3_part_0190
    q17x10f3_part_0191 q17x10f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0194 : Tree := (.leaf [o17x3190])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0195 : Tree := (.leaf [o17x3190])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0196 : Tree := (.leaf [o17x3381])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0197 : Tree := (.leaf [o17x3381])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0198 : Tree := (.split [o17x5738,o17x5747,o17x5569,o17x5896]
    q17x10f3_part_0194 q17x10f3_part_0195 q17x10f3_part_0196 q17x10f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0199 : Tree := (.split [o17x3488, o17x5918, o17x5645,
    o17x3451, o17x5853, o17x3202, o17x5881, o17x3500,
   o17x3756, o17x3243, o17x3350, o17x5653, o17x5741, o17x5588, o17x5984, o17x3270, o17x5883,
   o17x5841, o17x5871, o17x5572, o17x5574, o17x3521, o17x5885, o17x3460, o17x5864, o17x5958]
    q17x10f3_part_0183 q17x10f3_part_0188 q17x10f3_part_0193 q17x10f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0200 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0201 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0202 : Tree := (.split [o17x3269, o17x5739, o17x3412,
    o17x5887, o17x3474, o17x3489, o17x3509, o17x5855,
   o17x5794, o17x3563, o17x3492, o17x3493, o17x3725, o17x5840, o17x3740, o17x3495, o17x5842,
   o17x3424, o17x5852, o17x5776, o17x5891, o17x3744, o17x3745, o17x5624, o17x5616, o17x3571,
   o17x5886, o17x3579, o17x5894] q17x10f3_part_0178 q17x10f3_part_0199 q17x10f3_part_0200
    q17x10f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0203 : Tree := (.leaf [o17x5738, o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0204 : Tree := (.leaf [o17x3236])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0205 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0206 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0207 : Tree := (.split [o17x5880, o17x3198, o17x5700,
   o17x3771, o17x5736] q17x10f3_part_0203 q17x10f3_part_0204 q17x10f3_part_0205 q17x10f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0208 : Tree := (.leaf [o17x3539,o17x3198,o17x5967])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0210 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0211 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0212 : Tree := (.split [o17x3201,o17x3743]
    q17x10f3_part_0208 q17x10f3_part_0209 q17x10f3_part_0210 q17x10f3_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0213 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0214 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0215 : Tree := (.split [o17x3379, o17x3290, o17x3291,
    o17x3695, o17x5743, o17x5952, o17x3587, o17x3360,
   o17x5740, o17x3444, o17x3486, o17x3259, o17x5693, o17x5713, o17x5520, o17x3713, o17x5845,
   o17x3769, o17x3801, o17x5687, o17x3552, o17x3503] q17x10f3_part_0207 q17x10f3_part_0212
    q17x10f3_part_0213 q17x10f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0216 : Tree := (.leaf [o17x3236,
   o17x3379])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0217 : Tree := (.leaf [o17x3236,o17x3202])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0218 : Tree := (.leaf [o17x3379,o17x3519])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0219 : Tree := (.leaf [o17x3379,o17x3695])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0220 : Tree := (.split [o17x3201, o17x5743, o17x3543,
    o17x3360,
   o17x5740, o17x3259, o17x3795, o17x5520, o17x5607, o17x3769, o17x5687] q17x10f3_part_0216
    q17x10f3_part_0217 q17x10f3_part_0218 q17x10f3_part_0219)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0221 : Tree := (.leaf [o17x3286, o17x3360, o17x3493,
    o17x5997])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0222 : Tree := (.leaf
    [o17x3286,o17x3500,o17x3493,o17x5997,o17x3571])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0223 : Tree := (.leaf [o17x3493,o17x3521,o17x5891,o17x3571])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0224 : Tree := (.leaf [o17x5740,o17x3493,o17x3519,o17x3571])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0225 : Tree := (.split [o17x3201, o17x3412, o17x3202,
    o17x5881, o17x3543, o17x3492, o17x5713, o17x3795,
   o17x5871, o17x3424, o17x5687] q17x10f3_part_0221 q17x10f3_part_0222 q17x10f3_part_0223
    q17x10f3_part_0224)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0226 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0227 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0228 : Tree := (.split [o17x3269, o17x5739, o17x5880,
    o17x3474, o17x3509, o17x5952, o17x3563, o17x3486,
   o17x5693, o17x3270, o17x3247, o17x3732, o17x3767, o17x5842, o17x5852, o17x5885, o17x3751,
   o17x3727, o17x5894, o17x3256, o17x3359] q17x10f3_part_0220 q17x10f3_part_0225 q17x10f3_part_0226
    q17x10f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0229 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0230 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0231 : Tree := (.split [o17x3488, o17x5703, o17x5602,
    o17x5853, o17x5887, o17x3382, o17x5681, o17x5861,
   o17x5601, o17x5855, o17x3756, o17x5701, o17x3491, o17x3725, o17x3564, o17x5999, o17x5796,
   o17x5874, o17x3575, o17x5896, o17x5715, o17x5876, o17x3569, o17x5797, o17x5898, o17x5869,
   o17x3496, o17x3537, o17x3760, o17x3356, o17x5847, o17x3762, o17x5957, o17x3763, o17x3579]
    q17x10f3_part_0215 q17x10f3_part_0228 q17x10f3_part_0229 q17x10f3_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x10f3_part_0232 : Tree := (.split [] q17x10f3_part_0072
    q17x10f3_part_0157 q17x10f3_part_0202 q17x10f3_part_0231)

/-- Generated certificate tree. -/
noncomputable def q17x10f3 : Tree := q17x10f3_part_0232
theorem okq17x10f3 : (covered 17 dirs17 (5, 2, 5) (0, -1, 0) (1, 0, 1) q17x10f3 |||
  (sunMask% [
      "108000006z30/9708000b04z28/400000004z24/1z20/1z21/108080006z74/8z70/2800000002",
      "00001z26/202000004z211/108z25/4000000001004z10/100002z56/21020000081z13/2z13/2",
      "z102/4z51/20000001z13/200002z1295/8z75/2z44/4z12/1040410000000011z68/212000000",
      "0001800000001z77/101az30/2z68/1z49/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
