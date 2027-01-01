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


/-- Subdivision tree `q17x10f5` for the tripleq17x10face5 case. -/
noncomputable def q17x10f5_part_0000 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0001 : Tree := (.leaf [o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0002 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0003 : Tree := (.leaf [o17x5745,o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0004 : Tree := (.split [o17x5662, o17x3219, o17x3613,
    o17x5746, o17x5645,
    o17x3186, o17x3325, o17x5825, o17x3111, o17x5617, o17x5832, o17x5627, o17x5657, o17x3707,
    o17x5945, o17x3819, o17x3333, o17x3299, o17x3522] q17x10f5_part_0000 q17x10f5_part_0001
    q17x10f5_part_0002 q17x10f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0005 : Tree := (.leaf [o17x3341])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0007 : Tree := (.leaf [o17x5770,o17x3707])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0008 : Tree := (.leaf [o17x5770,o17x3707])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0009 : Tree := (.split [o17x5662, o17x5746]
    q17x10f5_part_0005 q17x10f5_part_0006 q17x10f5_part_0007 q17x10f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0011 : Tree := (.leaf [o17x5770])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0012 : Tree := (.leaf [o17x5770,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0013 : Tree := (.leaf [o17x5770,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0014 : Tree := (.split
    [o17x3236,o17x5758,o17x5746,o17x5612,o17x5628,o17x5575] q17x10f5_part_0010 q17x10f5_part_0011
    q17x10f5_part_0012 q17x10f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0015 : Tree := (.leaf [o17x5662,o17x5745,o17x5746,o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0016 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0018 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0019 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0020 : Tree := (.split [o17x5662,o17x5746,o17x5770,o17x5985]
    q17x10f5_part_0016 q17x10f5_part_0017 q17x10f5_part_0018 q17x10f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0021 : Tree := (.split [o17x3219, o17x3613, o17x5568,
    o17x5645, o17x5599, o17x3181, o17x3241, o17x3111,
   o17x5617, o17x5832, o17x5627, o17x3320, o17x3310, o17x3243, o17x5659, o17x5945, o17x5962,
   o17x3333, o17x3338, o17x3340, o17x3299, o17x5594] q17x10f5_part_0009 q17x10f5_part_0014
    q17x10f5_part_0015 q17x10f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0022 : Tree := (.leaf
    [o17x5662,o17x3219,o17x3150,o17x3613,o17x5745,o17x3633,o17x5784,o17x5825,o17x5832])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0023 : Tree := (.leaf [o17x3219, o17x3613, o17x3325,
    o17x5657])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0024 : Tree := (.leaf [o17x3219,o17x3613,o17x5568,o17x3241])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0025 : Tree := (.leaf [o17x3219,o17x3613,o17x5748,o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0026 : Tree := (.leaf [o17x3613])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0027 : Tree := (.leaf [o17x3590])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0028 : Tree := (.leaf [o17x3590])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0029 : Tree := (.leaf [o17x3590])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0030 : Tree := (.split
    [o17x3219,o17x5568,o17x5612,o17x5780,o17x5773] q17x10f5_part_0026 q17x10f5_part_0027
    q17x10f5_part_0028 q17x10f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0031 : Tree := (.split [o17x5662, o17x5745, o17x5746,
    o17x5645, o17x5784, o17x3820, o17x5585, o17x5825,
   o17x5617, o17x5832, o17x3310, o17x5694, o17x3817, o17x3667, o17x3299, o17x5763, o17x5940,
   o17x5926, o17x3826, o17x5922] q17x10f5_part_0023 q17x10f5_part_0024 q17x10f5_part_0025
    q17x10f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0032 : Tree := (.split [o17x3678, o17x3222, o17x3281,
    o17x5918, o17x3146, o17x3437, o17x5656,
    o17x5919, o17x5635, o17x5920, o17x3113, o17x3330, o17x5646, o17x3242, o17x5819, o17x3657,
    o17x5660, o17x3493, o17x3331, o17x5608, o17x3329, o17x3658, o17x3668, o17x3336, o17x3652,
    o17x3807, o17x3660, o17x3662, o17x5994, o17x5658, o17x5891, o17x5950, o17x3808, o17x5669,
    o17x3809, o17x5821, o17x3661] q17x10f5_part_0004 q17x10f5_part_0021 q17x10f5_part_0022
    q17x10f5_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0033 : Tree := (.leaf [o17x3154])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0034 : Tree := (.leaf [o17x3154,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0035 : Tree := (.leaf [o17x3154,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0036 : Tree := (.leaf [o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0037 : Tree := (.split [o17x3219, o17x3437, o17x5534,
    o17x3111, o17x5770, o17x5575] q17x10f5_part_0033 q17x10f5_part_0034 q17x10f5_part_0035
    q17x10f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0038 : Tree := (.leaf [o17x3219,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0039 : Tree := (.leaf [o17x3154,o17x5542])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0040 : Tree := (.leaf [o17x3222,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0041 : Tree := (.leaf [o17x5985,o17x3216])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0042 : Tree := (.split
    [o17x3290,o17x3291,o17x3111,o17x5518,o17x5932,o17x3495] q17x10f5_part_0038 q17x10f5_part_0039
    q17x10f5_part_0040 q17x10f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0043 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0044 : Tree := (.leaf [o17x5984])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0045 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0046 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0047 : Tree := (.split
    [o17x3222,o17x3437,o17x5825,o17x3111,o17x5770,o17x3329,o17x5985] q17x10f5_part_0043
    q17x10f5_part_0044 q17x10f5_part_0045 q17x10f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0048 : Tree := (.leaf [o17x3290, o17x3222, o17x3291,
    o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0049 : Tree := (.leaf
    [o17x3290,o17x3291,o17x5518,o17x5665,o17x3216])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0050 : Tree := (.leaf [o17x3222,o17x3437,o17x5825])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0051 : Tree := (.leaf
    [o17x3290,o17x3291,o17x5832,o17x3740,o17x5665,o17x3216,o17x3717])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0052 : Tree := (.split [o17x3111, o17x5770, o17x5606,
    o17x5984, o17x5985, o17x5932, o17x5575, o17x3365] q17x10f5_part_0048 q17x10f5_part_0049
    q17x10f5_part_0050 q17x10f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0053 : Tree := (.split [o17x3236, o17x5566, o17x3678,
    o17x5511,
   o17x5918, o17x5645, o17x3182, o17x3453, o17x3241, o17x5565, o17x3682, o17x5617, o17x3509,
   o17x3330, o17x5613, o17x5569, o17x5660, o17x3493, o17x3336, o17x5696, o17x5549, o17x3279,
   o17x3340, o17x3168, o17x3172, o17x5600, o17x3743, o17x3177, o17x5582, o17x5957, o17x5584,
   o17x3661] q17x10f5_part_0037 q17x10f5_part_0042 q17x10f5_part_0047 q17x10f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0054 : Tree := (.leaf [o17x3453, o17x3069, o17x3111,
    o17x3500, o17x5542, o17x3615,
   o17x3300])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0055 : Tree := (.leaf
    [o17x3069,o17x3500,o17x5542,o17x5697,o17x5544,o17x3300])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0056 : Tree := (.leaf
    [o17x3678,o17x3182,o17x3453,o17x3111,o17x3682])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0057 : Tree := (.leaf [o17x3182,o17x3453,o17x3500,o17x5544])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0058 : Tree := (.split [o17x5617, o17x5660,
   o17x5932, o17x3661] q17x10f5_part_0054 q17x10f5_part_0055 q17x10f5_part_0056 q17x10f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0059 : Tree := (.leaf [o17x5542, o17x3193])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0060 : Tree := (.leaf [o17x3488,o17x5952,o17x3376])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0061 : Tree := (.leaf [o17x3488,o17x3193,o17x3661])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0062 : Tree := (.leaf [o17x3488,o17x5952,o17x3376,o17x3661])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0063 : Tree := (.split [o17x5602, o17x3500, o17x5769,
    o17x3490, o17x3363, o17x5544, o17x5929, o17x3300] q17x10f5_part_0059 q17x10f5_part_0060
    q17x10f5_part_0061 q17x10f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0064 : Tree := (.leaf [o17x3678, o17x3111, o17x3682])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0065 : Tree := (.leaf [o17x3488,o17x5617])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0066 : Tree := (.leaf [o17x3488,o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0067 : Tree := (.leaf [o17x3488,o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0068 : Tree := (.split [o17x3820, o17x3182, o17x3453,
    o17x3500, o17x5769, o17x3740, o17x5932, o17x5665,
   o17x5929, o17x3661] q17x10f5_part_0064 q17x10f5_part_0065 q17x10f5_part_0066 q17x10f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0070 : Tree := (.leaf [o17x5739,o17x5853,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0071 : Tree := (.leaf [o17x5739,o17x5853])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0072 : Tree := (.leaf [o17x5739,o17x5853,o17x5952])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0073 : Tree := (.split
    [o17x3488,o17x5881,o17x5769,o17x3490,o17x5883,o17x5929,o17x3661] q17x10f5_part_0069
    q17x10f5_part_0070 q17x10f5_part_0071 q17x10f5_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0074 : Tree := (.split [o17x3236, o17x5566, o17x3290,
    o17x3291, o17x5511, o17x5645, o17x5514, o17x3241,
   o17x5565, o17x5516, o17x3509, o17x3243, o17x5613, o17x3203, o17x5984, o17x3336, o17x5696,
   o17x3495, o17x5549, o17x3279, o17x3172, o17x5600, o17x3743, o17x3216, o17x3307, o17x3365,
   o17x3717, o17x3177, o17x5582, o17x5957, o17x5597, o17x5584] q17x10f5_part_0058 q17x10f5_part_0063
    q17x10f5_part_0068 q17x10f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0077 : Tree := (.leaf [o17x5979])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0079 : Tree := (.split [o17x5662, o17x5539, o17x5746,
    o17x3146,
   o17x3241, o17x3111, o17x3682, o17x5613, o17x3610] q17x10f5_part_0075 q17x10f5_part_0076
    q17x10f5_part_0077 q17x10f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0080 : Tree := (.leaf [o17x3111])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0081 : Tree := (.leaf [o17x5569])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0082 : Tree := (.leaf [o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0084 : Tree := (.split [o17x3488, o17x5539, o17x5565,
    o17x3682, o17x3509, o17x5613, o17x5660, o17x5549,
   o17x3279, o17x3168, o17x5603, o17x3177] q17x10f5_part_0080 q17x10f5_part_0081 q17x10f5_part_0082
    q17x10f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0085 : Tree := (.leaf [o17x5979, o17x5957])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0086 : Tree := (.leaf [o17x5539,o17x5979])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0087 : Tree := (.leaf [o17x5726,o17x3528,o17x5737,o17x5778])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0088 : Tree := (.leaf [o17x3469,o17x5726,o17x5778])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0089 : Tree := (.split [o17x5662, o17x3488, o17x3219,
    o17x3146, o17x3437, o17x5635, o17x3113, o17x3682,
   o17x5922] q17x10f5_part_0085 q17x10f5_part_0086 q17x10f5_part_0087 q17x10f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0090 : Tree := (.leaf [o17x5539, o17x5613, o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0091 : Tree := (.leaf [o17x5539,o17x5613])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0092 : Tree := (.leaf [o17x3219,o17x5539,o17x3469,o17x5763])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0093 : Tree := (.leaf [o17x3219,o17x5539,o17x3469])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0094 : Tree := (.split [o17x5662, o17x3488, o17x3437,
    o17x5565, o17x3509, o17x3279, o17x5647, o17x5603,
   o17x3177, o17x5957, o17x5828, o17x5922] q17x10f5_part_0090 q17x10f5_part_0091 q17x10f5_part_0092
    q17x10f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0095 : Tree := (.split [o17x3368, o17x3678, o17x5511,
    o17x5918, o17x5645, o17x3820, o17x3182, o17x3453,
   o17x5825, o17x5617, o17x5832, o17x5770, o17x3330, o17x3665, o17x3615, o17x5668, o17x3346,
   o17x5741, o17x3493, o17x5696, o17x5985, o17x3740, o17x3340, o17x5665, o17x5930, o17x3268,
   o17x3459, o17x5940, o17x5582, o17x3661] q17x10f5_part_0079 q17x10f5_part_0084 q17x10f5_part_0089
    q17x10f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0096 : Tree := (.leaf [o17x5825, o17x5673])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0097 : Tree := (.leaf [o17x5739,o17x3203])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0098 : Tree := (.leaf [o17x5739,o17x3742])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0099 : Tree := (.leaf [o17x5739,o17x3742,o17x5673])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0100 : Tree := (.split [o17x3678, o17x5511]
    q17x10f5_part_0096 q17x10f5_part_0097 q17x10f5_part_0098 q17x10f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0102 : Tree := (.leaf [o17x5952,o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0103 : Tree := (.leaf [o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0104 : Tree := (.leaf [o17x5852])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0105 : Tree := (.split [o17x5739,o17x5881,o17x3739,o17x3203]
    q17x10f5_part_0101 q17x10f5_part_0102 q17x10f5_part_0103 q17x10f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0106 : Tree := (.leaf [o17x5511])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0107 : Tree := (.leaf [o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0109 : Tree := (.leaf [o17x3711])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0110 : Tree := (.split
    [o17x3678,o17x5739,o17x3439,o17x3739,o17x3742] q17x10f5_part_0106 q17x10f5_part_0107
    q17x10f5_part_0108 q17x10f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0111 : Tree := (.leaf [o17x5673])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0112 : Tree := (.leaf [o17x5673])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0115 : Tree := (.split
    [o17x3678,o17x5739,o17x3739,o17x3350,o17x5852] q17x10f5_part_0111 q17x10f5_part_0112
    q17x10f5_part_0113 q17x10f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0116 : Tree := (.split [o17x3488, o17x5539, o17x3290,
    o17x3291, o17x5645, o17x5853, o17x5565, o17x5832,
   o17x5769, o17x3509, o17x3330, o17x3656, o17x3243, o17x3490, o17x5613, o17x5984, o17x5883,
   o17x3495, o17x3279, o17x5977, o17x5603, o17x6006, o17x5929, o17x5689, o17x5582, o17x3661]
    q17x10f5_part_0100 q17x10f5_part_0105 q17x10f5_part_0110 q17x10f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0117 : Tree := (.split [o17x5758, o17x5764, o17x5568,
    o17x5599, o17x5920, o17x5652, o17x5779, o17x5612,
   o17x5627, o17x3310, o17x5781, o17x5771, o17x5851, o17x5659, o17x3492, o17x5931, o17x3668,
   o17x5935, o17x3504, o17x5572, o17x3807, o17x3660, o17x3662, o17x5614, o17x3836, o17x5576,
   o17x3304, o17x5994, o17x5610, o17x3720, o17x5891, o17x3730, o17x3744, o17x5604, o17x5615,
   o17x5620, o17x5998, o17x3282, o17x5928] q17x10f5_part_0053 q17x10f5_part_0074 q17x10f5_part_0095
    q17x10f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0118 : Tree := (.leaf [o17x5662, o17x3150, o17x3678,
    o17x5745, o17x3281, o17x3146, o17x3437, o17x3113, o17x5832,
   o17x3140, o17x5646, o17x5608, o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0119 : Tree := (.leaf [o17x3281, o17x5656, o17x3113,
    o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0120 : Tree := (.leaf [o17x3281,o17x5645,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0121 : Tree := (.leaf [o17x3150,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0122 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0124 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0126 : Tree := (.split
    [o17x3341,o17x5991,o17x5895,o17x3826,o17x5983] q17x10f5_part_0122 q17x10f5_part_0123
    q17x10f5_part_0124 q17x10f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0127 : Tree := (.split [o17x5662, o17x3678, o17x5745,
    o17x3146, o17x3437, o17x5599, o17x5920, o17x5832,
   o17x3590, o17x3330, o17x5780, o17x5938, o17x5726, o17x3730, o17x5936, o17x5922]
    q17x10f5_part_0119 q17x10f5_part_0120 q17x10f5_part_0121 q17x10f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0128 : Tree := (.leaf [o17x5662, o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0129 : Tree := (.leaf [o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0133 : Tree := (.split [o17x5662] q17x10f5_part_0129
    q17x10f5_part_0130 q17x10f5_part_0131 q17x10f5_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0134 : Tree := (.leaf [o17x5662,o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0135 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0136 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0137 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0138 : Tree := (.split [o17x3542,o17x5785,o17x3618]
    q17x10f5_part_0134 q17x10f5_part_0135 q17x10f5_part_0136 q17x10f5_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0139 : Tree := (.leaf [o17x3542])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0140 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0141 : Tree := (.leaf [o17x5793])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0142 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0143 : Tree := (.split [o17x3412,o17x5785,o17x5925]
    q17x10f5_part_0139 q17x10f5_part_0140 q17x10f5_part_0141 q17x10f5_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0144 : Tree := (.split [o17x3150, o17x3678, o17x5745,
    o17x5759, o17x3146, o17x3437, o17x3186, o17x5656,
   o17x3413, o17x3590, o17x5642, o17x5780, o17x3657, o17x5751, o17x5660, o17x5709, o17x3340,
   o17x3660, o17x3623, o17x5742, o17x5936, o17x5986] q17x10f5_part_0128 q17x10f5_part_0133
    q17x10f5_part_0138 q17x10f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0146 : Tree := (.leaf [o17x5983])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0148 : Tree := (.leaf [o17x5983])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0149 : Tree := (.split [o17x3678,
   o17x5745, o17x3186, o17x3657] q17x10f5_part_0145 q17x10f5_part_0146 q17x10f5_part_0147
    q17x10f5_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0150 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0151 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0152 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0153 : Tree := (.leaf [o17x3150,o17x5708])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0154 : Tree := (.split [o17x5745, o17x5599, o17x3451,
    o17x5588, o17x5939, o17x5936, o17x3826, o17x5983] q17x10f5_part_0150 q17x10f5_part_0151
    q17x10f5_part_0152 q17x10f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0156 : Tree := (.leaf [o17x5983])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0157 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0158 : Tree := (.leaf [o17x3766])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0159 : Tree := (.split
    [o17x3150,o17x3678,o17x5745,o17x3657,o17x5936] q17x10f5_part_0155 q17x10f5_part_0156
    q17x10f5_part_0157 q17x10f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0160 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0161 : Tree := (.leaf [o17x5599,o17x5708])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0162 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0163 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0164 : Tree := (.split [o17x3488, o17x3150, o17x3451,
    o17x3756, o17x3766, o17x5588, o17x3520, o17x3460,
   o17x5742, o17x5983] q17x10f5_part_0160 q17x10f5_part_0161 q17x10f5_part_0162 q17x10f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0165 : Tree := (.split [o17x5662, o17x3341, o17x5759,
    o17x5918, o17x3437, o17x3439, o17x3384, o17x5832,
   o17x3590, o17x5938, o17x3390, o17x5740, o17x5637, o17x5751, o17x5660, o17x3485, o17x5991,
   o17x3333, o17x5776, o17x5925, o17x5895, o17x6007, o17x5922, o17x5723] q17x10f5_part_0149
    q17x10f5_part_0154 q17x10f5_part_0159 q17x10f5_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0166 : Tree := (.split [o17x3219, o17x5758, o17x5764,
    o17x3633, o17x5784, o17x3820, o17x5748, o17x3624,
   o17x3440, o17x3682, o17x5617, o17x3310, o17x3615, o17x3816, o17x3821, o17x5771, o17x5931,
   o17x3817, o17x3392, o17x3818, o17x5710, o17x5782, o17x3528, o17x3337, o17x5773, o17x5970,
   o17x5933, o17x3401, o17x5666, o17x5775, o17x5658, o17x5763, o17x3479, o17x3629, o17x3811,
   o17x5655, o17x3809, o17x5737, o17x5828, o17x5778, o17x3681, o17x3810, o17x5831]
    q17x10f5_part_0118 q17x10f5_part_0127 q17x10f5_part_0144 q17x10f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0167 : Tree := (.leaf [o17x5511,
   o17x5652])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0168 : Tree := (.leaf [o17x3281,o17x5652])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0169 : Tree := (.leaf [o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0170 : Tree := (.leaf [o17x5627,o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0171 : Tree := (.split [o17x3146, o17x5568, o17x3624,
    o17x5660, o17x3720, o17x5763] q17x10f5_part_0167 q17x10f5_part_0168 q17x10f5_part_0169
    q17x10f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0172 : Tree := (.leaf [o17x3281,o17x5635,o17x5652,o17x3492])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0173 : Tree := (.leaf [o17x5853,o17x5652,o17x3492,o17x3279])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0174 : Tree := (.leaf [o17x3146,o17x5853,o17x3624,o17x3397])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0175 : Tree := (.leaf [o17x5853,o17x3346,o17x3392,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0176 : Tree := (.split [o17x5568,o17x5627,o17x5564,o17x3720]
    q17x10f5_part_0172 q17x10f5_part_0173 q17x10f5_part_0174 q17x10f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0177 : Tree := (.leaf [o17x3341, o17x3146,
   o17x5660])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0178 : Tree := (.leaf [o17x3341,o17x3146,o17x3739])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0179 : Tree := (.leaf [o17x3341,o17x3146,o17x3739])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0180 : Tree := (.leaf [o17x3341,o17x5855])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0181 : Tree := (.split [o17x5568, o17x3624, o17x3816,
    o17x3392, o17x3397, o17x5737] q17x10f5_part_0177 q17x10f5_part_0178 q17x10f5_part_0179
    q17x10f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0182 : Tree := (.leaf [o17x3624,
   o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0183 : Tree := (.leaf [o17x5627,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0184 : Tree := (.leaf [o17x3624])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0185 : Tree := (.leaf [o17x5759,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0186 : Tree := (.split [o17x5568, o17x5853, o17x3739,
    o17x5794, o17x3392, o17x3397, o17x3720] q17x10f5_part_0182 q17x10f5_part_0183 q17x10f5_part_0184
    q17x10f5_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0187 : Tree := (.split [o17x3219, o17x3678,
   o17x3469, o17x5645, o17x3437, o17x5599, o17x3820, o17x5748, o17x5920, o17x5825, o17x5617,
   o17x5832, o17x3756, o17x3667, o17x5647, o17x5895, o17x3811, o17x5922, o17x5778, o17x3661]
    q17x10f5_part_0171 q17x10f5_part_0176 q17x10f5_part_0181 q17x10f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0188 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0189 : Tree := (.leaf [o17x5539])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0190 : Tree := (.leaf [o17x3469,o17x3766])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0191 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0192 : Tree := (.split [o17x3219,
   o17x3678, o17x5739, o17x3439, o17x5659, o17x5740] q17x10f5_part_0188 q17x10f5_part_0189
    q17x10f5_part_0190 q17x10f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0195 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0196 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0197 : Tree := (.split
    [o17x5539,o17x3678,o17x5739,o17x3412,o17x3350,o17x5659,o17x5998] q17x10f5_part_0193
    q17x10f5_part_0194 q17x10f5_part_0195 q17x10f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0198 : Tree := (.leaf [o17x3678, o17x5617])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0199 : Tree := (.leaf [o17x3678,o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0200 : Tree := (.leaf [o17x3678,o17x5617,o17x3492])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0201 : Tree := (.leaf [o17x5739])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0202 : Tree := (.split [o17x3219, o17x3469, o17x3439,
    o17x3766, o17x5740, o17x3392, o17x5774, o17x3397] q17x10f5_part_0198 q17x10f5_part_0199
    q17x10f5_part_0200 q17x10f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0203 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0204 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0205 : Tree := (.leaf [o17x5747])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0206 : Tree := (.leaf [o17x5747])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0207 : Tree := (.split
    [o17x3219,o17x5739,o17x3412,o17x5887,o17x3439,o17x5740,o17x3392] q17x10f5_part_0203
    q17x10f5_part_0204 q17x10f5_part_0205 q17x10f5_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0208 : Tree := (.split [o17x5568, o17x5645, o17x5599,
    o17x5853, o17x5920, o17x5881, o17x5832, o17x5627,
   o17x3739, o17x5794, o17x3243, o17x3490, o17x3565, o17x5842, o17x5572, o17x5574, o17x3720,
   o17x5891, o17x5604, o17x5864, o17x5582, o17x3282, o17x5894, o17x3661] q17x10f5_part_0192
    q17x10f5_part_0197 q17x10f5_part_0202 q17x10f5_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0209 : Tree := (.leaf [o17x3678])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0210 : Tree := (.leaf [o17x5853,o17x5920])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0211 : Tree := (.leaf [o17x3590,o17x3390,o17x5708,o17x5742])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0212 : Tree := (.leaf [o17x5853,o17x5794])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0213 : Tree := (.split [o17x3341, o17x3624,
   o17x3667, o17x6007, o17x5737] q17x10f5_part_0209 q17x10f5_part_0210 q17x10f5_part_0211
    q17x10f5_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0214 : Tree := (.leaf [o17x5645, o17x3624, o17x5920,
   o17x3720])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0215 : Tree := (.leaf
    [o17x5645,o17x5920,o17x3720,o17x5604,o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0216 : Tree := (.leaf [o17x3820,o17x3624,o17x6007,o17x5737])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0217 : Tree := (.leaf
    [o17x5645,o17x3492,o17x3720,o17x5604,o17x3762])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0218 : Tree := (.split [o17x5853, o17x5919, o17x5794,
    o17x3667, o17x3565] q17x10f5_part_0214 q17x10f5_part_0215 q17x10f5_part_0216 q17x10f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0219 : Tree := (.leaf [o17x3590,o17x3520])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0220 : Tree := (.leaf [o17x5853])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0221 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0222 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0223 : Tree := (.split
    [o17x3379,o17x3341,o17x3624,o17x5708,o17x5742] q17x10f5_part_0219 q17x10f5_part_0220
    q17x10f5_part_0221 q17x10f5_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0224 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0225 : Tree := (.split [o17x3219, o17x5759, o17x3469,
    o17x3437, o17x5599, o17x5748, o17x5825, o17x5617,
   o17x5832, o17x5855, o17x3756, o17x5771, o17x3766, o17x5740, o17x3392, o17x5660, o17x3485,
   o17x3397, o17x5895, o17x3809, o17x5922, o17x5778, o17x5831] q17x10f5_part_0213 q17x10f5_part_0218
    q17x10f5_part_0223 q17x10f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0226 : Tree := (.leaf [o17x5617])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0227 : Tree := (.leaf [o17x3243])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0228 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0229 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0230 : Tree := (.split [o17x3219, o17x3469, o17x5568,
    o17x5645,
   o17x5887, o17x5771, o17x5671, o17x3720, o17x5894] q17x10f5_part_0226 q17x10f5_part_0227
    q17x10f5_part_0228 q17x10f5_part_0229)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0231 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0232 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0233 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0234 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0235 : Tree := (.split
    [o17x3219,o17x5739,o17x3412,o17x5568,o17x3190,o17x5894] q17x10f5_part_0231 q17x10f5_part_0232
    q17x10f5_part_0233 q17x10f5_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0236 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0237 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0238 : Tree := (.split [o17x3381, o17x5759, o17x5599,
    o17x5853, o17x5919, o17x3439, o17x5881, o17x3682,
   o17x3500, o17x5855, o17x3756, o17x5794, o17x3388, o17x3492, o17x3766, o17x5740, o17x3392,
   o17x3485, o17x3565, o17x5774, o17x3397, o17x5842, o17x5572, o17x5924, o17x5896, o17x5891,
   o17x5604, o17x5895, o17x3762, o17x3661] q17x10f5_part_0230 q17x10f5_part_0235 q17x10f5_part_0236
    q17x10f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0239 : Tree := (.split [o17x5662, o17x3488, o17x5918,
    o17x5784, o17x3384, o17x5612, o17x3489, o17x3330,
   o17x3656, o17x5726, o17x3493, o17x5588, o17x3842, o17x3750, o17x5929, o17x3843, o17x3460,
   o17x5650, o17x5766, o17x3812, o17x5972, o17x3826, o17x5983] q17x10f5_part_0187 q17x10f5_part_0208
    q17x10f5_part_0225 q17x10f5_part_0238)
/-- Generated certificate helper. -/
noncomputable def q17x10f5_part_0240 : Tree := (.split [] q17x10f5_part_0032
    q17x10f5_part_0117 q17x10f5_part_0166 q17x10f5_part_0239)

/-- Generated certificate tree. -/
noncomputable def q17x10f5 : Tree := q17x10f5_part_0240
theorem okq17x10f5 : (covered 17 dirs17 (5, 2, 5) (0, 0, -1) (1, 1, 0) q17x10f5 |||
  (sunMask% [
      "108000004z30/86000003z11/8z12/4z37/8z40/400108000004z136/80020041z54/1z223/1z1",
      "9/11114202z11/8a000000008z37/4000100000010102z18/1z156/200002000000058z23/3000",
      "41z36/1008z37/400100000002z118/1z451/308000000001z115/1z437/1z47/1z149/8z75/8z",
      "178/80000000028002z12/2z23/2z32/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
