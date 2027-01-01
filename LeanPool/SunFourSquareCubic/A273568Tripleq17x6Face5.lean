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


/-- Subdivision tree `q17x6f5` for the tripleq17x6face5 case. -/
noncomputable def q17x6f5_part_0000 : Tree := (.leaf [o17x4303, o17x4345, o17x4402,
    o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0001 : Tree := (.leaf [o17x4309])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0002 : Tree := (.leaf [o17x4309])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0004 : Tree := (.leaf [o17x4309])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0005 : Tree := (.split [o17x4303,o17x3258,o17x4351]
    q17x6f5_part_0001 q17x6f5_part_0002 q17x6f5_part_0003 q17x6f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0006 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0007 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0010 : Tree := (.split [o17x4345,o17x4402,o17x3511,o17x3117]
    q17x6f5_part_0006 q17x6f5_part_0007 q17x6f5_part_0008 q17x6f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0011 : Tree := (.leaf [o17x4303,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0012 : Tree := (.leaf [o17x4303,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0013 : Tree := (.leaf [o17x3117,o17x3220,o17x4655])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0014 : Tree := (.leaf [o17x4351,o17x4380,o17x4612])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0015 : Tree := (.split [o17x3258,o17x4269,o17x4453]
    q17x6f5_part_0011 q17x6f5_part_0012 q17x6f5_part_0013 q17x6f5_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0016 : Tree := (.split [o17x3104, o17x4509, o17x4342,
    o17x4267, o17x4313, o17x4286,
    o17x4287, o17x3110, o17x4398, o17x4339, o17x4373, o17x3159, o17x4654, o17x4514, o17x3149,
    o17x4460, o17x4358, o17x3174, o17x4365, o17x4386] q17x6f5_part_0000 q17x6f5_part_0005
    q17x6f5_part_0010 q17x6f5_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0017 : Tree := (.leaf [o17x4327, o17x4509, o17x4303,
    o17x4398, o17x4309, o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0018 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0019 : Tree := (.leaf [o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0021 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0022 : Tree := (.split
    [o17x4327,o17x4303,o17x4378,o17x4382,o17x4309,o17x4270] q17x6f5_part_0018 q17x6f5_part_0019
    q17x6f5_part_0020 q17x6f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0023 : Tree := (.leaf [o17x4509,
   o17x4303, o17x3175])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0024 : Tree := (.leaf [o17x4378,o17x3510,o17x4612])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0025 : Tree := (.leaf [o17x4378,o17x3511,o17x3175,o17x4612])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0026 : Tree := (.leaf [o17x4378,o17x4612])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0027 : Tree := (.split [o17x4287, o17x4382, o17x4398,
    o17x4654, o17x3149, o17x3841, o17x4380] q17x6f5_part_0023 q17x6f5_part_0024 q17x6f5_part_0025
    q17x6f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0028 : Tree := (.leaf [o17x3149, o17x3841])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0029 : Tree := (.leaf [o17x3272,o17x3822])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0030 : Tree := (.leaf [o17x3822,o17x3841])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0031 : Tree := (.leaf [o17x3272,o17x3822])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0032 : Tree := (.split [o17x4378, o17x4382, o17x4654,
    o17x4383, o17x4443, o17x3510, o17x4656, o17x4380] q17x6f5_part_0028 q17x6f5_part_0029
    q17x6f5_part_0030 q17x6f5_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0033 : Tree := (.split [o17x3104, o17x3258, o17x4342,
    o17x4267, o17x4313, o17x4351, o17x4286, o17x4269,
   o17x3110, o17x4339, o17x4373, o17x3159, o17x3361, o17x4358, o17x4453, o17x3174, o17x4396,
   o17x4386] q17x6f5_part_0017 q17x6f5_part_0022 q17x6f5_part_0027 q17x6f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0034 : Tree := (.leaf [o17x4402])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0035 : Tree := (.leaf [o17x4342])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0036 : Tree := (.leaf [o17x4402])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0037 : Tree := (.leaf [o17x4503,o17x4342])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0038 : Tree := (.split [o17x3378, o17x3064,
   o17x4345, o17x3065, o17x3159, o17x3627, o17x4365, o17x3622] q17x6f5_part_0034 q17x6f5_part_0035
    q17x6f5_part_0036 q17x6f5_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0039 : Tree := (.leaf [o17x3153, o17x4365, o17x3220])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0040 : Tree := (.leaf [o17x3258,o17x4514,o17x4380,o17x4365])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0041 : Tree := (.leaf [o17x3378,o17x4345,o17x4503,o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0042 : Tree := (.leaf [o17x4503,o17x3752])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0043 : Tree := (.split [o17x3064, o17x4342, o17x4286,
    o17x4287, o17x3159, o17x3361, o17x3147, o17x4358,
   o17x3175, o17x4612] q17x6f5_part_0039 q17x6f5_part_0040 q17x6f5_part_0041 q17x6f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0044 : Tree := (.leaf [o17x3064, o17x3622])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0045 : Tree := (.leaf [o17x3064,o17x4657])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0046 : Tree := (.leaf [o17x4285,o17x4504,o17x4657])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0047 : Tree := (.leaf [o17x3471,o17x4657])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0048 : Tree := (.split [o17x3378, o17x3411, o17x4345,
    o17x4503, o17x4287, o17x4472, o17x3627, o17x4474,
   o17x4530] q17x6f5_part_0044 q17x6f5_part_0045 q17x6f5_part_0046 q17x6f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0049 : Tree := (.leaf [o17x3378,
   o17x3064, o17x4345, o17x4286, o17x3627])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0050 : Tree := (.leaf
    [o17x3064,o17x4342,o17x4286,o17x3159,o17x3361,o17x3627,o17x4358,o17x3175])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0051 : Tree := (.leaf
    [o17x3378,o17x3411,o17x3064,o17x4345,o17x3627,o17x4474,o17x4657])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0052 : Tree := (.leaf
    [o17x3471,o17x3159,o17x3627,o17x3246,o17x4358,o17x4533,o17x4657])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0053 : Tree := (.split [o17x4503, o17x4287, o17x3752,
    o17x4472, o17x4534, o17x4612, o17x4469] q17x6f5_part_0049 q17x6f5_part_0050 q17x6f5_part_0051
    q17x6f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0054 : Tree := (.split [o17x4267, o17x3511, o17x4382,
    o17x3114, o17x4398, o17x4339, o17x4373, o17x4341,
   o17x4654, o17x3512, o17x4384, o17x3663, o17x4334, o17x3454, o17x4460, o17x4447, o17x3823,
   o17x3841, o17x4453, o17x4488, o17x3597, o17x4655, o17x4500] q17x6f5_part_0038 q17x6f5_part_0043
    q17x6f5_part_0048 q17x6f5_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0055 : Tree := (.leaf [o17x3104,
   o17x3258, o17x4287, o17x4269, o17x4655])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0056 : Tree := (.leaf [o17x3104,o17x3258,o17x4269,o17x4443])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0057 : Tree := (.leaf [o17x4287,o17x4323,o17x4655,o17x4469])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0058 : Tree := (.leaf [o17x4269,o17x4443,o17x4655,o17x4469])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0059 : Tree := (.split [o17x3064, o17x4342, o17x4286,
   o17x3827, o17x3511, o17x4398, o17x4339, o17x4373, o17x4415, o17x3597] q17x6f5_part_0055
    q17x6f5_part_0056 q17x6f5_part_0057 q17x6f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0060 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0061 : Tree := (.leaf [o17x4377,o17x4658])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0062 : Tree := (.leaf [o17x4658,o17x3597])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0063 : Tree := (.leaf [o17x4377,o17x3674])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0064 : Tree := (.split
    [o17x3272,o17x4286,o17x4269,o17x4443,o17x4415] q17x6f5_part_0060 q17x6f5_part_0061
    q17x6f5_part_0062 q17x6f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0065 : Tree := (.leaf [o17x3064, o17x4342, o17x4286,
    o17x4415])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0066 : Tree := (.leaf
    [o17x4342,o17x4313,o17x4286,o17x4443,o17x4415,o17x4658])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0067 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0068 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0069 : Tree := (.split [o17x4503, o17x3292, o17x3511,
    o17x4398, o17x4339, o17x3471, o17x4384, o17x3674,
   o17x4534, o17x4323, o17x3597, o17x4469] q17x6f5_part_0065 q17x6f5_part_0066 q17x6f5_part_0067
    q17x6f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0070 : Tree := (.leaf [o17x3510, o17x4415])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0071 : Tree := (.leaf [o17x4269])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0072 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0073 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0074 : Tree := (.split [o17x3272, o17x4503, o17x3511,
    o17x4443, o17x3515, o17x3674, o17x4658, o17x3465] q17x6f5_part_0070 q17x6f5_part_0071
    q17x6f5_part_0072 q17x6f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0075 : Tree := (.split [o17x4267, o17x4378, o17x4382,
    o17x4341, o17x3159, o17x4654, o17x4383, o17x3512,
   o17x3663, o17x3454, o17x3455, o17x4460, o17x4447, o17x3822, o17x3841, o17x4358, o17x3607,
   o17x4380, o17x4453, o17x3596, o17x3825, o17x4612] q17x6f5_part_0059 q17x6f5_part_0064
    q17x6f5_part_0069 q17x6f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0076 : Tree := (.split [o17x4306, o17x3334, o17x4305,
    o17x4344, o17x3238, o17x4520, o17x3311,
    o17x3653, o17x4364, o17x4352, o17x4354, o17x4355, o17x3211, o17x3508, o17x3322, o17x3803,
    o17x3805, o17x4397, o17x4310, o17x4522, o17x4653, o17x3261, o17x4387, o17x4487, o17x4400,
    o17x4399, o17x3257] q17x6f5_part_0016 q17x6f5_part_0033 q17x6f5_part_0054 q17x6f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0077 : Tree := (.leaf [o17x4327])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0078 : Tree := (.leaf [o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0079 : Tree := (.leaf [o17x4306])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0081 : Tree := (.split [o17x3237, o17x3153, o17x3311,
    o17x3108, o17x3653, o17x4270] q17x6f5_part_0077 q17x6f5_part_0078 q17x6f5_part_0079
    q17x6f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0082 : Tree := (.leaf
    [o17x3273,o17x3237,o17x3153,o17x3293,o17x3108,o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0083 : Tree := (.leaf [o17x4306, o17x4658])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0084 : Tree := (.leaf [o17x4270,o17x4595])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0085 : Tree := (.leaf [o17x4306,o17x4658])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0086 : Tree := (.leaf [o17x4595,o17x4658])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0087 : Tree := (.split [o17x3311, o17x3653, o17x3830,
    o17x3335, o17x3512, o17x3803, o17x3804, o17x4310] q17x6f5_part_0083 q17x6f5_part_0084
    q17x6f5_part_0085 q17x6f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0088 : Tree := (.leaf [o17x3653,
   o17x3427, o17x4310])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0089 : Tree := (.leaf [o17x3273,o17x3237,o17x4434])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0090 : Tree := (.leaf [o17x3653,o17x3427])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0091 : Tree := (.leaf [o17x4381,o17x3653,o17x4434,o17x3427])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0092 : Tree := (.split [o17x3311, o17x3293, o17x3287,
    o17x4270, o17x3830, o17x3803, o17x4595] q17x6f5_part_0088 q17x6f5_part_0089 q17x6f5_part_0090
    q17x6f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0093 : Tree := (.split [o17x4330, o17x4526, o17x3155,
    o17x3137, o17x3238, o17x4351, o17x3239,
   o17x3240, o17x3815, o17x4269, o17x3110, o17x4513, o17x4355, o17x4272, o17x3518, o17x3249,
   o17x3165, o17x3607] q17x6f5_part_0081 q17x6f5_part_0082 q17x6f5_part_0087 q17x6f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0094 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0095 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0096 : Tree := (.leaf [o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0098 : Tree := (.split [o17x3237, o17x4526, o17x3110]
    q17x6f5_part_0094 q17x6f5_part_0095 q17x6f5_part_0096 q17x6f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0099 : Tree := (.leaf [o17x3237,o17x3301,o17x3285,o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0100 : Tree := (.leaf [o17x3237,o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0101 : Tree := (.leaf [o17x3237,o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0102 : Tree := (.leaf [o17x3110,o17x3803,o17x3427])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0103 : Tree := (.leaf [o17x4414,o17x4430,o17x4661])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0104 : Tree := (.split [o17x4526,o17x3239,o17x3518]
    q17x6f5_part_0100 q17x6f5_part_0101 q17x6f5_part_0102 q17x6f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0105 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0106 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0109 : Tree := (.split [o17x3301,o17x3285,o17x4381,o17x4414]
    q17x6f5_part_0105 q17x6f5_part_0106 q17x6f5_part_0107 q17x6f5_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0110 : Tree := (.split [o17x4330, o17x3273, o17x3155,
    o17x3137, o17x3238, o17x4351, o17x3293, o17x3240,
   o17x3815, o17x4269, o17x3287, o17x4270, o17x3830, o17x4586, o17x4355, o17x3391, o17x4272,
   o17x3081, o17x3249, o17x3607] q17x6f5_part_0098 q17x6f5_part_0099 q17x6f5_part_0104
    q17x6f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0111 : Tree := (.leaf [o17x3334, o17x3822])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0112 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0113 : Tree := (.leaf [o17x3334,o17x3822])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0114 : Tree := (.leaf [o17x3822,o17x4552])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0115 : Tree := (.split [o17x4306, o17x3239, o17x4269,
   o17x3512, o17x3173] q17x6f5_part_0111 q17x6f5_part_0112 q17x6f5_part_0113 q17x6f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0116 : Tree := (.leaf [o17x4330, o17x4526, o17x3239,
    o17x3512])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0117 : Tree := (.leaf
    [o17x4330,o17x4526,o17x3239,o17x3287,o17x4661])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0118 : Tree := (.leaf [o17x3239,o17x3512,o17x4661,o17x3829])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0119 : Tree := (.leaf [o17x3287,o17x4433,o17x4661,o17x3829])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0120 : Tree := (.split [o17x4328, o17x3137, o17x4521,
    o17x4381, o17x3293, o17x3240, o17x3815, o17x4269,
   o17x4552, o17x3173] q17x6f5_part_0116 q17x6f5_part_0117 q17x6f5_part_0118 q17x6f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0121 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0122 : Tree := (.leaf [o17x3173,o17x4310])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0123 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0124 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0125 : Tree := (.split [o17x4306, o17x3501, o17x4381,
    o17x3512, o17x4447, o17x3822, o17x4664, o17x4525] q17x6f5_part_0121 q17x6f5_part_0122
    q17x6f5_part_0123 q17x6f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0126 : Tree := (.leaf [o17x3137, o17x3238, o17x3295,
    o17x3512,
   o17x3822, o17x3173])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0127 : Tree := (.leaf [o17x4328,o17x3137,o17x3295,o17x3173])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0128 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0129 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0130 : Tree := (.split [o17x3501, o17x4344, o17x4381,
    o17x3293, o17x4442, o17x3815, o17x3244, o17x4433,
   o17x4610, o17x4664, o17x4552, o17x3829] q17x6f5_part_0126 q17x6f5_part_0127 q17x6f5_part_0128
    q17x6f5_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0131 : Tree := (.split [o17x3155, o17x3311, o17x3653,
    o17x3830, o17x3335, o17x4443, o17x4601, o17x3274,
   o17x4355, o17x3391, o17x3515, o17x4613, o17x4662, o17x4551, o17x3803, o17x3518, o17x4358,
   o17x4663, o17x3427, o17x4595, o17x3607, o17x4658] q17x6f5_part_0115 q17x6f5_part_0120
    q17x6f5_part_0125 q17x6f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0132 : Tree := (.leaf [o17x4526, o17x4586, o17x3081,
    o17x3803])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0133 : Tree := (.leaf [o17x3273,o17x3081,o17x4430])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0134 : Tree := (.leaf [o17x3501,o17x4395])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0135 : Tree := (.leaf [o17x4599,o17x3301,o17x3501,o17x4575])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0136 : Tree := (.split [o17x4328, o17x3137,
   o17x4269, o17x3287, o17x4513, o17x4355, o17x4434, o17x3427, o17x4435, o17x3607] q17x6f5_part_0132
    q17x6f5_part_0133 q17x6f5_part_0134 q17x6f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0137 : Tree := (.leaf [o17x3137])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0138 : Tree := (.leaf [o17x3285])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0139 : Tree := (.leaf [o17x3501,o17x3137])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0140 : Tree := (.leaf [o17x3285])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0141 : Tree := (.split [o17x4599, o17x4331, o17x3301,
    o17x4328, o17x4575, o17x4355, o17x3081, o17x4572] q17x6f5_part_0137 q17x6f5_part_0138
    q17x6f5_part_0139 q17x6f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0142 : Tree := (.leaf [o17x4328,
   o17x3137, o17x3295, o17x4513, o17x4575, o17x4355, o17x4434, o17x3607])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0143 : Tree := (.leaf
    [o17x4599,o17x3301,o17x4328,o17x3295,o17x4575])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0144 : Tree := (.leaf
    [o17x4442,o17x4575,o17x4355,o17x3804,o17x4614,o17x3607,o17x4611])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0145 : Tree := (.leaf
    [o17x4579,o17x4599,o17x3301,o17x4328,o17x4575,o17x3466,o17x4614])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0146 : Tree := (.split [o17x3501, o17x4395, o17x3287,
    o17x3358, o17x4610, o17x3427, o17x3829] q17x6f5_part_0142 q17x6f5_part_0143 q17x6f5_part_0144
    q17x6f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0147 : Tree := (.leaf [o17x4328, o17x4614])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0148 : Tree := (.leaf [o17x4328,o17x4572])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0149 : Tree := (.leaf [o17x4442,o17x4614])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0150 : Tree := (.leaf [o17x3371,o17x3494,o17x4614])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0151 : Tree := (.split [o17x4579, o17x4599, o17x3301,
    o17x3501, o17x3287, o17x4575, o17x3358, o17x3466,
   o17x3254] q17x6f5_part_0147 q17x6f5_part_0148 q17x6f5_part_0149 q17x6f5_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0152 : Tree := (.split [o17x3155, o17x4381, o17x3311,
    o17x4439, o17x3293, o17x3240, o17x3815, o17x4425,
   o17x3830, o17x4443, o17x3244, o17x4601, o17x3274, o17x3391, o17x3515, o17x4613, o17x3275,
   o17x3518, o17x4552, o17x4661, o17x3276, o17x4464, o17x4595] q17x6f5_part_0136 q17x6f5_part_0141
    q17x6f5_part_0146 q17x6f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0153 : Tree := (.split [o17x3272, o17x4377, o17x3189,
    o17x3292, o17x4313, o17x4378, o17x3294, o17x3414,
   o17x4382, o17x3159, o17x3314, o17x3315, o17x3510, o17x3499, o17x3297, o17x3833, o17x3834,
   o17x3677, o17x3835, o17x4370, o17x3339, o17x4379, o17x4592, o17x4380, o17x4659, o17x4660,
   o17x4596] q17x6f5_part_0093 q17x6f5_part_0110 q17x6f5_part_0131 q17x6f5_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0154 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0155 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f5_part_0156 : Tree := (.split [] q17x6f5_part_0076 q17x6f5_part_0153
    q17x6f5_part_0154 q17x6f5_part_0155)

/-- Generated certificate tree. -/
noncomputable def q17x6f5 : Tree := q17x6f5_part_0156
theorem okq17x6f5 : (covered 17 dirs17 (3, 0, 1) (0, 0, -1) (1, 1, 0) q17x6f5 |||
  (sunMask% [
      "21400000002z37/1z17/8z48/40800000004z27/21400000002z37/5000004z24/11002z31/c20",
      "00084z30/6140004280az75/2z37/14z46/4000000008z47/181000102008z26/102002088z26/",
      "30208100104z31/4000002z108/81001048020000008z21/4040002401z28/1z38/8z22/19z13/",
      "8000004802z221/4z38/4z16/4z58/1000000008z69/2z10/1z25/2z34/2000002z74/8z49/1z7",
      "0/1z106/1z44/2z110/8z41/8000002z28/1z69/6z44/40000004z76/4z65/2004z643/4200000",
      "001z56/4z36/1z60/2z29/14z11/8z24/28014z30/3501500az30/18808001z34/1z38/az37/1z",
      "37/a005z34/5002z31/6802801z16/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
