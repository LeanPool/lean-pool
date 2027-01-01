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


/-- Subdivision tree `q17x6f3` for the tripleq17x6face3 case. -/
noncomputable def q17x6f3_part_0000 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0001 : Tree := (.leaf [o17x3274,o17x3321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0002 : Tree := (.leaf [o17x3274,o17x3321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0003 : Tree := (.leaf [o17x3237,o17x3753])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0004 : Tree := (.split [o17x3375,
    o17x4327, o17x3525, o17x3105, o17x3138, o17x3223, o17x3784, o17x4419, o17x4420]
    q17x6f3_part_0000 q17x6f3_part_0001 q17x6f3_part_0002 q17x6f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0005 : Tree := (.leaf [o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0006 : Tree := (.leaf [o17x4411])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0007 : Tree := (.leaf [o17x4560])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0008 : Tree := (.leaf [o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0009 : Tree := (.split
    [o17x3375,o17x3272,o17x4327,o17x3223,o17x3239] q17x6f3_part_0005 q17x6f3_part_0006
    q17x6f3_part_0007 q17x6f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0010 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0011 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0013 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0014 : Tree := (.split [o17x3375,o17x3272,o17x4327,o17x3525]
    q17x6f3_part_0010 q17x6f3_part_0011 q17x6f3_part_0012 q17x6f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0015 : Tree := (.leaf [o17x3301, o17x3105, o17x3223,
    o17x4419])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0016 : Tree := (.leaf [o17x3105,o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0017 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0018 : Tree := (.leaf [o17x3301,o17x3223,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0019 : Tree := (.split [o17x3375, o17x3525, o17x3138,
    o17x3557, o17x4288, o17x3207, o17x3274, o17x3784,
   o17x4420] q17x6f3_part_0015 q17x6f3_part_0016 q17x6f3_part_0017 q17x6f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0020 : Tree := (.split [o17x4330, o17x4331, o17x4337,
    o17x4342, o17x4284,
    o17x4266, o17x4351, o17x4439, o17x4374, o17x3778, o17x3815, o17x3779, o17x4268, o17x3287,
    o17x4308, o17x3266, o17x4421, o17x4271, o17x3349, o17x3757, o17x4559, o17x3264, o17x3634,
    o17x4335, o17x3781, o17x3351, o17x3084, o17x3085, o17x4422, o17x3284, o17x3339, o17x3561,
    o17x4405, o17x4432, o17x3305, o17x4372, o17x4376, o17x3255, o17x4283] q17x6f3_part_0004
    q17x6f3_part_0009 q17x6f3_part_0014 q17x6f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0021 : Tree := (.leaf [o17x4266, o17x3138, o17x4412,
    o17x3224, o17x4422])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0022 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0023 : Tree := (.leaf [o17x4563,o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0024 : Tree := (.leaf [o17x4563,o17x4284,o17x4422])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0025 : Tree := (.split [o17x3105, o17x3223, o17x3239,
    o17x3813,
   o17x3483, o17x3634, o17x4335, o17x3321, o17x3731, o17x3561, o17x4432, o17x4562, o17x3355]
    q17x6f3_part_0021 q17x6f3_part_0022 q17x6f3_part_0023 q17x6f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0028 : Tree := (.leaf [o17x3782])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0030 : Tree := (.split
    [o17x3237,o17x3301,o17x3189,o17x3239,o17x3107,o17x4356,o17x3321,o17x3355] q17x6f3_part_0026
    q17x6f3_part_0027 q17x6f3_part_0028 q17x6f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0031 : Tree := (.leaf [o17x3105, o17x3239, o17x3561])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0032 : Tree := (.leaf [o17x3237,o17x3239,o17x3107])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0034 : Tree := (.leaf [o17x3105,o17x4335])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0035 : Tree := (.split [o17x3301, o17x4563, o17x3813,
    o17x3483, o17x4564, o17x3321, o17x3782, o17x4565,
   o17x3731, o17x3355] q17x6f3_part_0031 q17x6f3_part_0032 q17x6f3_part_0033 q17x6f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0036 : Tree := (.leaf [o17x3375, o17x3239, o17x4422])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0037 : Tree := (.leaf [o17x3301,o17x3731,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0038 : Tree := (.leaf [o17x3301,o17x3731,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0039 : Tree := (.leaf [o17x3375,o17x4422])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0040 : Tree := (.split [o17x4563, o17x4284, o17x3105,
    o17x3813, o17x4268, o17x4564, o17x4335, o17x3321,
   o17x3782, o17x4566, o17x3561] q17x6f3_part_0036 q17x6f3_part_0037 q17x6f3_part_0038
    q17x6f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0041 : Tree := (.split [o17x3272, o17x4330, o17x3273,
    o17x4331, o17x3285, o17x4342, o17x4351, o17x4439,
   o17x4374, o17x3240, o17x3815, o17x3779, o17x3287, o17x4270, o17x4314, o17x4353, o17x3149,
   o17x3274, o17x3264, o17x4428, o17x3081, o17x4561, o17x4385, o17x4358, o17x3284, o17x4430,
   o17x4405, o17x4407, o17x4360, o17x4390] q17x6f3_part_0025 q17x6f3_part_0030 q17x6f3_part_0035
    q17x6f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0042 : Tree := (.leaf [o17x3375, o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0043 : Tree := (.leaf [o17x3813])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0044 : Tree := (.leaf [o17x3375,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0045 : Tree := (.leaf [o17x3375,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0046 : Tree := (.split [o17x4330, o17x4342, o17x4351,
    o17x4268, o17x3287, o17x4270, o17x4314, o17x4335,
   o17x4428, o17x3081, o17x4422] q17x6f3_part_0042 q17x6f3_part_0043 q17x6f3_part_0044
    q17x6f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0047 : Tree := (.leaf [o17x4335, o17x3731, o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0048 : Tree := (.leaf [o17x3731,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0049 : Tree := (.leaf [o17x4449,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0050 : Tree := (.leaf [o17x4444,o17x4335])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0051 : Tree := (.split [o17x4330, o17x4342, o17x3292,
    o17x4351, o17x3813, o17x3287, o17x4270, o17x4314,
   o17x3081, o17x4565, o17x4407, o17x4573] q17x6f3_part_0047 q17x6f3_part_0048 q17x6f3_part_0049
    q17x6f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0052 : Tree := (.leaf [o17x4330,
   o17x4351, o17x4335, o17x3081, o17x4422])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0053 : Tree := (.leaf
    [o17x4330,o17x4351,o17x3287,o17x3275,o17x3081,o17x3831,o17x3761])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0054 : Tree := (.leaf [o17x4579, o17x3501, o17x4342,
    o17x4378, o17x4580, o17x3287, o17x3494, o17x3831,
   o17x3399, o17x3561, o17x3761])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0055 : Tree := (.leaf [o17x3375,o17x3525,o17x4335])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0056 : Tree := (.split [o17x3292, o17x4574, o17x3815,
    o17x4314, o17x3417, o17x4575, o17x4444, o17x3735,
   o17x3395, o17x4565, o17x4576, o17x4577, o17x3790, o17x3276, o17x4578] q17x6f3_part_0052
    q17x6f3_part_0053 q17x6f3_part_0054 q17x6f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0057 : Tree := (.leaf [o17x3375,o17x4330,o17x3525])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0058 : Tree := (.split [o17x3272, o17x3273, o17x4331,
    o17x3301, o17x4563, o17x3285, o17x4284, o17x4567,
   o17x4564, o17x4353, o17x4568, o17x3757, o17x3274, o17x3264, o17x4569, o17x3782, o17x4433,
   o17x4561, o17x3722, o17x4566, o17x4570, o17x4571, o17x3723, o17x3284, o17x4572, o17x3234]
    q17x6f3_part_0046 q17x6f3_part_0051 q17x6f3_part_0056 q17x6f3_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0059 : Tree := (.leaf [o17x4351, o17x4583])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0060 : Tree := (.leaf [o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0061 : Tree := (.leaf [o17x4583])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0062 : Tree := (.leaf [o17x4289,o17x4583])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0063 : Tree := (.split [o17x4331, o17x3138, o17x4490,
    o17x3207, o17x3784, o17x4420] q17x6f3_part_0059 q17x6f3_part_0060 q17x6f3_part_0061
    q17x6f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0064 : Tree := (.leaf [o17x4327,o17x3138,o17x4420])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0065 : Tree := (.leaf [o17x3272,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0066 : Tree := (.leaf [o17x3272,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0067 : Tree := (.leaf [o17x3116,o17x4420])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0068 : Tree := (.split
    [o17x4331,o17x4351,o17x3351,o17x4584,o17x4283] q17x6f3_part_0064 q17x6f3_part_0065
    q17x6f3_part_0066 q17x6f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0069 : Tree := (.leaf [o17x3557, o17x4490, o17x3116,
    o17x4289, o17x4372])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0070 : Tree := (.leaf [o17x3272,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0071 : Tree := (.leaf [o17x3272,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0072 : Tree := (.leaf [o17x3557,o17x4490,o17x3396,o17x4372])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0073 : Tree := (.split [o17x4369, o17x4568, o17x4575,
    o17x3753, o17x3351, o17x4433, o17x4584, o17x4577,
   o17x4283, o17x4585] q17x6f3_part_0069 q17x6f3_part_0070 q17x6f3_part_0071 q17x6f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0074 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0075 : Tree := (.leaf [o17x4568])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0076 : Tree := (.leaf [o17x4568,o17x4575,o17x3545,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0077 : Tree := (.leaf [o17x4575,o17x3545,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0078 : Tree := (.split [o17x3438, o17x4266, o17x3557,
    o17x4490, o17x3116, o17x4289, o17x3753, o17x3351,
   o17x3784, o17x4583, o17x4372] q17x6f3_part_0074 q17x6f3_part_0075 q17x6f3_part_0076
    q17x6f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0079 : Tree := (.split [o17x3375, o17x4330, o17x3525,
    o17x3301, o17x4284, o17x3293, o17x4567, o17x4347,
   o17x3779, o17x3266, o17x4421, o17x4564, o17x4271, o17x3349, o17x3757, o17x4559, o17x3274,
   o17x4335, o17x4428, o17x3782, o17x3726, o17x4422, o17x3790, o17x3561, o17x4405, o17x4581,
   o17x4582] q17x6f3_part_0063 q17x6f3_part_0068 q17x6f3_part_0073 q17x6f3_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0080 : Tree := (.split [o17x3295, o17x3484, o17x4550,
    o17x4309, o17x3357, o17x4315, o17x3362,
    o17x3372, o17x4414, o17x3562, o17x4316, o17x3466, o17x3506, o17x4551, o17x3546, o17x3748,
    o17x4552, o17x3712, o17x4553, o17x3714, o17x4426, o17x4321, o17x4431, o17x4554, o17x4555,
    o17x4556, o17x3373, o17x4557, o17x3348, o17x4392, o17x4558, o17x4366, o17x4417, o17x4403,
    o17x3559, o17x4325, o17x3308] q17x6f3_part_0020 q17x6f3_part_0041 q17x6f3_part_0058
    q17x6f3_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0081 : Tree := (.leaf [o17x3748])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0083 : Tree := (.leaf [o17x3782])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0084 : Tree := (.leaf [o17x3782,o17x3748])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0085 : Tree := (.split [o17x3239, o17x3107, o17x3149,
    o17x3562, o17x4356, o17x4358, o17x4431] q17x6f3_part_0081 q17x6f3_part_0082 q17x6f3_part_0083
    q17x6f3_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0086 : Tree := (.leaf
    [o17x4377,o17x3137,o17x4313,o17x3239,o17x3149,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0087 : Tree := (.leaf [o17x3239,o17x3107])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0088 : Tree := (.leaf [o17x3137,o17x3239,o17x3827])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0089 : Tree := (.leaf [o17x3107,o17x3827])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0090 : Tree := (.leaf [o17x3107,o17x3827])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0091 : Tree := (.split [o17x4377,o17x4313,o17x4378,o17x3414]
    q17x6f3_part_0087 q17x6f3_part_0088 q17x6f3_part_0089 q17x6f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0092 : Tree := (.leaf [o17x3239, o17x3107])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0093 : Tree := (.leaf [o17x3239,o17x3107])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0094 : Tree := (.leaf [o17x4313,o17x4564])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0095 : Tree := (.leaf [o17x4564])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0096 : Tree := (.split [o17x3562, o17x3782, o17x4358,
    o17x3748, o17x4431, o17x4557, o17x4390, o17x3761] q17x6f3_part_0092 q17x6f3_part_0093
    q17x6f3_part_0094 q17x6f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0097 : Tree := (.split [o17x4330, o17x3237, o17x3189,
    o17x4342, o17x3238, o17x4351, o17x4414, o17x3264, o17x3321,
   o17x3081, o17x3147, o17x4385, o17x4593, o17x4426, o17x4299, o17x4392, o17x3355] q17x6f3_part_0085
    q17x6f3_part_0086 q17x6f3_part_0091 q17x6f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0098 : Tree := (.leaf [o17x3237, o17x3137, o17x3239,
    o17x3264, o17x4355, o17x3147])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0099 : Tree := (.leaf
    [o17x3237,o17x3137,o17x4381,o17x3239,o17x4355,o17x3391])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0100 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0101 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0104 : Tree := (.split
    [o17x3137,o17x4381,o17x4382,o17x4355,o17x3391,o17x4370] q17x6f3_part_0100 q17x6f3_part_0101
    q17x6f3_part_0102 q17x6f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0105 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0106 : Tree := (.leaf [o17x3239])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0107 : Tree := (.leaf [o17x4355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0109 : Tree := (.split
    [o17x3237,o17x3137,o17x4381,o17x3391,o17x4426] q17x6f3_part_0105 q17x6f3_part_0106
    q17x6f3_part_0107 q17x6f3_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0110 : Tree := (.split [o17x4330, o17x4377, o17x3189,
    o17x3155, o17x3238, o17x4313, o17x4378, o17x4351,
   o17x3414, o17x4414, o17x3081, o17x3499, o17x4385, o17x3298, o17x3165, o17x4380] q17x6f3_part_0098
    q17x6f3_part_0099 q17x6f3_part_0104 q17x6f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0111 : Tree := (.leaf [o17x4330, o17x3237, o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0112 : Tree := (.leaf [o17x4330,o17x4382])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0113 : Tree := (.leaf [o17x4579,o17x4443])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0114 : Tree := (.leaf [o17x4579,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0115 : Tree := (.split [o17x4313, o17x4567, o17x3081,
    o17x4385, o17x4299] q17x6f3_part_0111 q17x6f3_part_0112 q17x6f3_part_0113 q17x6f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0116 : Tree := (.leaf [o17x4330,o17x3137])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0117 : Tree := (.leaf [o17x3137,o17x4355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0118 : Tree := (.leaf [o17x3515])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0120 : Tree := (.split
    [o17x4579,o17x4328,o17x4313,o17x3518,o17x4370] q17x6f3_part_0116 q17x6f3_part_0117
    q17x6f3_part_0118 q17x6f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0121 : Tree := (.leaf [o17x4313,o17x4370])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0122 : Tree := (.leaf [o17x4313,o17x4370])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0123 : Tree := (.leaf [o17x4313,o17x3494,o17x4370])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0124 : Tree := (.leaf [o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0125 : Tree := (.split
    [o17x4579,o17x3501,o17x3515,o17x3518,o17x4597] q17x6f3_part_0121 q17x6f3_part_0122
    q17x6f3_part_0123 q17x6f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0126 : Tree := (.leaf [o17x4299])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0127 : Tree := (.leaf [o17x4313,o17x4597])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0128 : Tree := (.leaf [o17x3515,o17x3393,o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0129 : Tree := (.leaf [o17x3393,o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0130 : Tree := (.split [o17x4579,o17x3501,o17x4576]
    q17x6f3_part_0126 q17x6f3_part_0127 q17x6f3_part_0128 q17x6f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0131 : Tree := (.split [o17x4377, o17x3189, o17x3155,
    o17x3371, o17x4378, o17x4381, o17x4439, o17x3240,
   o17x4594, o17x3827, o17x3414, o17x3314, o17x3274, o17x3315, o17x3391, o17x4436, o17x3298,
   o17x3399, o17x4595, o17x4596] q17x6f3_part_0115 q17x6f3_part_0120 q17x6f3_part_0125
    q17x6f3_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0132 : Tree := (.leaf [o17x4563])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0133 : Tree := (.leaf [o17x3237,o17x4358,o17x3831])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0134 : Tree := (.leaf [o17x4563,o17x3414,o17x3831])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0135 : Tree := (.leaf [o17x4563,o17x3831])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0136 : Tree := (.split [o17x4330, o17x4351, o17x3813,
    o17x4332, o17x3562, o17x3081, o17x4385, o17x3731, o17x3748,
   o17x4426, o17x4392, o17x3355] q17x6f3_part_0132 q17x6f3_part_0133 q17x6f3_part_0134
    q17x6f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0137 : Tree := (.leaf [o17x3237, o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0138 : Tree := (.leaf [o17x3237,o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0139 : Tree := (.leaf [o17x4579,o17x4313])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0140 : Tree := (.leaf [o17x3237,o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0141 : Tree := (.split [o17x4330, o17x4377, o17x3189,
    o17x4378, o17x4351, o17x3827, o17x3414, o17x4332,
   o17x3081, o17x4385, o17x3298] q17x6f3_part_0137 q17x6f3_part_0138 q17x6f3_part_0139
    q17x6f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0142 : Tree := (.leaf [o17x4563, o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0143 : Tree := (.leaf [o17x4299,o17x4596])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0144 : Tree := (.leaf [o17x4563,o17x4446])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0145 : Tree := (.leaf [o17x4563,o17x4446])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0146 : Tree := (.split [o17x4579, o17x4599, o17x4377,
    o17x3501, o17x4378, o17x3240, o17x3414, o17x3315,
   o17x4576, o17x3298, o17x4577, o17x3399, o17x4600] q17x6f3_part_0142 q17x6f3_part_0143
    q17x6f3_part_0144 q17x6f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0147 : Tree := (.leaf [o17x4330, o17x4351,
   o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0148 : Tree := (.leaf
    [o17x4579,o17x4351,o17x3414,o17x4426,o17x3355])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0149 : Tree := (.leaf [o17x4579,o17x3414,o17x3393,o17x3494])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0150 : Tree := (.leaf [o17x4579,o17x3494,o17x3726,o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0151 : Tree := (.split [o17x4563, o17x3501, o17x4378,
    o17x3417, o17x3349, o17x4576, o17x4449, o17x4577,
   o17x3748, o17x3831, o17x3399, o17x4600, o17x4555, o17x3465] q17x6f3_part_0147 q17x6f3_part_0148
    q17x6f3_part_0149 q17x6f3_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0152 : Tree := (.split [o17x4342, o17x3371, o17x4567,
    o17x4564, o17x3372, o17x4414, o17x3274, o17x3264,
   o17x3735, o17x4569, o17x3782, o17x4551, o17x4571, o17x4431, o17x4598, o17x3761] q17x6f3_part_0136
    q17x6f3_part_0141 q17x6f3_part_0146 q17x6f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0153 : Tree := (.split [o17x3272, o17x3273, o17x4331,
    o17x3301, o17x3285, o17x3292, o17x3293, o17x3815,
   o17x3295, o17x3287, o17x4314, o17x3267, o17x3361, o17x4586, o17x3729, o17x3506, o17x3275,
   o17x4561, o17x3722, o17x4587, o17x4588, o17x3233, o17x3723, o17x3284, o17x4589, o17x3339,
   o17x4590, o17x3276, o17x4572, o17x4591, o17x4592, o17x4573, o17x3305, o17x4558] q17x6f3_part_0097
    q17x6f3_part_0110 q17x6f3_part_0131 q17x6f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0154 : Tree := (.leaf [o17x3287, o17x3726])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0155 : Tree := (.leaf [o17x3815,o17x3287])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0156 : Tree := (.leaf [o17x4446])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0157 : Tree := (.leaf [o17x4444])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0158 : Tree := (.split [o17x3292, o17x3274, o17x3735,
   o17x3394, o17x3561, o17x3759] q17x6f3_part_0154 q17x6f3_part_0155 q17x6f3_part_0156
    q17x6f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0159 : Tree := (.leaf [o17x4342,o17x3815])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0160 : Tree := (.leaf [o17x3815])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0161 : Tree := (.leaf [o17x4608,o17x4609])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0162 : Tree := (.leaf [o17x4608,o17x3561])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0163 : Tree := (.split [o17x4377,o17x3292,o17x3274,o17x4446]
    q17x6f3_part_0159 q17x6f3_part_0160 q17x6f3_part_0161 q17x6f3_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0164 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0165 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0166 : Tree := (.split [o17x3301, o17x4563, o17x3285,
   o17x4574, o17x3240, o17x3264, o17x3393, o17x4566, o17x3748, o17x3723, o17x4572, o17x3737,
   o17x3254, o17x4578, o17x4605, o17x4606, o17x4607] q17x6f3_part_0158 q17x6f3_part_0163
    q17x6f3_part_0164 q17x6f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0167 : Tree := (.leaf [o17x3189, o17x3274])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0168 : Tree := (.leaf [o17x3189,o17x3155,o17x3274])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0169 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0170 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0171 : Tree := (.split [o17x4436, o17x3298, o17x3723,
    o17x4609,
   o17x4572, o17x3734, o17x4605] q17x6f3_part_0167 q17x6f3_part_0168 q17x6f3_part_0169
    q17x6f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0172 : Tree := (.leaf [o17x3155, o17x4572])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0173 : Tree := (.leaf [o17x3155,o17x4614])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0174 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0175 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0176 : Tree := (.split [o17x3272, o17x3189, o17x3815,
    o17x3274, o17x3515, o17x4613, o17x3248, o17x3723,
   o17x4597, o17x3829] q17x6f3_part_0172 q17x6f3_part_0173 q17x6f3_part_0174 q17x6f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0177 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0178 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0179 : Tree := (.split [o17x3301, o17x4377, o17x4381,
    o17x3752, o17x3240, o17x3287, o17x3729, o17x3244,
   o17x3735, o17x4446, o17x3393, o17x4610, o17x3187, o17x3305, o17x3497, o17x3254, o17x4611,
   o17x4612, o17x4585, o17x4401, o17x4607] q17x6f3_part_0171 q17x6f3_part_0176 q17x6f3_part_0177
    q17x6f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0180 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0181 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0182 : Tree := (.split [o17x4579, o17x4599, o17x3738,
    o17x3258, o17x3501, o17x3371, o17x4378, o17x4439,
   o17x4374, o17x4594, o17x3414, o17x4575, o17x4601, o17x3358, o17x3466, o17x3467, o17x3494,
   o17x4576, o17x4449, o17x4577, o17x3741, o17x3831, o17x3399, o17x4600, o17x4602, o17x4603,
   o17x3276, o17x3465, o17x3761, o17x4604, o17x3746] q17x6f3_part_0166 q17x6f3_part_0179
    q17x6f3_part_0180 q17x6f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0183 : Tree := (.leaf [o17x4347, o17x4289])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0184 : Tree := (.leaf [o17x4347,o17x4289,o17x4568,o17x3467])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0185 : Tree := (.leaf [o17x4574,o17x4289,o17x4568,o17x3467])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0186 : Tree := (.leaf [o17x4301,o17x3415,o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0187 : Tree := (.split [o17x4548,
   o17x3480, o17x3438, o17x4266, o17x3779, o17x3372, o17x4372, o17x4417, o17x3487, o17x4623]
    q17x6f3_part_0183 q17x6f3_part_0184 q17x6f3_part_0185 q17x6f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0188 : Tree := (.leaf [o17x4330, o17x3480, o17x4266,
    o17x4372, o17x4417, o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0189 : Tree := (.leaf
    [o17x4330,o17x3273,o17x3357,o17x3417,o17x4576,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0190 : Tree := (.leaf [o17x4440,o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0191 : Tree := (.leaf
    [o17x3480,o17x4625,o17x3357,o17x4576,o17x3487,o17x4626])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0192 : Tree := (.split [o17x3438, o17x4574, o17x4369,
    o17x4568, o17x3372, o17x4565, o17x4624, o17x3284,
   o17x4276] q17x6f3_part_0188 q17x6f3_part_0189 q17x6f3_part_0190 q17x6f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0193 : Tree := (.leaf [o17x3152])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0194 : Tree := (.leaf [o17x3273])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0195 : Tree := (.leaf [o17x3152,o17x4586])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0196 : Tree := (.leaf [o17x4301])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0197 : Tree := (.split
    [o17x4440,o17x4441,o17x4574,o17x4369,o17x3284] q17x6f3_part_0193 q17x6f3_part_0194
    q17x6f3_part_0195 q17x6f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0199 : Tree := (.leaf [o17x4568])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0200 : Tree := (.leaf [o17x4440])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0201 : Tree := (.leaf [o17x4440])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0202 : Tree := (.split
    [o17x4301,o17x3438,o17x4266,o17x4574,o17x4625,o17x3779,o17x3415,o17x3531] q17x6f3_part_0198
    q17x6f3_part_0199 q17x6f3_part_0200 q17x6f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0203 : Tree := (.split [o17x3375, o17x3525, o17x4346,
    o17x4550, o17x4564, o17x4292,
   o17x3753, o17x3562, o17x4335, o17x4619, o17x3582, o17x4620, o17x4621, o17x3782, o17x4584,
   o17x3545, o17x3546, o17x3748, o17x4422, o17x3398, o17x3447, o17x3723, o17x3790, o17x3184,
   o17x4405, o17x4321, o17x4555, o17x3716, o17x3229, o17x4607, o17x4622] q17x6f3_part_0187
    q17x6f3_part_0192 q17x6f3_part_0197 q17x6f3_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0205 : Tree := (.leaf [o17x4579])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0206 : Tree := (.leaf [o17x4579])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0207 : Tree := (.leaf [o17x3395])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0208 : Tree := (.split [o17x3375,
   o17x3272, o17x3525, o17x3416, o17x4335, o17x4619, o17x4620, o17x4433, o17x3447, o17x4405,
   o17x4321] q17x6f3_part_0204 q17x6f3_part_0205 q17x6f3_part_0206 q17x6f3_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0209 : Tree := (.leaf [o17x3375, o17x3525, o17x4321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0210 : Tree := (.leaf
    [o17x3292,o17x4378,o17x3399,o17x4603,o17x4321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0211 : Tree := (.leaf
    [o17x3525,o17x3292,o17x4378,o17x4422,o17x3399,o17x4603,o17x3737])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0212 : Tree := (.leaf [o17x3375,o17x3525,o17x4378,o17x4321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0213 : Tree := (.split [o17x3272, o17x4579, o17x4599,
    o17x3501, o17x3393, o17x3831, o17x4570, o17x3765,
   o17x3254] q17x6f3_part_0209 q17x6f3_part_0210 q17x6f3_part_0211 q17x6f3_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0214 : Tree := (.leaf [o17x3768, o17x3447,
   o17x4321])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0215 : Tree := (.leaf [o17x3741,o17x3399,o17x3737,o17x3254])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0216 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0217 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0218 : Tree := (.split [o17x4440, o17x4579, o17x4599,
    o17x3525, o17x3480, o17x3501, o17x4378, o17x4381,
   o17x4629, o17x3393, o17x4422, o17x3831, o17x4603, o17x4454] q17x6f3_part_0214 q17x6f3_part_0215
    q17x6f3_part_0216 q17x6f3_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0219 : Tree := (.leaf [o17x3375, o17x4620])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0220 : Tree := (.leaf [o17x4579])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0221 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0222 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0223 : Tree := (.split [o17x4440, o17x3525, o17x3768,
    o17x3480, o17x4346, o17x4441, o17x4625, o17x4629,
   o17x4335, o17x4619, o17x3395, o17x4422, o17x3447, o17x4405, o17x4630, o17x4454] q17x6f3_part_0219
    q17x6f3_part_0220 q17x6f3_part_0221 q17x6f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0224 : Tree := (.split [o17x3273, o17x4574, o17x4580,
    o17x4550, o17x4564, o17x3417, o17x4586, o17x4568,
   o17x3394, o17x3782, o17x4551, o17x4565, o17x4576, o17x3722, o17x4584, o17x4577, o17x3546,
   o17x3748, o17x3723, o17x3284, o17x3548, o17x4602, o17x4555, o17x4627, o17x4628, o17x4558,
   o17x4417, o17x3746, o17x4606, o17x4607, o17x3487, o17x4626, o17x4622] q17x6f3_part_0208
    q17x6f3_part_0213 q17x6f3_part_0218 q17x6f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0225 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0226 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0227 : Tree := (.split [o17x3301, o17x4563, o17x3285,
    o17x3371, o17x3293, o17x3778, o17x4594, o17x3349,
   o17x3757, o17x4575, o17x4444, o17x3274, o17x3264, o17x3396, o17x3494, o17x4566, o17x3507,
   o17x3561, o17x3276, o17x4572, o17x4432, o17x4556, o17x4615, o17x3234, o17x4616, o17x3734,
   o17x3759, o17x3761, o17x4578, o17x3369, o17x4605, o17x4617, o17x4585, o17x3370, o17x4582,
   o17x3468, o17x4618] q17x6f3_part_0203 q17x6f3_part_0224 q17x6f3_part_0225 q17x6f3_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x6f3_part_0228 : Tree := (.split [] q17x6f3_part_0080 q17x6f3_part_0153
    q17x6f3_part_0182 q17x6f3_part_0227)

/-- Generated certificate tree. -/
noncomputable def q17x6f3 : Tree := q17x6f3_part_0228
theorem okq17x6f3 : (covered 17 dirs17 (3, 0, 1) (0, -1, 0) (1, 0, 1) q17x6f3 |||
  (sunMask% [
      "91000002200000001z143/3000000008z98/8z54/1z36/16000006004z11/4008002z19/1z66/2",
      "b00000b00604z25/4z25/90008z62/a8z28/1402z43/200000000011z18/1z220/205020004000",
      "00008dz21/1a00005a0302az16/41z57/2z28/8z13/8z34/900050202000000008z20/68106810",
      "50208000041z15/2z42/a001000040020000004z57/480018100000408004z59/3z16/1z25/202",
      "z18/4z49/1c01000018022008004z27/8z380/2z133/8z26/1z113/8z60/4z18/22z236/4z76/1",
      "z20/4z37/4008002z750/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
