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
noncomputable def q17x6f4_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0002 : Tree := (.leaf [o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0004 : Tree := (.split [o17x4267, o17x3183] q17x6f4_part_0000
    q17x6f4_part_0001 q17x6f4_part_0002 q17x6f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0009 : Tree := (.split [o17x4267,o17x3152,o17x3582]
    q17x6f4_part_0005 q17x6f4_part_0006 q17x6f4_part_0007 q17x6f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0010 : Tree := (.leaf [o17x4345,o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0011 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0012 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0013 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0014 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0015 : Tree := (.split [o17x4345] q17x6f4_part_0011
    q17x6f4_part_0012 q17x6f4_part_0013 q17x6f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0016 : Tree := (.split [o17x4301, o17x3104, o17x4303,
    o17x3065, o17x3108, o17x4369, o17x4268,
    o17x3110, o17x4307, o17x4427, o17x4289, o17x4290, o17x3207, o17x4271, o17x4485, o17x4293,
    o17x4294, o17x3214, o17x4507, o17x4482] q17x6f4_part_0004 q17x6f4_part_0009 q17x6f4_part_0010
    q17x6f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0021 : Tree := (.split [o17x4301, o17x4267, o17x4307,
    o17x4485,
   o17x4334, o17x4545] q17x6f4_part_0017 q17x6f4_part_0018 q17x6f4_part_0019 q17x6f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0022 : Tree := (.leaf
    [o17x4330,o17x4423,o17x4331,o17x4267,o17x3349])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0023 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0024 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0026 : Tree := (.leaf [o17x3778])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0027 : Tree := (.split
    [o17x4301,o17x4345,o17x4510,o17x4307,o17x4485,o17x4545] q17x6f4_part_0023 q17x6f4_part_0024
    q17x6f4_part_0025 q17x6f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0028 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0029 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0030 : Tree := (.leaf [o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0031 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0032 : Tree := (.split [o17x4301,o17x4330,o17x3778,o17x4629]
    q17x6f4_part_0028 q17x6f4_part_0029 q17x6f4_part_0030 q17x6f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0033 : Tree := (.split [o17x3104, o17x3237, o17x4303,
    o17x3065, o17x4337, o17x3143, o17x4284, o17x4266,
   o17x3152, o17x4268, o17x4427, o17x4289, o17x3207, o17x4271, o17x4293, o17x3582, o17x3083,
   o17x3087, o17x3214, o17x4276, o17x4507] q17x6f4_part_0021 q17x6f4_part_0022 q17x6f4_part_0027
    q17x6f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0034 : Tree := (.leaf [o17x4303, o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0035 : Tree := (.leaf [o17x4303,o17x4268,o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0037 : Tree := (.leaf [o17x4303,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0038 : Tree := (.split [o17x3065,
   o17x3645] q17x6f4_part_0034 q17x6f4_part_0035 q17x6f4_part_0036 q17x6f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0039 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0040 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0041 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0042 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0043 : Tree := (.split [o17x4303,o17x3065,o17x4369,o17x4634]
    q17x6f4_part_0039 q17x6f4_part_0040 q17x6f4_part_0041 q17x6f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0044 : Tree := (.leaf [o17x4398,o17x3645])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0045 : Tree := (.leaf [o17x4303,o17x3065,o17x3645])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0046 : Tree := (.leaf [o17x4625,o17x4398,o17x4512])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0047 : Tree := (.leaf [o17x4303,o17x4625,o17x4635])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0048 : Tree := (.split [o17x3589,o17x3669,o17x4341,o17x4511]
    q17x6f4_part_0044 q17x6f4_part_0045 q17x6f4_part_0046 q17x6f4_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0049 : Tree := (.leaf [o17x3065,o17x4369])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0050 : Tree := (.leaf [o17x3375,o17x3065,o17x4369])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0051 : Tree := (.leaf [o17x3375,o17x4543])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0052 : Tree := (.leaf [o17x3375,o17x4543])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0053 : Tree := (.split
    [o17x4303,o17x4427,o17x4511,o17x4635,o17x4562] q17x6f4_part_0049 q17x6f4_part_0050
    q17x6f4_part_0051 q17x6f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0054 : Tree := (.split [o17x4301, o17x3104, o17x4345,
    o17x4510, o17x3779, o17x4307, o17x4289, o17x4290,
   o17x4489, o17x3207, o17x4485, o17x4293, o17x4294, o17x3604, o17x3605, o17x3214, o17x4632,
   o17x3672, o17x3373, o17x4507, o17x4482, o17x4633, o17x4499, o17x3434] q17x6f4_part_0038
    q17x6f4_part_0043 q17x6f4_part_0048 q17x6f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0055 : Tree := (.leaf [o17x3065, o17x4268, o17x4489,
    o17x3207, o17x4271, o17x4293, o17x3582])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0056 : Tree := (.leaf
    [o17x3375,o17x3104,o17x3065,o17x4337,o17x3207,o17x4271,o17x4545])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0057 : Tree := (.leaf
    [o17x3375,o17x3065,o17x4543,o17x4489,o17x3214,o17x4511,o17x3572])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0058 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0059 : Tree := (.leaf [o17x3753])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0060 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0061 : Tree := (.leaf [o17x3753])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0062 : Tree := (.split
    [o17x3375,o17x4337,o17x4489,o17x3582,o17x3214] q17x6f4_part_0058 q17x6f4_part_0059
    q17x6f4_part_0060 q17x6f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0063 : Tree := (.split [o17x4301, o17x4303, o17x4345,
    o17x3143, o17x4510, o17x3778, o17x3152, o17x4369,
   o17x3779, o17x4634, o17x4307, o17x4427, o17x4289, o17x4485, o17x3757, o17x4635, o17x3373,
   o17x4562] q17x6f4_part_0055 q17x6f4_part_0056 q17x6f4_part_0057 q17x6f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0064 : Tree := (.split [o17x3142, o17x3768, o17x3066,
    o17x4346, o17x3105, o17x4285, o17x3223,
    o17x3557, o17x4412, o17x4288, o17x3109, o17x3205, o17x3266, o17x3117, o17x4292, o17x3603,
    o17x3232, o17x4424, o17x3578, o17x4428, o17x4486, o17x4476, o17x3772, o17x4277, o17x3765,
    o17x3692, o17x3774, o17x4493, o17x4322, o17x3700, o17x3716, o17x4300, o17x4547, o17x4631,
    o17x3100] q17x6f4_part_0016 q17x6f4_part_0033 q17x6f4_part_0054 q17x6f4_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0065 : Tree := (.leaf [o17x3104, o17x3142, o17x3065,
    o17x3155,
   o17x4293])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0070 : Tree := (.split
    [o17x3375,o17x3155,o17x3778,o17x4425,o17x3757,o17x3548] q17x6f4_part_0066 q17x6f4_part_0067
    q17x6f4_part_0068 q17x6f4_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0071 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0072 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0073 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0074 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0075 : Tree := (.split [o17x3375,o17x3104,o17x3541,o17x4307]
    q17x6f4_part_0071 q17x6f4_part_0072 q17x6f4_part_0073 q17x6f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0076 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0077 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0078 : Tree := (.leaf [o17x4307])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0080 : Tree := (.split
    [o17x3375,o17x3301,o17x3438,o17x3778,o17x3757,o17x3548] q17x6f4_part_0076 q17x6f4_part_0077
    q17x6f4_part_0078 q17x6f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0081 : Tree := (.split [o17x4330, o17x3237, o17x4331,
    o17x4303, o17x3066, o17x4346, o17x3105, o17x3138,
   o17x3223, o17x3152, o17x3779, o17x4427, o17x3207, o17x4271, o17x3349, o17x4424, o17x3784,
   o17x4348, o17x4392, o17x4417, o17x3097] q17x6f4_part_0065 q17x6f4_part_0070 q17x6f4_part_0075
    q17x6f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0086 : Tree := (.split [o17x3155, o17x4427, o17x4424]
    q17x6f4_part_0082 q17x6f4_part_0083 q17x6f4_part_0084 q17x6f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0090 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0091 : Tree := (.split [o17x3155,o17x4374] q17x6f4_part_0087
    q17x6f4_part_0088 q17x6f4_part_0089 q17x6f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0092 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0093 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0094 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0095 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0096 : Tree := (.split [o17x3301] q17x6f4_part_0092
    q17x6f4_part_0093 q17x6f4_part_0094 q17x6f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0097 : Tree := (.leaf [o17x3301,o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0098 : Tree := (.split [o17x3375, o17x4330, o17x3237,
    o17x4331, o17x3223, o17x4351, o17x3778, o17x3152,
   o17x3779, o17x3157, o17x4309, o17x3207, o17x4271, o17x3349, o17x3757, o17x3372, o17x3562,
   o17x3784, o17x3546, o17x3284] q17x6f4_part_0086 q17x6f4_part_0091 q17x6f4_part_0096
    q17x6f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0099 : Tree := (.leaf [o17x4301, o17x4330, o17x4331,
    o17x3066, o17x3207, o17x4271, o17x3548])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0100 : Tree := (.leaf
    [o17x4331,o17x3223,o17x3207,o17x4271,o17x3349,o17x3753,o17x4424])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0101 : Tree := (.leaf [o17x4489])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0102 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0103 : Tree := (.leaf [o17x4489])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0104 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0105 : Tree := (.split
    [o17x4301,o17x3066,o17x3753,o17x4424,o17x4417] q17x6f4_part_0101 q17x6f4_part_0102
    q17x6f4_part_0103 q17x6f4_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0106 : Tree := (.leaf
    [o17x4301,o17x4331,o17x3415,o17x3753,o17x4638,o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0107 : Tree := (.split [o17x3375, o17x3237, o17x3301,
    o17x4346, o17x3438, o17x3280, o17x3778, o17x3152,
   o17x3779, o17x4307, o17x3157, o17x4427, o17x4289, o17x4485, o17x3757, o17x3609, o17x4475,
   o17x4637] q17x6f4_part_0099 q17x6f4_part_0100 q17x6f4_part_0105 q17x6f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0108 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0109 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0110 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0111 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0112 : Tree := (.split [o17x3237, o17x4331,
   o17x3280, o17x3157] q17x6f4_part_0108 q17x6f4_part_0109 q17x6f4_part_0110 q17x6f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0113 : Tree := (.leaf [o17x3237,o17x3223,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0114 : Tree := (.leaf [o17x3237,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0115 : Tree := (.leaf [o17x3237,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0117 : Tree := (.split [o17x4331,o17x4403] q17x6f4_part_0113
    q17x6f4_part_0114 q17x6f4_part_0115 q17x6f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0118 : Tree := (.leaf [o17x4301,o17x4331,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0119 : Tree := (.leaf [o17x4331,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0120 : Tree := (.leaf [o17x4301,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0121 : Tree := (.leaf [o17x4301,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0122 : Tree := (.split
    [o17x3237,o17x3152,o17x3609,o17x4637,o17x3487] q17x6f4_part_0118 q17x6f4_part_0119
    q17x6f4_part_0120 q17x6f4_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0123 : Tree := (.leaf [o17x3237,o17x4331,o17x4403])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0124 : Tree := (.leaf [o17x3293,o17x4403])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0125 : Tree := (.leaf [o17x3237,o17x3441,o17x4637])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0126 : Tree := (.leaf [o17x3293,o17x3441,o17x3545])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0127 : Tree := (.split [o17x4594,o17x4550,o17x3274,o17x3487]
    q17x6f4_part_0123 q17x6f4_part_0124 q17x6f4_part_0125 q17x6f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0128 : Tree := (.split [o17x3375, o17x4330, o17x3301,
    o17x3438, o17x4567, o17x3779, o17x4289, o17x4564,
   o17x4271, o17x3349, o17x3757, o17x3372, o17x3753, o17x4619, o17x4475, o17x3784, o17x3546,
   o17x4639, o17x3790, o17x4583, o17x4417, o17x4640, o17x4604] q17x6f4_part_0112 q17x6f4_part_0117
    q17x6f4_part_0122 q17x6f4_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0129 : Tree := (.split [o17x4423, o17x4548, o17x4337,
    o17x3143, o17x3371, o17x4266, o17x4288, o17x4347,
   o17x4268, o17x4490, o17x3266, o17x3116, o17x4421, o17x4559, o17x4560, o17x4414, o17x3634,
   o17x3781, o17x3582, o17x4636, o17x3326, o17x3782, o17x3351, o17x4422, o17x3800, o17x4480,
   o17x3765, o17x3561, o17x4405, o17x4350, o17x4557, o17x4372, o17x4547, o17x4420, o17x4618]
    q17x6f4_part_0081 q17x6f4_part_0098 q17x6f4_part_0107 q17x6f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0130 : Tree := (.leaf [o17x4490])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0131 : Tree := (.leaf [o17x4346])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0133 : Tree := (.leaf [o17x4346])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0134 : Tree := (.split [o17x4412, o17x3214] q17x6f4_part_0130
    q17x6f4_part_0131 q17x6f4_part_0132 q17x6f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0135 : Tree := (.leaf [o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0136 : Tree := (.leaf [o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0139 : Tree := (.split [o17x4346,o17x4412] q17x6f4_part_0135
    q17x6f4_part_0136 q17x6f4_part_0137 q17x6f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0140 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0141 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0142 : Tree := (.leaf [o17x4496])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0144 : Tree := (.split [o17x4329,o17x3482] q17x6f4_part_0140
    q17x6f4_part_0141 q17x6f4_part_0142 q17x6f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0149 : Tree := (.split [o17x4346,o17x4329] q17x6f4_part_0145
    q17x6f4_part_0146 q17x6f4_part_0147 q17x6f4_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0150 : Tree := (.split [o17x4301, o17x4345, o17x3066,
    o17x3105, o17x3138, o17x4625,
   o17x3779, o17x4307, o17x4290, o17x4489, o17x3604, o17x4428, o17x4644, o17x4480, o17x4537,
   o17x3128, o17x4300] q17x6f4_part_0134 q17x6f4_part_0139 q17x6f4_part_0144 q17x6f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0151 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0152 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0153 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0154 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0155 : Tree := (.split [o17x4625] q17x6f4_part_0151
    q17x6f4_part_0152 q17x6f4_part_0153 q17x6f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0156 : Tree := (.leaf [o17x3753,o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0157 : Tree := (.leaf [o17x3753,o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0158 : Tree := (.leaf [o17x4625])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0159 : Tree := (.leaf [o17x3753,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0160 : Tree := (.split [o17x4284] q17x6f4_part_0156
    q17x6f4_part_0157 q17x6f4_part_0158 q17x6f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0164 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0165 : Tree := (.split [o17x4542] q17x6f4_part_0161
    q17x6f4_part_0162 q17x6f4_part_0163 q17x6f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0166 : Tree := (.leaf [o17x4542,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0167 : Tree := (.split [o17x4301, o17x4345, o17x4346,
    o17x3105, o17x4266, o17x3138, o17x3778, o17x3152,
   o17x3779, o17x3415, o17x4489, o17x4329, o17x4413, o17x4645] q17x6f4_part_0155 q17x6f4_part_0160
    q17x6f4_part_0165 q17x6f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0168 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0169 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0170 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0171 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0172 : Tree := (.split [o17x4301, o17x3779, o17x4480]
    q17x6f4_part_0168 q17x6f4_part_0169 q17x6f4_part_0170 q17x6f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0174 : Tree := (.leaf [o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0175 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0176 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0177 : Tree := (.split [o17x4301,o17x3779,o17x4329,o17x4480]
    q17x6f4_part_0173 q17x6f4_part_0174 q17x6f4_part_0175 q17x6f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0178 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0179 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0180 : Tree := (.split [o17x4345, o17x3480, o17x4542,
    o17x4402, o17x3105, o17x4285, o17x3540, o17x3589,
   o17x3614, o17x4489, o17x3513, o17x3604, o17x3482, o17x3696, o17x4621, o17x4524, o17x3683,
   o17x4637, o17x4646, o17x3797, o17x3517, o17x3400, o17x4537, o17x4300, o17x4544] q17x6f4_part_0172
    q17x6f4_part_0177 q17x6f4_part_0178 q17x6f4_part_0179)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0182 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0183 : Tree := (.leaf [o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0184 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0185 : Tree := (.split [o17x4345,
   o17x4266] q17x6f4_part_0181 q17x6f4_part_0182 q17x6f4_part_0183 q17x6f4_part_0184)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0186 : Tree := (.leaf [o17x4345,o17x4266,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0187 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0188 : Tree := (.leaf [o17x4345,o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0189 : Tree := (.leaf [o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0190 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0191 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0192 : Tree := (.split [o17x3487] q17x6f4_part_0188
    q17x6f4_part_0189 q17x6f4_part_0190 q17x6f4_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0193 : Tree := (.split [o17x4301, o17x3480, o17x4542,
    o17x4346, o17x3105, o17x3778, o17x3152, o17x3779,
   o17x3415, o17x4329, o17x4413, o17x3209, o17x4340, o17x3428, o17x3400] q17x6f4_part_0185
    q17x6f4_part_0186 q17x6f4_part_0187 q17x6f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0194 : Tree := (.split [o17x3375, o17x4423, o17x4548,
    o17x3143, o17x4510, o17x3438, o17x4543, o17x3109,
   o17x4427, o17x4559, o17x3526, o17x3210, o17x3421, o17x3122, o17x4475, o17x3786, o17x3787,
   o17x4584, o17x4641, o17x4642, o17x4643, o17x4479, o17x4511, o17x3791, o17x4483, o17x4631,
   o17x4538, o17x4623] q17x6f4_part_0150 q17x6f4_part_0167 q17x6f4_part_0180 q17x6f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0195 : Tree := (.leaf [o17x4489, o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0196 : Tree := (.leaf [o17x4489,o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0197 : Tree := (.leaf [o17x4489,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0198 : Tree := (.leaf [o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0199 : Tree := (.split [o17x3138] q17x6f4_part_0195
    q17x6f4_part_0196 q17x6f4_part_0197 q17x6f4_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0200 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0201 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0202 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0203 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0204 : Tree := (.split [o17x3441] q17x6f4_part_0200
    q17x6f4_part_0201 q17x6f4_part_0202 q17x6f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0205 : Tree := (.leaf [o17x3480,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0208 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0210 : Tree := (.split [o17x3480] q17x6f4_part_0206
    q17x6f4_part_0207 q17x6f4_part_0208 q17x6f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0211 : Tree := (.split [o17x3375, o17x3301, o17x3143,
    o17x4284, o17x3105, o17x4266,
   o17x3778, o17x4543, o17x4427, o17x4289, o17x3209, o17x3753, o17x3421] q17x6f4_part_0199
    q17x6f4_part_0204 q17x6f4_part_0205 q17x6f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0212 : Tree := (.leaf [o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0213 : Tree := (.leaf [o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0216 : Tree := (.split [o17x3143, o17x3116] q17x6f4_part_0212
    q17x6f4_part_0213 q17x6f4_part_0214 q17x6f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0217 : Tree := (.leaf [o17x3143])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0218 : Tree := (.leaf [o17x3557])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0219 : Tree := (.leaf [o17x3143])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0221 : Tree := (.split [o17x3116,o17x4417] q17x6f4_part_0217
    q17x6f4_part_0218 q17x6f4_part_0219 q17x6f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0226 : Tree := (.split [o17x3143,o17x3210] q17x6f4_part_0222
    q17x6f4_part_0223 q17x6f4_part_0224 q17x6f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0227 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0228 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0230 : Tree := (.leaf [o17x4574])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0231 : Tree := (.split [o17x3210,o17x4446] q17x6f4_part_0227
    q17x6f4_part_0228 q17x6f4_part_0229 q17x6f4_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0232 : Tree := (.split [o17x3375, o17x3301, o17x3285,
    o17x4284, o17x4266, o17x4567, o17x3441, o17x4289,
   o17x4564, o17x3753, o17x3562, o17x3326, o17x3561, o17x3716, o17x3176, o17x4651] q17x6f4_part_0216
    q17x6f4_part_0221 q17x6f4_part_0226 q17x6f4_part_0231)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0233 : Tree := (.leaf [o17x3301,
   o17x3105, o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0234 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0236 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0237 : Tree := (.leaf [o17x4451])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0238 : Tree := (.split [o17x3301,o17x3105] q17x6f4_part_0234
    q17x6f4_part_0235 q17x6f4_part_0236 q17x6f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0239 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0240 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0241 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0242 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0243 : Tree := (.split [o17x4511] q17x6f4_part_0239
    q17x6f4_part_0240 q17x6f4_part_0241 q17x6f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0244 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0245 : Tree := (.split [o17x3375, o17x3480, o17x4542,
    o17x3143, o17x4266, o17x4543, o17x4307, o17x4427,
   o17x4289, o17x4413, o17x3209, o17x3210, o17x3506, o17x4652, o17x4470] q17x6f4_part_0233
    q17x6f4_part_0238 q17x6f4_part_0243 q17x6f4_part_0244)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0246 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0248 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0249 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0250 : Tree := (.split [o17x3375, o17x4594, o17x3210,
    o17x3716] q17x6f4_part_0246 q17x6f4_part_0247 q17x6f4_part_0248 q17x6f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0251 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0252 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0253 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0254 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0255 : Tree := (.split [o17x3375,o17x4594,o17x3716]
    q17x6f4_part_0251 q17x6f4_part_0252 q17x6f4_part_0253 q17x6f4_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0256 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0257 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0258 : Tree := (.split [o17x3301, o17x3480, o17x4542,
    o17x3285, o17x3371, o17x4266, o17x4567, o17x4580,
   o17x4550, o17x4564, o17x4444, o17x3753, o17x3696, o17x4446, o17x4621, o17x3531, o17x3561,
   o17x4572, o17x4615, o17x4635, o17x3535, o17x4628, o17x4454, o17x3497, o17x4470] q17x6f4_part_0250
    q17x6f4_part_0255 q17x6f4_part_0256 q17x6f4_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0259 : Tree := (.split [o17x4301, o17x3142, o17x3768,
    o17x4346, o17x4510, o17x3438, o17x3152, o17x3415,
   o17x4421, o17x4647, o17x4329, o17x3603, o17x4335, o17x4645, o17x3800, o17x3507, o17x3714,
   o17x3791, o17x3373, o17x4648, o17x4649, o17x3631, o17x4650, o17x3374, o17x3559, o17x3407,
   o17x3487, o17x4623] q17x6f4_part_0211 q17x6f4_part_0232 q17x6f4_part_0245 q17x6f4_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x6f4_part_0260 : Tree := (.split [] q17x6f4_part_0064 q17x6f4_part_0129
    q17x6f4_part_0194 q17x6f4_part_0259)

/-- Generated certificate tree. -/
noncomputable def q17x6f4 : Tree := q17x6f4_part_0260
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
