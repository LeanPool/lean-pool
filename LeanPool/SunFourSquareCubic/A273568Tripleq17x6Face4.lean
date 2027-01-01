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
noncomputable def q17x6f4Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0002 : Tree := (.leaf [o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0004 : Tree := (.split [o17x4267, o17x3183] q17x6f4Part0000
    q17x6f4Part0001 q17x6f4Part0002 q17x6f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0009 : Tree := (.split [o17x4267,o17x3152,o17x3582]
    q17x6f4Part0005 q17x6f4Part0006 q17x6f4Part0007 q17x6f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0010 : Tree := (.leaf [o17x4345,o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0011 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0012 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0013 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0014 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0015 : Tree := (.split [o17x4345] q17x6f4Part0011
    q17x6f4Part0012 q17x6f4Part0013 q17x6f4Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0016 : Tree := (.split [o17x4301, o17x3104, o17x4303,
    o17x3065, o17x3108, o17x4369, o17x4268,
    o17x3110, o17x4307, o17x4427, o17x4289, o17x4290, o17x3207, o17x4271, o17x4485, o17x4293,
    o17x4294, o17x3214, o17x4507, o17x4482] q17x6f4Part0004 q17x6f4Part0009 q17x6f4Part0010
    q17x6f4Part0015)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0021 : Tree := (.split [o17x4301, o17x4267, o17x4307,
    o17x4485,
   o17x4334, o17x4545] q17x6f4Part0017 q17x6f4Part0018 q17x6f4Part0019 q17x6f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0022 : Tree := (.leaf
    [o17x4330,o17x4423,o17x4331,o17x4267,o17x3349])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0023 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0024 : Tree := (.leaf [o17x4267])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0026 : Tree := (.leaf [o17x3778])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0027 : Tree := (.split
    [o17x4301,o17x4345,o17x4510,o17x4307,o17x4485,o17x4545] q17x6f4Part0023 q17x6f4Part0024
    q17x6f4Part0025 q17x6f4Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0028 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0029 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0030 : Tree := (.leaf [o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0031 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0032 : Tree := (.split [o17x4301,o17x4330,o17x3778,o17x4629]
    q17x6f4Part0028 q17x6f4Part0029 q17x6f4Part0030 q17x6f4Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0033 : Tree := (.split [o17x3104, o17x3237, o17x4303,
    o17x3065, o17x4337, o17x3143, o17x4284, o17x4266,
   o17x3152, o17x4268, o17x4427, o17x4289, o17x3207, o17x4271, o17x4293, o17x3582, o17x3083,
   o17x3087, o17x3214, o17x4276, o17x4507] q17x6f4Part0021 q17x6f4Part0022 q17x6f4Part0027
    q17x6f4Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0034 : Tree := (.leaf [o17x4303, o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0035 : Tree := (.leaf [o17x4303,o17x4268,o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0037 : Tree := (.leaf [o17x4303,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0038 : Tree := (.split [o17x3065,
   o17x3645] q17x6f4Part0034 q17x6f4Part0035 q17x6f4Part0036 q17x6f4Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0039 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0040 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0041 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0042 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0043 : Tree := (.split [o17x4303,o17x3065,o17x4369,o17x4634]
    q17x6f4Part0039 q17x6f4Part0040 q17x6f4Part0041 q17x6f4Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0044 : Tree := (.leaf [o17x4398,o17x3645])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0045 : Tree := (.leaf [o17x4303,o17x3065,o17x3645])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0046 : Tree := (.leaf [o17x4625,o17x4398,o17x4512])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0047 : Tree := (.leaf [o17x4303,o17x4625,o17x4635])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0048 : Tree := (.split [o17x3589,o17x3669,o17x4341,o17x4511]
    q17x6f4Part0044 q17x6f4Part0045 q17x6f4Part0046 q17x6f4Part0047)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0049 : Tree := (.leaf [o17x3065,o17x4369])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0050 : Tree := (.leaf [o17x3375,o17x3065,o17x4369])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0051 : Tree := (.leaf [o17x3375,o17x4543])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0052 : Tree := (.leaf [o17x3375,o17x4543])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0053 : Tree := (.split
    [o17x4303,o17x4427,o17x4511,o17x4635,o17x4562] q17x6f4Part0049 q17x6f4Part0050
    q17x6f4Part0051 q17x6f4Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0054 : Tree := (.split [o17x4301, o17x3104, o17x4345,
    o17x4510, o17x3779, o17x4307, o17x4289, o17x4290,
   o17x4489, o17x3207, o17x4485, o17x4293, o17x4294, o17x3604, o17x3605, o17x3214, o17x4632,
   o17x3672, o17x3373, o17x4507, o17x4482, o17x4633, o17x4499, o17x3434] q17x6f4Part0038
    q17x6f4Part0043 q17x6f4Part0048 q17x6f4Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0055 : Tree := (.leaf [o17x3065, o17x4268, o17x4489,
    o17x3207, o17x4271, o17x4293, o17x3582])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0056 : Tree := (.leaf
    [o17x3375,o17x3104,o17x3065,o17x4337,o17x3207,o17x4271,o17x4545])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0057 : Tree := (.leaf
    [o17x3375,o17x3065,o17x4543,o17x4489,o17x3214,o17x4511,o17x3572])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0058 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0059 : Tree := (.leaf [o17x3753])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0060 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0061 : Tree := (.leaf [o17x3753])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0062 : Tree := (.split
    [o17x3375,o17x4337,o17x4489,o17x3582,o17x3214] q17x6f4Part0058 q17x6f4Part0059
    q17x6f4Part0060 q17x6f4Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0063 : Tree := (.split [o17x4301, o17x4303, o17x4345,
    o17x3143, o17x4510, o17x3778, o17x3152, o17x4369,
   o17x3779, o17x4634, o17x4307, o17x4427, o17x4289, o17x4485, o17x3757, o17x4635, o17x3373,
   o17x4562] q17x6f4Part0055 q17x6f4Part0056 q17x6f4Part0057 q17x6f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0064 : Tree := (.split [o17x3142, o17x3768, o17x3066,
    o17x4346, o17x3105, o17x4285, o17x3223,
    o17x3557, o17x4412, o17x4288, o17x3109, o17x3205, o17x3266, o17x3117, o17x4292, o17x3603,
    o17x3232, o17x4424, o17x3578, o17x4428, o17x4486, o17x4476, o17x3772, o17x4277, o17x3765,
    o17x3692, o17x3774, o17x4493, o17x4322, o17x3700, o17x3716, o17x4300, o17x4547, o17x4631,
    o17x3100] q17x6f4Part0016 q17x6f4Part0033 q17x6f4Part0054 q17x6f4Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0065 : Tree := (.leaf [o17x3104, o17x3142, o17x3065,
    o17x3155,
   o17x4293])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0070 : Tree := (.split
    [o17x3375,o17x3155,o17x3778,o17x4425,o17x3757,o17x3548] q17x6f4Part0066 q17x6f4Part0067
    q17x6f4Part0068 q17x6f4Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0071 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0072 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0073 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0074 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0075 : Tree := (.split [o17x3375,o17x3104,o17x3541,o17x4307]
    q17x6f4Part0071 q17x6f4Part0072 q17x6f4Part0073 q17x6f4Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0076 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0077 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0078 : Tree := (.leaf [o17x4307])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0080 : Tree := (.split
    [o17x3375,o17x3301,o17x3438,o17x3778,o17x3757,o17x3548] q17x6f4Part0076 q17x6f4Part0077
    q17x6f4Part0078 q17x6f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0081 : Tree := (.split [o17x4330, o17x3237, o17x4331,
    o17x4303, o17x3066, o17x4346, o17x3105, o17x3138,
   o17x3223, o17x3152, o17x3779, o17x4427, o17x3207, o17x4271, o17x3349, o17x4424, o17x3784,
   o17x4348, o17x4392, o17x4417, o17x3097] q17x6f4Part0065 q17x6f4Part0070 q17x6f4Part0075
    q17x6f4Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0086 : Tree := (.split [o17x3155, o17x4427, o17x4424]
    q17x6f4Part0082 q17x6f4Part0083 q17x6f4Part0084 q17x6f4Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0090 : Tree := (.leaf [o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0091 : Tree := (.split [o17x3155,o17x4374] q17x6f4Part0087
    q17x6f4Part0088 q17x6f4Part0089 q17x6f4Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0092 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0093 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0094 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0095 : Tree := (.leaf [o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0096 : Tree := (.split [o17x3301] q17x6f4Part0092
    q17x6f4Part0093 q17x6f4Part0094 q17x6f4Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0097 : Tree := (.leaf [o17x3301,o17x3155])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0098 : Tree := (.split [o17x3375, o17x4330, o17x3237,
    o17x4331, o17x3223, o17x4351, o17x3778, o17x3152,
   o17x3779, o17x3157, o17x4309, o17x3207, o17x4271, o17x3349, o17x3757, o17x3372, o17x3562,
   o17x3784, o17x3546, o17x3284] q17x6f4Part0086 q17x6f4Part0091 q17x6f4Part0096
    q17x6f4Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0099 : Tree := (.leaf [o17x4301, o17x4330, o17x4331,
    o17x3066, o17x3207, o17x4271, o17x3548])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0100 : Tree := (.leaf
    [o17x4331,o17x3223,o17x3207,o17x4271,o17x3349,o17x3753,o17x4424])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0101 : Tree := (.leaf [o17x4489])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0102 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0103 : Tree := (.leaf [o17x4489])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0104 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0105 : Tree := (.split
    [o17x4301,o17x3066,o17x3753,o17x4424,o17x4417] q17x6f4Part0101 q17x6f4Part0102
    q17x6f4Part0103 q17x6f4Part0104)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0106 : Tree := (.leaf
    [o17x4301,o17x4331,o17x3415,o17x3753,o17x4638,o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0107 : Tree := (.split [o17x3375, o17x3237, o17x3301,
    o17x4346, o17x3438, o17x3280, o17x3778, o17x3152,
   o17x3779, o17x4307, o17x3157, o17x4427, o17x4289, o17x4485, o17x3757, o17x3609, o17x4475,
   o17x4637] q17x6f4Part0099 q17x6f4Part0100 q17x6f4Part0105 q17x6f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0108 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0109 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0110 : Tree := (.leaf [o17x3223])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0111 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0112 : Tree := (.split [o17x3237, o17x4331,
   o17x3280, o17x3157] q17x6f4Part0108 q17x6f4Part0109 q17x6f4Part0110 q17x6f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0113 : Tree := (.leaf [o17x3237,o17x3223,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0114 : Tree := (.leaf [o17x3237,o17x4351])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0115 : Tree := (.leaf [o17x3237,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0117 : Tree := (.split [o17x4331,o17x4403] q17x6f4Part0113
    q17x6f4Part0114 q17x6f4Part0115 q17x6f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0118 : Tree := (.leaf [o17x4301,o17x4331,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0119 : Tree := (.leaf [o17x4331,o17x3157])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0120 : Tree := (.leaf [o17x4301,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0121 : Tree := (.leaf [o17x4301,o17x3415])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0122 : Tree := (.split
    [o17x3237,o17x3152,o17x3609,o17x4637,o17x3487] q17x6f4Part0118 q17x6f4Part0119
    q17x6f4Part0120 q17x6f4Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0123 : Tree := (.leaf [o17x3237,o17x4331,o17x4403])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0124 : Tree := (.leaf [o17x3293,o17x4403])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0125 : Tree := (.leaf [o17x3237,o17x3441,o17x4637])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0126 : Tree := (.leaf [o17x3293,o17x3441,o17x3545])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0127 : Tree := (.split [o17x4594,o17x4550,o17x3274,o17x3487]
    q17x6f4Part0123 q17x6f4Part0124 q17x6f4Part0125 q17x6f4Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0128 : Tree := (.split [o17x3375, o17x4330, o17x3301,
    o17x3438, o17x4567, o17x3779, o17x4289, o17x4564,
   o17x4271, o17x3349, o17x3757, o17x3372, o17x3753, o17x4619, o17x4475, o17x3784, o17x3546,
   o17x4639, o17x3790, o17x4583, o17x4417, o17x4640, o17x4604] q17x6f4Part0112 q17x6f4Part0117
    q17x6f4Part0122 q17x6f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0129 : Tree := (.split [o17x4423, o17x4548, o17x4337,
    o17x3143, o17x3371, o17x4266, o17x4288, o17x4347,
   o17x4268, o17x4490, o17x3266, o17x3116, o17x4421, o17x4559, o17x4560, o17x4414, o17x3634,
   o17x3781, o17x3582, o17x4636, o17x3326, o17x3782, o17x3351, o17x4422, o17x3800, o17x4480,
   o17x3765, o17x3561, o17x4405, o17x4350, o17x4557, o17x4372, o17x4547, o17x4420, o17x4618]
    q17x6f4Part0081 q17x6f4Part0098 q17x6f4Part0107 q17x6f4Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0130 : Tree := (.leaf [o17x4490])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0131 : Tree := (.leaf [o17x4346])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0133 : Tree := (.leaf [o17x4346])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0134 : Tree := (.split [o17x4412, o17x3214] q17x6f4Part0130
    q17x6f4Part0131 q17x6f4Part0132 q17x6f4Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0135 : Tree := (.leaf [o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0136 : Tree := (.leaf [o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0139 : Tree := (.split [o17x4346,o17x4412] q17x6f4Part0135
    q17x6f4Part0136 q17x6f4Part0137 q17x6f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0140 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0141 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0142 : Tree := (.leaf [o17x4496])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0144 : Tree := (.split [o17x4329,o17x3482] q17x6f4Part0140
    q17x6f4Part0141 q17x6f4Part0142 q17x6f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0149 : Tree := (.split [o17x4346,o17x4329] q17x6f4Part0145
    q17x6f4Part0146 q17x6f4Part0147 q17x6f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0150 : Tree := (.split [o17x4301, o17x4345, o17x3066,
    o17x3105, o17x3138, o17x4625,
   o17x3779, o17x4307, o17x4290, o17x4489, o17x3604, o17x4428, o17x4644, o17x4480, o17x4537,
   o17x3128, o17x4300] q17x6f4Part0134 q17x6f4Part0139 q17x6f4Part0144 q17x6f4Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0151 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0152 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0153 : Tree := (.leaf [o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0154 : Tree := (.leaf [o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0155 : Tree := (.split [o17x4625] q17x6f4Part0151
    q17x6f4Part0152 q17x6f4Part0153 q17x6f4Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0156 : Tree := (.leaf [o17x3753,o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0157 : Tree := (.leaf [o17x3753,o17x3214])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0158 : Tree := (.leaf [o17x4625])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0159 : Tree := (.leaf [o17x3753,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0160 : Tree := (.split [o17x4284] q17x6f4Part0156
    q17x6f4Part0157 q17x6f4Part0158 q17x6f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0164 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0165 : Tree := (.split [o17x4542] q17x6f4Part0161
    q17x6f4Part0162 q17x6f4Part0163 q17x6f4Part0164)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0166 : Tree := (.leaf [o17x4542,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0167 : Tree := (.split [o17x4301, o17x4345, o17x4346,
    o17x3105, o17x4266, o17x3138, o17x3778, o17x3152,
   o17x3779, o17x3415, o17x4489, o17x4329, o17x4413, o17x4645] q17x6f4Part0155 q17x6f4Part0160
    q17x6f4Part0165 q17x6f4Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0168 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0169 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0170 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0171 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0172 : Tree := (.split [o17x4301, o17x3779, o17x4480]
    q17x6f4Part0168 q17x6f4Part0169 q17x6f4Part0170 q17x6f4Part0171)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0174 : Tree := (.leaf [o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0175 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0176 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0177 : Tree := (.split [o17x4301,o17x3779,o17x4329,o17x4480]
    q17x6f4Part0173 q17x6f4Part0174 q17x6f4Part0175 q17x6f4Part0176)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0178 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0179 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0180 : Tree := (.split [o17x4345, o17x3480, o17x4542,
    o17x4402, o17x3105, o17x4285, o17x3540, o17x3589,
   o17x3614, o17x4489, o17x3513, o17x3604, o17x3482, o17x3696, o17x4621, o17x4524, o17x3683,
   o17x4637, o17x4646, o17x3797, o17x3517, o17x3400, o17x4537, o17x4300, o17x4544] q17x6f4Part0172
    q17x6f4Part0177 q17x6f4Part0178 q17x6f4Part0179)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0182 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0183 : Tree := (.leaf [o17x3524])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0184 : Tree := (.leaf [o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0185 : Tree := (.split [o17x4345,
   o17x4266] q17x6f4Part0181 q17x6f4Part0182 q17x6f4Part0183 q17x6f4Part0184)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0186 : Tree := (.leaf [o17x4345,o17x4266,o17x3487])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0187 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0188 : Tree := (.leaf [o17x4345,o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0189 : Tree := (.leaf [o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0190 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0191 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0192 : Tree := (.split [o17x3487] q17x6f4Part0188
    q17x6f4Part0189 q17x6f4Part0190 q17x6f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0193 : Tree := (.split [o17x4301, o17x3480, o17x4542,
    o17x4346, o17x3105, o17x3778, o17x3152, o17x3779,
   o17x3415, o17x4329, o17x4413, o17x3209, o17x4340, o17x3428, o17x3400] q17x6f4Part0185
    q17x6f4Part0186 q17x6f4Part0187 q17x6f4Part0192)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0194 : Tree := (.split [o17x3375, o17x4423, o17x4548,
    o17x3143, o17x4510, o17x3438, o17x4543, o17x3109,
   o17x4427, o17x4559, o17x3526, o17x3210, o17x3421, o17x3122, o17x4475, o17x3786, o17x3787,
   o17x4584, o17x4641, o17x4642, o17x4643, o17x4479, o17x4511, o17x3791, o17x4483, o17x4631,
   o17x4538, o17x4623] q17x6f4Part0150 q17x6f4Part0167 q17x6f4Part0180 q17x6f4Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0195 : Tree := (.leaf [o17x4489, o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0196 : Tree := (.leaf [o17x4489,o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0197 : Tree := (.leaf [o17x4489,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0198 : Tree := (.leaf [o17x3441])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0199 : Tree := (.split [o17x3138] q17x6f4Part0195
    q17x6f4Part0196 q17x6f4Part0197 q17x6f4Part0198)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0200 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0201 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0202 : Tree := (.leaf [o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0203 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0204 : Tree := (.split [o17x3441] q17x6f4Part0200
    q17x6f4Part0201 q17x6f4Part0202 q17x6f4Part0203)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0205 : Tree := (.leaf [o17x3480,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0208 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0210 : Tree := (.split [o17x3480] q17x6f4Part0206
    q17x6f4Part0207 q17x6f4Part0208 q17x6f4Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0211 : Tree := (.split [o17x3375, o17x3301, o17x3143,
    o17x4284, o17x3105, o17x4266,
   o17x3778, o17x4543, o17x4427, o17x4289, o17x3209, o17x3753, o17x3421] q17x6f4Part0199
    q17x6f4Part0204 q17x6f4Part0205 q17x6f4Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0212 : Tree := (.leaf [o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0213 : Tree := (.leaf [o17x4417])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0216 : Tree := (.split [o17x3143, o17x3116] q17x6f4Part0212
    q17x6f4Part0213 q17x6f4Part0214 q17x6f4Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0217 : Tree := (.leaf [o17x3143])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0218 : Tree := (.leaf [o17x3557])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0219 : Tree := (.leaf [o17x3143])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0221 : Tree := (.split [o17x3116,o17x4417] q17x6f4Part0217
    q17x6f4Part0218 q17x6f4Part0219 q17x6f4Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0226 : Tree := (.split [o17x3143,o17x3210] q17x6f4Part0222
    q17x6f4Part0223 q17x6f4Part0224 q17x6f4Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0227 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0228 : Tree := (.leaf [o17x3116])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0229 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0230 : Tree := (.leaf [o17x4574])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0231 : Tree := (.split [o17x3210,o17x4446] q17x6f4Part0227
    q17x6f4Part0228 q17x6f4Part0229 q17x6f4Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0232 : Tree := (.split [o17x3375, o17x3301, o17x3285,
    o17x4284, o17x4266, o17x4567, o17x3441, o17x4289,
   o17x4564, o17x3753, o17x3562, o17x3326, o17x3561, o17x3716, o17x3176, o17x4651] q17x6f4Part0216
    q17x6f4Part0221 q17x6f4Part0226 q17x6f4Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0233 : Tree := (.leaf [o17x3301,
   o17x3105, o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0234 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0236 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0237 : Tree := (.leaf [o17x4451])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0238 : Tree := (.split [o17x3301,o17x3105] q17x6f4Part0234
    q17x6f4Part0235 q17x6f4Part0236 q17x6f4Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0239 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0240 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0241 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0242 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0243 : Tree := (.split [o17x4511] q17x6f4Part0239
    q17x6f4Part0240 q17x6f4Part0241 q17x6f4Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0244 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0245 : Tree := (.split [o17x3375, o17x3480, o17x4542,
    o17x3143, o17x4266, o17x4543, o17x4307, o17x4427,
   o17x4289, o17x4413, o17x3209, o17x3210, o17x3506, o17x4652, o17x4470] q17x6f4Part0233
    q17x6f4Part0238 q17x6f4Part0243 q17x6f4Part0244)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0246 : Tree := (.leaf [o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0248 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0249 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0250 : Tree := (.split [o17x3375, o17x4594, o17x3210,
    o17x3716] q17x6f4Part0246 q17x6f4Part0247 q17x6f4Part0248 q17x6f4Part0249)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0251 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0252 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0253 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0254 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0255 : Tree := (.split [o17x3375,o17x4594,o17x3716]
    q17x6f4Part0251 q17x6f4Part0252 q17x6f4Part0253 q17x6f4Part0254)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0256 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0257 : Tree := (.leaf [o17x4455])
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0258 : Tree := (.split [o17x3301, o17x3480, o17x4542,
    o17x3285, o17x3371, o17x4266, o17x4567, o17x4580,
   o17x4550, o17x4564, o17x4444, o17x3753, o17x3696, o17x4446, o17x4621, o17x3531, o17x3561,
   o17x4572, o17x4615, o17x4635, o17x3535, o17x4628, o17x4454, o17x3497, o17x4470] q17x6f4Part0250
    q17x6f4Part0255 q17x6f4Part0256 q17x6f4Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0259 : Tree := (.split [o17x4301, o17x3142, o17x3768,
    o17x4346, o17x4510, o17x3438, o17x3152, o17x3415,
   o17x4421, o17x4647, o17x4329, o17x3603, o17x4335, o17x4645, o17x3800, o17x3507, o17x3714,
   o17x3791, o17x3373, o17x4648, o17x4649, o17x3631, o17x4650, o17x3374, o17x3559, o17x3407,
   o17x3487, o17x4623] q17x6f4Part0211 q17x6f4Part0232 q17x6f4Part0245 q17x6f4Part0258)
/-- Generated certificate helper. -/
noncomputable def q17x6f4Part0260 : Tree := (.split [] q17x6f4Part0064 q17x6f4Part0129
    q17x6f4Part0194 q17x6f4Part0259)

/-- Generated certificate tree. -/
noncomputable def q17x6f4 : Tree := q17x6f4Part0260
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
