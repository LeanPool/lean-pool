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


/-- Subdivision tree `q17x6f0` for the tripleq17x6face0 case. -/
noncomputable def q17x6f0_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0004 : Tree := (.split [o17x4301, o17x4302,
    o17x3153, o17x4303, o17x3183] q17x6f0_part_0000 q17x6f0_part_0001 q17x6f0_part_0002
    q17x6f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0007 : Tree := (.leaf [o17x4305])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0009 : Tree := (.split
    [o17x3153,o17x4303,o17x3144,o17x3183,o17x4304] q17x6f0_part_0005 q17x6f0_part_0006
    q17x6f0_part_0007 q17x6f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0010 : Tree := (.leaf [o17x4306,o17x4302,o17x4307,o17x4308])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0011 : Tree := (.leaf [o17x4306,o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0012 : Tree := (.leaf [o17x4306,o17x4309,o17x4310,o17x4311])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0013 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0014 : Tree := (.split [o17x3153,o17x3144,o17x3183,o17x4304]
    q17x6f0_part_0010 q17x6f0_part_0011 q17x6f0_part_0012 q17x6f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0015 : Tree := (.leaf [o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0016 : Tree := (.leaf [o17x3183,o17x4312])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0017 : Tree := (.leaf [o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0018 : Tree := (.leaf [o17x3152])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0019 : Tree := (.split [o17x4301,o17x4303,o17x3143,o17x3144]
    q17x6f0_part_0015 q17x6f0_part_0016 q17x6f0_part_0017 q17x6f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0020 : Tree := (.split [o17x3104, o17x3237,
    o17x4284, o17x3105, o17x4285, o17x3223, o17x4286, o17x4287, o17x3312, o17x3108, o17x4288,
    o17x3109, o17x3110, o17x3114, o17x4289, o17x4290, o17x3117, o17x4291, o17x4292, o17x3207,
    o17x4293, o17x4294, o17x3122, o17x3212, o17x3165, o17x3214, o17x3125, o17x4295, o17x4296,
    o17x4297, o17x4298, o17x4299, o17x3700, o17x4300, o17x3180] q17x6f0_part_0004 q17x6f0_part_0009
    q17x6f0_part_0014 q17x6f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0021 : Tree := (.leaf [o17x4285, o17x3117, o17x3774])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0022 : Tree := (.leaf [o17x3315])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0023 : Tree := (.leaf [o17x3315])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0024 : Tree := (.leaf [o17x4285,o17x3117,o17x3774])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0025 : Tree := (.split [o17x3104,
   o17x4305, o17x4284, o17x3105, o17x4286, o17x4287, o17x3312, o17x4288, o17x3183, o17x3207,
   o17x4326, o17x4295, o17x3200] q17x6f0_part_0021 q17x6f0_part_0022 q17x6f0_part_0023
    q17x6f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0026 : Tree := (.leaf [o17x3183, o17x4295])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0027 : Tree := (.leaf [o17x4330,o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0028 : Tree := (.leaf [o17x4330,o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0029 : Tree := (.leaf [o17x4331,o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0030 : Tree := (.split [o17x3104, o17x4327, o17x4328,
    o17x3189, o17x3108, o17x4329, o17x3315, o17x4298] q17x6f0_part_0026 q17x6f0_part_0027
    q17x6f0_part_0028 q17x6f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0031 : Tree := (.leaf [o17x4284, o17x4326])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0032 : Tree := (.leaf [o17x4332])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0033 : Tree := (.leaf [o17x3117,o17x4326,o17x4333])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0034 : Tree := (.leaf [o17x4284,o17x4326,o17x4295])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0035 : Tree := (.split [o17x3104, o17x4327, o17x4305,
    o17x4286, o17x4287, o17x4288, o17x3183, o17x3207,
   o17x3315, o17x3326, o17x3200] q17x6f0_part_0031 q17x6f0_part_0032 q17x6f0_part_0033
    q17x6f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0036 : Tree := (.leaf [o17x3104, o17x4331, o17x3138,
    o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0037 : Tree := (.leaf
    [o17x4331,o17x4305,o17x4337,o17x3138,o17x3238,o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0038 : Tree := (.leaf
    [o17x3104,o17x4328,o17x4305,o17x3183,o17x3315])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0039 : Tree := (.leaf
    [o17x4331,o17x4337,o17x3138,o17x3238,o17x3108])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0040 : Tree := (.split [o17x4327, o17x4284, o17x3105,
    o17x3239, o17x4308, o17x3207, o17x4334, o17x4335,
   o17x4336, o17x4295, o17x3200] q17x6f0_part_0036 q17x6f0_part_0037 q17x6f0_part_0038
    q17x6f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0041 : Tree := (.split [o17x3237, o17x3153, o17x4303,
    o17x3155, o17x4313, o17x3157, o17x4309, o17x4291,
   o17x4314, o17x4315, o17x4316, o17x3210, o17x3122, o17x3162, o17x3147, o17x4317, o17x4318,
   o17x3165, o17x3167, o17x4319, o17x4320, o17x4321, o17x3173, o17x3607, o17x4299, o17x4322,
   o17x4323, o17x4324, o17x3355, o17x3175, o17x4325, o17x3178, o17x3179] q17x6f0_part_0025
    q17x6f0_part_0030 q17x6f0_part_0035 q17x6f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0042 : Tree := (.leaf [o17x3237,
   o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0043 : Tree := (.leaf [o17x3237,o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0044 : Tree := (.leaf [o17x3220,o17x4311])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0045 : Tree := (.leaf [o17x3237,o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0046 : Tree := (.split [o17x4306, o17x4290, o17x4341,
    o17x4292, o17x3141] q17x6f0_part_0042 q17x6f0_part_0043 q17x6f0_part_0044 q17x6f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0047 : Tree := (.leaf [o17x3144,o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0048 : Tree := (.leaf [o17x4342])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0049 : Tree := (.leaf [o17x4343,o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0050 : Tree := (.leaf [o17x3155,o17x4284])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0051 : Tree := (.split [o17x4306,o17x3237,o17x3159]
    q17x6f0_part_0047 q17x6f0_part_0048 q17x6f0_part_0049 q17x6f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0052 : Tree := (.leaf [o17x4311])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0053 : Tree := (.leaf [o17x4344,o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0054 : Tree := (.leaf [o17x4345,o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0055 : Tree := (.leaf [o17x3237,o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0056 : Tree := (.split
    [o17x4306,o17x4343,o17x4290,o17x4341,o17x3220] q17x6f0_part_0052 q17x6f0_part_0053
    q17x6f0_part_0054 q17x6f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0057 : Tree := (.leaf [o17x4306])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0058 : Tree := (.leaf [o17x4290,o17x4320,o17x4295])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0059 : Tree := (.leaf [o17x4306])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0060 : Tree := (.leaf [o17x3116,o17x4290,o17x4295])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0061 : Tree := (.split
    [o17x3237,o17x4284,o17x3144,o17x3159,o17x4292,o17x3125,o17x4298] q17x6f0_part_0057
    q17x6f0_part_0058 q17x6f0_part_0059 q17x6f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0062 : Tree := (.split [o17x3104, o17x3153, o17x4303,
    o17x4305, o17x4313, o17x4286, o17x4287, o17x3312,
   o17x3108, o17x4338, o17x4288, o17x3110, o17x3183, o17x4339, o17x4309, o17x3117, o17x4291,
   o17x4304, o17x3207, o17x3208, o17x3209, o17x3149, o17x3210, o17x3315, o17x3122, o17x3326,
   o17x4340, o17x3212, o17x4317, o17x3165, o17x3167, o17x4296, o17x4297, o17x3607, o17x4299,
   o17x4322] q17x6f0_part_0046 q17x6f0_part_0051 q17x6f0_part_0056 q17x6f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0063 : Tree := (.leaf [o17x4307, o17x3582])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0066 : Tree := (.leaf [o17x3582])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0067 : Tree := (.split [o17x4331, o17x3142, o17x4313,
   o17x3152, o17x4334] q17x6f0_part_0063 q17x6f0_part_0064 q17x6f0_part_0065 q17x6f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0068 : Tree := (.leaf [o17x4350])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0069 : Tree := (.leaf [o17x4328])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0071 : Tree := (.leaf [o17x4328])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0072 : Tree := (.split
    [o17x4331,o17x3155,o17x3138,o17x4313,o17x3314,o17x4334] q17x6f0_part_0068 q17x6f0_part_0069
    q17x6f0_part_0070 q17x6f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0073 : Tree := (.leaf [o17x4302, o17x3183,
   o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0074 : Tree := (.leaf [o17x4331,o17x3183])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0075 : Tree := (.leaf [o17x3183,o17x4292,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0076 : Tree := (.leaf [o17x4331,o17x4292,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0077 : Tree := (.split [o17x3153, o17x3155, o17x4285,
    o17x4313, o17x4314, o17x4334] q17x6f0_part_0073 q17x6f0_part_0074 q17x6f0_part_0075
    q17x6f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0078 : Tree := (.leaf [o17x3142,o17x3582])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0079 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0080 : Tree := (.leaf [o17x3142,o17x3314])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0081 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0082 : Tree := (.split
    [o17x4331,o17x3155,o17x3109,o17x3772,o17x4350,o17x3700] q17x6f0_part_0078 q17x6f0_part_0079
    q17x6f0_part_0080 q17x6f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0083 : Tree := (.split [o17x3104, o17x3237, o17x4303,
    o17x4346, o17x3143, o17x4284, o17x3105, o17x3223,
   o17x4288, o17x4347, o17x3144, o17x3116, o17x4289, o17x3117, o17x4304, o17x3207, o17x4315,
   o17x4293, o17x3209, o17x4316, o17x3210, o17x3123, o17x4317, o17x3214, o17x4312, o17x4295,
   o17x3774, o17x3173, o17x4348, o17x3229, o17x4349] q17x6f0_part_0067 q17x6f0_part_0072
    q17x6f0_part_0077 q17x6f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0084 : Tree := (.split [o17x3064, o17x3065, o17x3066,
    o17x4266, o17x4267, o17x4268, o17x4269,
    o17x4270, o17x4271, o17x3078, o17x4272, o17x3081, o17x4273, o17x3082, o17x4274, o17x3083,
    o17x3084, o17x3085, o17x3087, o17x3088, o17x4275, o17x3092, o17x4276, o17x3703, o17x3093,
    o17x4277, o17x3704, o17x4278, o17x3094, o17x4279, o17x4280, o17x4281, o17x4282, o17x4283,
    o17x3097, o17x3098, o17x3099, o17x3100, o17x3101, o17x3102] q17x6f0_part_0020 q17x6f0_part_0041
    q17x6f0_part_0062 q17x6f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0085 : Tree := (.leaf [o17x4337, o17x4266, o17x4313])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0086 : Tree := (.leaf [o17x4337,o17x4372])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0087 : Tree := (.leaf [o17x4313,o17x4373,o17x4316])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0088 : Tree := (.leaf [o17x4337,o17x4372])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0089 : Tree := (.split [o17x4369, o17x3262, o17x3263,
    o17x4315, o17x3264, o17x4370, o17x4371] q17x6f0_part_0085 q17x6f0_part_0086 q17x6f0_part_0087
    q17x6f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0090 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0091 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0092 : Tree := (.leaf [o17x3297])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0093 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0094 : Tree := (.split [o17x3272,o17x4337,o17x4374,o17x3274]
    q17x6f0_part_0090 q17x6f0_part_0091 q17x6f0_part_0092 q17x6f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0095 : Tree := (.leaf [o17x3262,
   o17x4375])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0096 : Tree := (.leaf [o17x4376])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0097 : Tree := (.leaf [o17x4375])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0098 : Tree := (.leaf [o17x4337])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0099 : Tree := (.split [o17x4313, o17x3278, o17x3645,
    o17x3704, o17x4370, o17x3305, o17x4371] q17x6f0_part_0095 q17x6f0_part_0096 q17x6f0_part_0097
    q17x6f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0100 : Tree := (.leaf [o17x4329])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0101 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0102 : Tree := (.leaf [o17x3752])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0103 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0104 : Tree := (.split
    [o17x4331,o17x3285,o17x4369,o17x3264,o17x4372,o17x4376] q17x6f0_part_0100 q17x6f0_part_0101
    q17x6f0_part_0102 q17x6f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0105 : Tree := (.split [o17x3104, o17x3153, o17x4303,
    o17x4342, o17x3137, o17x3294, o17x4364, o17x4314,
   o17x3149, o17x3165, o17x3167, o17x4299, o17x4365, o17x4366, o17x4367, o17x4283, o17x4325,
   o17x4368] q17x6f0_part_0089 q17x6f0_part_0094 q17x6f0_part_0099 q17x6f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0106 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0107 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0108 : Tree := (.leaf [o17x4381])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0109 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0110 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0111 : Tree := (.split [] q17x6f0_part_0107 q17x6f0_part_0108
    q17x6f0_part_0109 q17x6f0_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0112 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0113 : Tree := (.leaf [o17x3149])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0114 : Tree := (.split [o17x3272, o17x4377, o17x3285,
    o17x3155, o17x3292, o17x3137, o17x4313, o17x4378,
   o17x4374, o17x3294, o17x3815, o17x4269, o17x3287, o17x4314, o17x3274, o17x3297, o17x3165,
   o17x4370, o17x4379, o17x4380] q17x6f0_part_0106 q17x6f0_part_0111 q17x6f0_part_0112
    q17x6f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0115 : Tree := (.leaf [o17x3312, o17x4375])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0116 : Tree := (.leaf [o17x3272,o17x3312,o17x3297])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0117 : Tree := (.leaf [o17x3311,o17x3312,o17x3835,o17x4387])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0118 : Tree := (.leaf [o17x3274,o17x3297,o17x4388,o17x4376])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0119 : Tree := (.split [o17x4303,
   o17x3208, o17x3167, o17x3677, o17x4368] q17x6f0_part_0115 q17x6f0_part_0116 q17x6f0_part_0117
    q17x6f0_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0121 : Tree := (.leaf [o17x3834])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0122 : Tree := (.leaf [o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0123 : Tree := (.leaf [o17x4337])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0124 : Tree := (.split [o17x3272,o17x3293,o17x3297]
    q17x6f0_part_0120 q17x6f0_part_0121 q17x6f0_part_0122 q17x6f0_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0125 : Tree := (.leaf
    [o17x3311,o17x3293,o17x3312,o17x4339,o17x3274,o17x4389,o17x3677,o17x4387])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0126 : Tree := (.leaf [o17x4337])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0127 : Tree := (.leaf [o17x3285])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0129 : Tree := (.leaf [o17x4331])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0130 : Tree := (.split [o17x3272,o17x4374,o17x3297]
    q17x6f0_part_0126 q17x6f0_part_0127 q17x6f0_part_0128 q17x6f0_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0131 : Tree := (.split [o17x3104, o17x3153, o17x4342,
    o17x3137, o17x4313, o17x3294, o17x3815, o17x4269,
   o17x4382, o17x4364, o17x4308, o17x3278, o17x4383, o17x4384, o17x3149, o17x3211, o17x4385,
   o17x3165, o17x4370, o17x3174, o17x3305, o17x4367, o17x4371, o17x4386] q17x6f0_part_0119
    q17x6f0_part_0124 q17x6f0_part_0125 q17x6f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0132 : Tree := (.leaf [o17x4303, o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0133 : Tree := (.leaf [o17x3104,o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0134 : Tree := (.leaf [o17x3104,o17x3301])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0135 : Tree := (.leaf [o17x3301,o17x3105])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0136 : Tree := (.split [o17x3137, o17x3752, o17x3506,
    o17x3165, o17x4391, o17x4392, o17x4393] q17x6f0_part_0132 q17x6f0_part_0133 q17x6f0_part_0134
    q17x6f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0137 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0138 : Tree := (.leaf [o17x4377])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0139 : Tree := (.leaf [o17x4377])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0140 : Tree := (.leaf [o17x4377])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0141 : Tree := (.split [o17x3301,o17x3292,o17x4313]
    q17x6f0_part_0137 q17x6f0_part_0138 q17x6f0_part_0139 q17x6f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0142 : Tree := (.leaf [o17x3104,o17x3292,o17x4313,o17x4370])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0143 : Tree := (.leaf [o17x3105,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0144 : Tree := (.leaf [o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0146 : Tree := (.leaf [o17x3105,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0147 : Tree := (.split [o17x3301,o17x3292,o17x3506,o17x4393]
    q17x6f0_part_0143 q17x6f0_part_0144 q17x6f0_part_0145 q17x6f0_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0148 : Tree := (.split [o17x3272, o17x4331, o17x3285,
    o17x4374, o17x3815, o17x3295, o17x3287, o17x4271,
   o17x3149, o17x3274, o17x3264, o17x4385, o17x3284, o17x3167, o17x3840, o17x4390, o17x4299,
   o17x3355] q17x6f0_part_0136 q17x6f0_part_0141 q17x6f0_part_0142 q17x6f0_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0149 : Tree := (.split [o17x4330, o17x4327, o17x3237,
    o17x3189, o17x3238, o17x4351, o17x3239, o17x3107,
   o17x3108, o17x3240, o17x3110, o17x4343, o17x4309, o17x4270, o17x4352, o17x4353, o17x4354,
   o17x3244, o17x4355, o17x4356, o17x4357, o17x4272, o17x4358, o17x3249, o17x3194, o17x3192,
   o17x3187, o17x4359, o17x4360, o17x3251, o17x3252, o17x4361, o17x4362, o17x4363, o17x3255]
    q17x6f0_part_0105 q17x6f0_part_0114 q17x6f0_part_0131 q17x6f0_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0150 : Tree := (.leaf [o17x4266,
   o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0152 : Tree := (.leaf [o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0153 : Tree := (.leaf [o17x4266,o17x4290])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0154 : Tree := (.split [o17x4345, o17x4344, o17x4340,
    o17x3327] q17x6f0_part_0150 q17x6f0_part_0151 q17x6f0_part_0152 q17x6f0_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0155 : Tree := (.leaf [o17x4330,o17x4344,o17x3238,o17x3261])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0156 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0157 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0158 : Tree := (.leaf [o17x3334])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0159 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0160 : Tree := (.split [o17x4345,o17x4344,o17x3238]
    q17x6f0_part_0156 q17x6f0_part_0157 q17x6f0_part_0158 q17x6f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0161 : Tree := (.leaf [o17x4345,
   o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0162 : Tree := (.leaf [o17x4330,o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0163 : Tree := (.leaf [o17x4330,o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0164 : Tree := (.leaf [o17x3237,o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0165 : Tree := (.split [o17x4342, o17x4395, o17x4340,
    o17x3087, o17x3327, o17x4396, o17x3102] q17x6f0_part_0161 q17x6f0_part_0162 q17x6f0_part_0163
    q17x6f0_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0166 : Tree := (.split [o17x4306, o17x3065, o17x3066,
    o17x4286, o17x4287, o17x3183, o17x4339, o17x4270,
   o17x4341, o17x4291, o17x3207, o17x3078, o17x3321, o17x3212, o17x3322, o17x4317, o17x3228,
   o17x4281, o17x4333] q17x6f0_part_0154 q17x6f0_part_0155 q17x6f0_part_0160 q17x6f0_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0167 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0169 : Tree := (.leaf [o17x3066])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0170 : Tree := (.leaf [o17x3066])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0171 : Tree := (.split [o17x4306, o17x3183,
   o17x4397] q17x6f0_part_0167 q17x6f0_part_0168 q17x6f0_part_0169 q17x6f0_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0172 : Tree := (.leaf
    [o17x3815,o17x4382,o17x4398,o17x4308,o17x4341,o17x3278,o17x3677,o17x3835])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0173 : Tree := (.leaf [o17x3066])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0174 : Tree := (.leaf [o17x4308])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0175 : Tree := (.leaf [o17x4399])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0177 : Tree := (.split [o17x4306,o17x4398,o17x4397]
    q17x6f0_part_0173 q17x6f0_part_0174 q17x6f0_part_0175 q17x6f0_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0178 : Tree := (.leaf [o17x4341, o17x3126, o17x4397,
   o17x4401])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0179 : Tree := (.leaf [o17x4382,o17x4308,o17x3835,o17x4387])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0180 : Tree := (.leaf [o17x4306,o17x4308,o17x4397])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0181 : Tree := (.leaf [o17x4308,o17x3305])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0182 : Tree := (.split [o17x3237, o17x4353, o17x3192,
    o17x4283, o17x4400] q17x6f0_part_0178 q17x6f0_part_0179 q17x6f0_part_0180 q17x6f0_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0183 : Tree := (.split [o17x4330, o17x4327, o17x4342,
    o17x3137, o17x3238, o17x4286, o17x3311, o17x3294,
   o17x3312, o17x4364, o17x4339, o17x4270, o17x3335, o17x3244, o17x4389, o17x4272, o17x4375,
   o17x3249, o17x3194, o17x3165, o17x3187, o17x3228, o17x4362] q17x6f0_part_0171 q17x6f0_part_0172
    q17x6f0_part_0177 q17x6f0_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0184 : Tree := (.leaf [o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0185 : Tree := (.leaf [o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0186 : Tree := (.leaf [o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0187 : Tree := (.leaf [o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0188 : Tree := (.leaf [o17x3511])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0189 : Tree := (.leaf [o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0190 : Tree := (.split [] q17x6f0_part_0186 q17x6f0_part_0187
    q17x6f0_part_0188 q17x6f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0191 : Tree := (.leaf [o17x4330])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0192 : Tree := (.split [o17x4306, o17x3334, o17x4402,
    o17x4342, o17x4344, o17x4267, o17x3238, o17x4286,
   o17x4287, o17x3653, o17x4364, o17x3183, o17x4339, o17x4341, o17x3078, o17x3322, o17x3803,
   o17x4397, o17x3261, o17x3257] q17x6f0_part_0184 q17x6f0_part_0185 q17x6f0_part_0190
    q17x6f0_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0193 : Tree := (.leaf [o17x4306])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0194 : Tree := (.leaf [o17x4395])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0195 : Tree := (.leaf [o17x4306])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0196 : Tree := (.leaf [o17x3210])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0197 : Tree := (.split [o17x3065, o17x3066, o17x3157,
    o17x4291, o17x4277, o17x4296] q17x6f0_part_0193 q17x6f0_part_0194 q17x6f0_part_0195
    q17x6f0_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0198 : Tree := (.leaf [o17x3066])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0199 : Tree := (.leaf [o17x3305])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0200 : Tree := (.leaf [o17x3126])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0201 : Tree := (.leaf [o17x4316,o17x3305])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0202 : Tree := (.split
    [o17x3238,o17x3183,o17x4389,o17x4375,o17x3194,o17x4366,o17x4403] q17x6f0_part_0198
    q17x6f0_part_0199 q17x6f0_part_0200 q17x6f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0203 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0204 : Tree := (.leaf [o17x4397])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0205 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0206 : Tree := (.leaf [o17x3065])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0207 : Tree := (.split [o17x4306,o17x3066,o17x3183,o17x4341]
    q17x6f0_part_0203 q17x6f0_part_0204 q17x6f0_part_0205 q17x6f0_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0208 : Tree := (.leaf [o17x3066,o17x4318])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0209 : Tree := (.leaf [o17x3238,o17x3240,o17x3262])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0210 : Tree := (.leaf [o17x3066,o17x4277])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0211 : Tree := (.leaf [o17x3066,o17x3105,o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0212 : Tree := (.split
    [o17x3157,o17x4291,o17x3263,o17x4316,o17x3194,o17x4362] q17x6f0_part_0208 q17x6f0_part_0209
    q17x6f0_part_0210 q17x6f0_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0213 : Tree := (.split [o17x4330, o17x4327, o17x3237,
    o17x4342, o17x3137, o17x3294, o17x4364, o17x4270,
   o17x3078, o17x3321, o17x3081, o17x3165, o17x3167, o17x3703, o17x3192, o17x3704, o17x3187,
   o17x4283] q17x6f0_part_0197 q17x6f0_part_0202 q17x6f0_part_0207 q17x6f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0214 : Tree := (.split [o17x3104, o17x3153, o17x4303,
    o17x4305, o17x4313, o17x4351, o17x3107, o17x3108,
   o17x4269, o17x3110, o17x4343, o17x4309, o17x4373, o17x3218, o17x3159, o17x3208, o17x3314,
   o17x4384, o17x3149, o17x3315, o17x3225, o17x3162, o17x4394, o17x3085, o17x3298, o17x3164,
   o17x3318, o17x4297, o17x3319, o17x3607, o17x3174, o17x4367, o17x4368, o17x4371, o17x4386]
    q17x6f0_part_0166 q17x6f0_part_0183 q17x6f0_part_0192 q17x6f0_part_0213)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0215 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0216 : Tree := (.leaf [o17x4423,o17x4354])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0217 : Tree := (.leaf [o17x3104])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0218 : Tree := (.leaf [o17x4423,o17x4424])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0219 : Tree := (.split [o17x3065, o17x4267, o17x4421,
    o17x3117, o17x3772, o17x4422] q17x6f0_part_0215 q17x6f0_part_0216 q17x6f0_part_0217
    q17x6f0_part_0218)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0220 : Tree := (.leaf [o17x3065, o17x3634,
   o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0221 : Tree := (.leaf [o17x4374,o17x3634,o17x4426])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0222 : Tree := (.leaf [o17x3065,o17x4374])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0223 : Tree := (.leaf [o17x3525,o17x4374,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0224 : Tree := (.split [o17x4327, o17x3371, o17x4267,
    o17x3238, o17x4425, o17x3078] q17x6f0_part_0220 q17x6f0_part_0221 q17x6f0_part_0222
    q17x6f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0225 : Tree := (.leaf [o17x3064])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0227 : Tree := (.leaf [o17x3064])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0228 : Tree := (.leaf [o17x3772])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0229 : Tree := (.split
    [o17x3065,o17x4284,o17x4267,o17x3238,o17x4425,o17x4354] q17x6f0_part_0225 q17x6f0_part_0226
    q17x6f0_part_0227 q17x6f0_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0230 : Tree := (.leaf [o17x4424])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0233 : Tree := (.leaf [o17x3778,o17x4424])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0234 : Tree := (.split
    [o17x4423,o17x3065,o17x3238,o17x4427,o17x4425] q17x6f0_part_0230 q17x6f0_part_0231
    q17x6f0_part_0232 q17x6f0_part_0233)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0235 : Tree := (.split [o17x4330, o17x3237, o17x4303,
   o17x4346, o17x3143, o17x4266, o17x3138, o17x4411, o17x4412, o17x3779, o17x4268, o17x3205,
   o17x3266, o17x3262, o17x4329, o17x4271, o17x3263, o17x4413, o17x3349, o17x4414, o17x3224,
   o17x3083, o17x4415, o17x3184, o17x4416, o17x4279, o17x3355, o17x4417, o17x4418, o17x4419,
   o17x4420] q17x6f0_part_0219 q17x6f0_part_0224 q17x6f0_part_0229 q17x6f0_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0236 : Tree := (.leaf [o17x4412, o17x3562, o17x4419])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0237 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0238 : Tree := (.leaf [o17x3562,o17x3098,o17x4419])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0239 : Tree := (.leaf [o17x3272])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0240 : Tree := (.split [o17x4303, o17x3138, o17x4411,
    o17x4355, o17x3634, o17x4429, o17x3179] q17x6f0_part_0236 q17x6f0_part_0237 q17x6f0_part_0238
    q17x6f0_part_0239)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0241 : Tree := (.leaf [o17x4303,o17x4355])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0242 : Tree := (.leaf [o17x3301,o17x4355])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0243 : Tree := (.leaf [o17x3292,o17x4355])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0244 : Tree := (.leaf [o17x4431])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0245 : Tree := (.split
    [o17x3272,o17x3107,o17x3562,o17x3274,o17x4430] q17x6f0_part_0241 q17x6f0_part_0242
    q17x6f0_part_0243 q17x6f0_part_0244)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0246 : Tree := (.leaf [o17x4267,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0247 : Tree := (.leaf [o17x3107,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0248 : Tree := (.leaf [o17x3137])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0249 : Tree := (.leaf [o17x4411,o17x3562])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0250 : Tree := (.split [o17x3272,o17x4303,o17x4355]
    q17x6f0_part_0246 q17x6f0_part_0247 q17x6f0_part_0248 q17x6f0_part_0249)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0251 : Tree := (.leaf [o17x4303,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0252 : Tree := (.leaf [o17x4430,o17x4431])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0253 : Tree := (.leaf [o17x4303,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0254 : Tree := (.leaf [o17x4303,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0255 : Tree := (.split
    [o17x3272,o17x3562,o17x3274,o17x3634,o17x4432] q17x6f0_part_0251 q17x6f0_part_0252
    q17x6f0_part_0253 q17x6f0_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0256 : Tree := (.split [o17x4330, o17x4327, o17x3237,
    o17x3189, o17x3238, o17x4351, o17x4374, o17x3108,
   o17x3815, o17x3295, o17x3287, o17x4308, o17x3266, o17x4309, o17x3357, o17x4270, o17x4329,
   o17x4352, o17x4271, o17x4353, o17x4413, o17x4414, o17x3264, o17x3224, o17x4335, o17x3506,
   o17x4428, o17x3321, o17x3351, o17x4358, o17x4390, o17x3355, o17x4376, o17x3255, o17x4396,
   o17x4283] q17x6f0_part_0240 q17x6f0_part_0245 q17x6f0_part_0250 q17x6f0_part_0255)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0257 : Tree := (.leaf [o17x3065, o17x3066, o17x4284,
    o17x4313, o17x4309])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0258 : Tree := (.leaf
    [o17x4330,o17x3064,o17x3189,o17x4374,o17x4352])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0259 : Tree := (.leaf
    [o17x3065,o17x3189,o17x3066,o17x4284,o17x4313,o17x4309])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0260 : Tree := (.leaf [o17x4330,o17x3065,o17x4284,o17x4374])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0261 : Tree := (.split [o17x3153,
   o17x4266, o17x3138, o17x3312, o17x4269, o17x4425, o17x4271, o17x3122, o17x4436, o17x4419,
   o17x3799] q17x6f0_part_0257 q17x6f0_part_0258 q17x6f0_part_0259 q17x6f0_part_0260)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0262 : Tree := (.leaf [o17x3138, o17x4437, o17x4419])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0263 : Tree := (.leaf [o17x4414,o17x3840,o17x4437])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0264 : Tree := (.leaf [o17x4438])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0265 : Tree := (.leaf [o17x3138,o17x4437])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0266 : Tree := (.split [o17x4330, o17x3153, o17x3189,
    o17x4374, o17x3295, o17x3287, o17x3266, o17x4352,
   o17x4271, o17x4428, o17x4436] q17x6f0_part_0262 q17x6f0_part_0263 q17x6f0_part_0264
    q17x6f0_part_0265)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0267 : Tree := (.leaf [o17x3065, o17x4313])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0268 : Tree := (.leaf [o17x3104,o17x4374])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0269 : Tree := (.leaf [o17x3104,o17x4313])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0270 : Tree := (.leaf [o17x4374,o17x4419])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0271 : Tree := (.split [o17x4330, o17x3064, o17x3153,
    o17x3189, o17x4309, o17x4352, o17x3210, o17x3179] q17x6f0_part_0267 q17x6f0_part_0268
    q17x6f0_part_0269 q17x6f0_part_0270)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0272 : Tree := (.leaf [o17x3371, o17x4414, o17x4420])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0273 : Tree := (.leaf [o17x4352])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0274 : Tree := (.leaf [o17x4352])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0275 : Tree := (.leaf [o17x3371,o17x4352,o17x4420])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0276 : Tree := (.split [o17x4330, o17x3189, o17x4266,
    o17x3138, o17x4374, o17x4269, o17x3287, o17x4308,
   o17x3266, o17x4271, o17x4436, o17x4437, o17x4419] q17x6f0_part_0272 q17x6f0_part_0273
    q17x6f0_part_0274 q17x6f0_part_0275)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0277 : Tree := (.split [o17x4327, o17x3237, o17x4303,
    o17x4267, o17x3238, o17x3108, o17x4369, o17x3262,
   o17x4329, o17x3263, o17x3264, o17x3078, o17x4335, o17x3321, o17x3351, o17x4433, o17x4415,
   o17x4358, o17x4275, o17x4317, o17x4434, o17x3703, o17x4278, o17x4298, o17x4435, o17x3251,
   o17x3355, o17x4396, o17x3369, o17x4283, o17x3098, o17x3370, o17x3101] q17x6f0_part_0261
    q17x6f0_part_0266 q17x6f0_part_0271 q17x6f0_part_0276)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0278 : Tree := (.leaf [o17x4427])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0279 : Tree := (.leaf [o17x4374])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0280 : Tree := (.leaf [o17x4374,o17x4418])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0281 : Tree := (.leaf [o17x4374])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0282 : Tree := (.split [o17x3375, o17x3237, o17x4346,
    o17x4411] q17x6f0_part_0278 q17x6f0_part_0279 q17x6f0_part_0280 q17x6f0_part_0281)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0283 : Tree := (.leaf [o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0284 : Tree := (.leaf [o17x3272,o17x3108,o17x3510,o17x4431])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0285 : Tree := (.leaf [o17x3272,o17x3237])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0286 : Tree := (.leaf [o17x3272,o17x3525,o17x3778,o17x3312])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0287 : Tree := (.split [o17x4327,o17x4411,o17x4374,o17x3224]
    q17x6f0_part_0283 q17x6f0_part_0284 q17x6f0_part_0285 q17x6f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0288 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0289 : Tree := (.leaf [o17x3189])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0290 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0292 : Tree := (.split
    [o17x4327,o17x3237,o17x4411,o17x4374,o17x3224] q17x6f0_part_0288 q17x6f0_part_0289
    q17x6f0_part_0290 q17x6f0_part_0291)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0296 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0297 : Tree := (.split [o17x3375,o17x4327,o17x3237,o17x4374]
    q17x6f0_part_0293 q17x6f0_part_0294 q17x6f0_part_0295 q17x6f0_part_0296)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0298 : Tree := (.split [o17x4330, o17x4303, o17x3371,
    o17x4266, o17x3138, o17x4351, o17x4439, o17x3779,
   o17x4268, o17x3295, o17x3287, o17x4308, o17x3266, o17x4309, o17x4421, o17x4271, o17x3349,
   o17x3372, o17x4414, o17x3562, o17x3264, o17x3634, o17x4335, o17x3321, o17x3351, o17x4422,
   o17x4434, o17x3561, o17x4426, o17x4390, o17x4376, o17x3255, o17x4396, o17x4417, o17x4429,
   o17x4419, o17x3179] q17x6f0_part_0282 q17x6f0_part_0287 q17x6f0_part_0292 q17x6f0_part_0297)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0299 : Tree := (.split [o17x4331, o17x4328, o17x4337,
    o17x3155, o17x3105, o17x3223, o17x3239, o17x4314,
   o17x3207, o17x3149, o17x3123, o17x4404, o17x3233, o17x3284, o17x3167, o17x3092, o17x4276,
   o17x4320, o17x4405, o17x4391, o17x4321, o17x4406, o17x4407, o17x4360, o17x4408, o17x3234,
   o17x4348, o17x3174, o17x4365, o17x3348, o17x4324, o17x4392, o17x4409, o17x4372, o17x4366,
   o17x4282, o17x3097, o17x4325, o17x4410, o17x3178] q17x6f0_part_0235 q17x6f0_part_0256
    q17x6f0_part_0277 q17x6f0_part_0298)
/-- Generated certificate helper. -/
noncomputable def q17x6f0_part_0300 : Tree := (.split [] q17x6f0_part_0084 q17x6f0_part_0149
    q17x6f0_part_0214 q17x6f0_part_0299)

/-- Generated certificate tree. -/
noncomputable def q17x6f0 : Tree := q17x6f0_part_0300
theorem okq17x6f0 : (covered 17 dirs17 (3, 0, 1) (1, 0, 0) (0, 1, 1) q17x6f0 |||
  (sunMask% [
      "4000010004z75/106000000c0000008z84/4z110/2z10/4z73/181z15/204z209/11z18/1z350/",
      "22z26/2z104/46z12/c001z13/8z100/2z231/202z24/2z22/404z15/8z160/8z78/6z33/4z177",
      "/1110008800002z15/12z21/2z69/1z99/4z22/c80200001000400200000001z29/1z60/1000cz",
      "33/8z15/2z37/1z99/60000000c001000a004z19/6000000040080024z22/3080800021z36/100",
      "00101z15/2z45/600000004z109/4z11/101z61/98z30/201z123/8z106/8001z50/105z11/140",
      "000008z76/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
