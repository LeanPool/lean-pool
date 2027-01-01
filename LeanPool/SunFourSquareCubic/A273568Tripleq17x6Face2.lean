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


/-- Subdivision tree `q17x6f2` for the tripleq17x6face2 case. -/
noncomputable def q17x6f2_part_0000 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0001 : Tree := (.leaf [o17x4341,o17x4488])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0002 : Tree := (.leaf [o17x4341,o17x4488])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0003 : Tree := (.leaf [o17x4303,o17x4489])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0004 : Tree := (.split [o17x4301,
    o17x4302, o17x3153, o17x4284, o17x4266, o17x4268, o17x4295, o17x4278, o17x3774]
    q17x6f2_part_0000 q17x6f2_part_0001 q17x6f2_part_0002 q17x6f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0005 : Tree := (.leaf [o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0006 : Tree := (.leaf [o17x3144])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0007 : Tree := (.leaf [o17x3232])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0008 : Tree := (.leaf [o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0009 : Tree := (.split
    [o17x4301,o17x4306,o17x3153,o17x4268,o17x4269] q17x6f2_part_0005 q17x6f2_part_0006
    q17x6f2_part_0007 q17x6f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0010 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0011 : Tree := (.leaf [o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0013 : Tree := (.leaf [o17x4345])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0014 : Tree := (.split [o17x4301,o17x4306,o17x4302,o17x3153]
    q17x6f2_part_0010 q17x6f2_part_0011 q17x6f2_part_0012 q17x6f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0015 : Tree := (.leaf [o17x4345, o17x4266, o17x4268,
    o17x4295])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0016 : Tree := (.leaf [o17x4266,o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0017 : Tree := (.leaf [o17x4345,o17x4266])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0018 : Tree := (.leaf [o17x4345,o17x4369,o17x4268])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0019 : Tree := (.split [o17x4301, o17x4302, o17x4284,
    o17x4490, o17x3266, o17x4341, o17x4271, o17x4278,
   o17x3774] q17x6f2_part_0015 q17x6f2_part_0016 q17x6f2_part_0017 q17x6f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0020 : Tree := (.split [o17x3104, o17x3065, o17x3066,
    o17x3105, o17x3137,
    o17x3138, o17x3223, o17x4287, o17x3312, o17x4288, o17x3109, o17x3110, o17x3114, o17x4307,
    o17x3183, o17x4339, o17x4289, o17x4291, o17x4292, o17x3207, o17x4485, o17x4293, o17x3603,
    o17x3122, o17x4486, o17x4375, o17x3141, o17x3167, o17x4277, o17x4296, o17x4297, o17x4407,
    o17x4360, o17x4322, o17x3700, o17x4300, o17x4487, o17x4281, o17x3100] q17x6f2_part_0004
    q17x6f2_part_0009 q17x6f2_part_0014 q17x6f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0021 : Tree := (.leaf [o17x4284, o17x3105, o17x3116,
    o17x4304, o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0022 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0023 : Tree := (.leaf [o17x3436,o17x3138])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0024 : Tree := (.leaf [o17x3436,o17x3138,o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0025 : Tree := (.split [o17x4266, o17x4491, o17x4268,
    o17x4269,
   o17x4492, o17x4292, o17x3122, o17x3609, o17x3141, o17x4275, o17x4317, o17x4299, o17x4300]
    q17x6f2_part_0021 q17x6f2_part_0022 q17x6f2_part_0023 q17x6f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0028 : Tree := (.leaf [o17x4493])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0030 : Tree := (.split
    [o17x4303,o17x4345,o17x4305,o17x4269,o17x4343,o17x3218,o17x3164,o17x4317] q17x6f2_part_0026
    q17x6f2_part_0027 q17x6f2_part_0028 q17x6f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0031 : Tree := (.leaf [o17x4266, o17x4269, o17x4300])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0032 : Tree := (.leaf [o17x4303,o17x4269,o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0034 : Tree := (.leaf [o17x4266,o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0035 : Tree := (.split [o17x3436, o17x4345, o17x4491,
    o17x4492, o17x3604, o17x3164, o17x4317, o17x3612,
   o17x4493, o17x4299] q17x6f2_part_0031 q17x6f2_part_0032 q17x6f2_part_0033 q17x6f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0036 : Tree := (.leaf [o17x4301, o17x4269, o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0037 : Tree := (.leaf [o17x4345,o17x4275,o17x4317])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0038 : Tree := (.leaf [o17x4345,o17x4275,o17x4317])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0039 : Tree := (.leaf [o17x4301,o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0040 : Tree := (.split [o17x3436, o17x4266, o17x3138,
    o17x3223, o17x4492, o17x3604, o17x3122, o17x3617,
   o17x4493, o17x4299, o17x4300] q17x6f2_part_0036 q17x6f2_part_0037 q17x6f2_part_0038
    q17x6f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0041 : Tree := (.split [o17x4306, o17x3104, o17x3153,
    o17x3065, o17x3066, o17x3137, o17x4287, o17x3110,
   o17x3114, o17x3183, o17x4339, o17x4373, o17x4289, o17x4270, o17x4341, o17x4291, o17x3208,
   o17x3149, o17x3078, o17x3326, o17x3212, o17x3084, o17x3085, o17x3607, o17x3228, o17x3608,
   o17x4365, o17x4281, o17x3220, o17x3100] q17x6f2_part_0025 q17x6f2_part_0030 q17x6f2_part_0035
    q17x6f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0042 : Tree := (.leaf [o17x4301, o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0043 : Tree := (.leaf [o17x4492])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0044 : Tree := (.leaf [o17x4301,o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0045 : Tree := (.leaf [o17x4301,o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0046 : Tree := (.split [o17x3104, o17x3137, o17x3223,
    o17x4287, o17x3110, o17x3149, o17x3078, o17x3122,
   o17x3326, o17x4365, o17x3700] q17x6f2_part_0042 q17x6f2_part_0043 q17x6f2_part_0044
    q17x6f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0047 : Tree := (.leaf [o17x3122, o17x3164, o17x4317])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0048 : Tree := (.leaf [o17x3164,o17x4317])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0049 : Tree := (.leaf [o17x3164,o17x4317])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0050 : Tree := (.leaf [o17x3513,o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0051 : Tree := (.split [o17x3104, o17x4344, o17x3137,
    o17x4287, o17x3110, o17x4492, o17x3149, o17x3078,
   o17x3626, o17x3084, o17x3612, o17x4365] q17x6f2_part_0047 q17x6f2_part_0048 q17x6f2_part_0049
    q17x6f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0052 : Tree := (.leaf [o17x3104,
   o17x3540, o17x3122, o17x4365, o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0053 : Tree := (.leaf
    [o17x3104,o17x4287,o17x3110,o17x3164,o17x4501,o17x4488,o17x4502])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0054 : Tree := (.leaf [o17x3411, o17x4503, o17x3137,
    o17x3540, o17x4287, o17x3653, o17x4501, o17x4504,
   o17x4467, o17x4502, o17x4300])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0055 : Tree := (.leaf [o17x4301,o17x4302,o17x3122])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0056 : Tree := (.split [o17x4344, o17x4496, o17x4339,
    o17x3627, o17x3513, o17x4445, o17x3078, o17x4497,
   o17x3688, o17x4498, o17x3405, o17x4466, o17x3449, o17x4499, o17x4500] q17x6f2_part_0052
    q17x6f2_part_0053 q17x6f2_part_0054 q17x6f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0057 : Tree := (.leaf [o17x4301,o17x3104,o17x4302])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0058 : Tree := (.split [o17x4306, o17x3436, o17x3153,
    o17x4345, o17x3065, o17x4402, o17x3138, o17x4307,
   o17x4341, o17x4291, o17x3208, o17x4485, o17x3072, o17x3604, o17x3188, o17x4274, o17x3445,
   o17x3617, o17x4494, o17x4493, o17x4323, o17x3619, o17x4495, o17x3620, o17x4281, o17x3622]
    q17x6f2_part_0046 q17x6f2_part_0051 q17x6f2_part_0056 q17x6f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0059 : Tree := (.leaf [o17x3110, o17x3434])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0060 : Tree := (.leaf [o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0061 : Tree := (.leaf [o17x3434])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0062 : Tree := (.leaf [o17x3779,o17x3434])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0063 : Tree := (.split [o17x3065, o17x4284, o17x3557,
    o17x4271, o17x3774, o17x4507] q17x6f2_part_0059 q17x6f2_part_0060 q17x6f2_part_0061
    q17x6f2_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0064 : Tree := (.leaf [o17x3153,o17x4284,o17x3774])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0065 : Tree := (.leaf [o17x4306,o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0066 : Tree := (.leaf [o17x4306,o17x3153])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0067 : Tree := (.leaf [o17x4412,o17x3774])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0068 : Tree := (.split
    [o17x3065,o17x3110,o17x3167,o17x4322,o17x3631] q17x6f2_part_0064 q17x6f2_part_0065
    q17x6f2_part_0066 q17x6f2_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0069 : Tree := (.leaf [o17x3557, o17x4412, o17x3779,
    o17x4490, o17x4277])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0070 : Tree := (.leaf [o17x4306,o17x4509])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0071 : Tree := (.leaf [o17x4306,o17x4509])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0072 : Tree := (.leaf [o17x3557,o17x4490,o17x4277,o17x4465])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0073 : Tree := (.split [o17x3157, o17x4489, o17x3072,
    o17x3627, o17x3167, o17x4508, o17x4322, o17x4323,
   o17x3631, o17x3449] q17x6f2_part_0069 q17x6f2_part_0070 q17x6f2_part_0071 q17x6f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0074 : Tree := (.leaf [o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0075 : Tree := (.leaf [o17x3072])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0076 : Tree := (.leaf [o17x3072,o17x3627,o17x4511,o17x4512])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0077 : Tree := (.leaf [o17x3627,o17x4511,o17x4512])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0078 : Tree := (.split [o17x4510, o17x3105, o17x3557,
    o17x4412, o17x3779, o17x4490, o17x4489, o17x4277,
   o17x4322, o17x4507, o17x3434] q17x6f2_part_0074 q17x6f2_part_0075 q17x6f2_part_0076
    q17x6f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0079 : Tree := (.split [o17x4301, o17x3104, o17x4302,
    o17x4345, o17x3138, o17x4288, o17x3109, o17x4307,
   o17x4398, o17x3205, o17x4289, o17x4341, o17x3207, o17x4485, o17x4293, o17x3603, o17x3604,
   o17x3122, o17x3326, o17x4505, o17x3128, o17x4506, o17x4493, o17x3700, o17x4300, o17x4499,
   o17x3100] q17x6f2_part_0063 q17x6f2_part_0068 q17x6f2_part_0073 q17x6f2_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0080 : Tree := (.split [o17x4286, o17x4471, o17x3108,
    o17x4338, o17x3589, o17x4290, o17x3117,
    o17x4472, o17x3263, o17x4473, o17x4294, o17x4474, o17x4340, o17x4273, o17x4475, o17x4476,
    o17x3593, o17x4477, o17x3087, o17x4478, o17x3214, o17x4479, o17x3645, o17x3703, o17x4480,
    o17x3596, o17x3597, o17x4481, o17x4482, o17x4483, o17x4484, o17x3598, o17x3599, o17x3600,
    o17x3101, o17x3180, o17x4311] q17x6f2_part_0020 q17x6f2_part_0041 q17x6f2_part_0058
    q17x6f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0081 : Tree := (.leaf [o17x4481])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0083 : Tree := (.leaf [o17x4493])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0084 : Tree := (.leaf [o17x4493,o17x4481])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0085 : Tree := (.split [o17x4269, o17x4343, o17x4290,
    o17x4270, o17x3218, o17x3607, o17x4311] q17x6f2_part_0081 q17x6f2_part_0082 q17x6f2_part_0083
    q17x6f2_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0086 : Tree := (.leaf
    [o17x3334,o17x4342,o17x3238,o17x4269,o17x4290,o17x4270])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0087 : Tree := (.leaf [o17x4269,o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0088 : Tree := (.leaf [o17x4342,o17x4521,o17x4269])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0089 : Tree := (.leaf [o17x4521,o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0090 : Tree := (.leaf [o17x4521,o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0091 : Tree := (.split [o17x3334,o17x3238,o17x4520,o17x3653]
    q17x6f2_part_0087 q17x6f2_part_0088 q17x6f2_part_0089 q17x6f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0092 : Tree := (.leaf [o17x4269, o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0093 : Tree := (.leaf [o17x4269,o17x4343])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0094 : Tree := (.leaf [o17x3238,o17x3604])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0095 : Tree := (.leaf [o17x3604])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0096 : Tree := (.split [o17x4290, o17x3212, o17x4476,
    o17x4501, o17x3607, o17x4493, o17x4481, o17x4311] q17x6f2_part_0092 q17x6f2_part_0093
    q17x6f2_part_0094 q17x6f2_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0097 : Tree := (.split [o17x3104, o17x4303, o17x4305,
    o17x3137, o17x4313, o17x3110, o17x3117, o17x4291, o17x3321,
   o17x3087, o17x3164, o17x4317, o17x4435, o17x3228, o17x4365, o17x4519, o17x3180] q17x6f2_part_0085
    q17x6f2_part_0086 q17x6f2_part_0091 q17x6f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0098 : Tree := (.leaf [o17x4303, o17x4342, o17x4269,
    o17x4291, o17x3159, o17x4435])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0099 : Tree := (.leaf
    [o17x4303,o17x4342,o17x4269,o17x3511,o17x3159,o17x4460])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0100 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0101 : Tree := (.leaf [o17x4303])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0104 : Tree := (.split
    [o17x4342,o17x3311,o17x3511,o17x3159,o17x4460,o17x3261] q17x6f2_part_0100 q17x6f2_part_0101
    q17x6f2_part_0102 q17x6f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0105 : Tree := (.leaf [o17x4269])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0106 : Tree := (.leaf [o17x4269])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0107 : Tree := (.leaf [o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0109 : Tree := (.split
    [o17x4303,o17x4342,o17x3511,o17x4460,o17x3180] q17x6f2_part_0105 q17x6f2_part_0106
    q17x6f2_part_0107 q17x6f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0110 : Tree := (.split [o17x3104, o17x3334, o17x4305,
    o17x4267, o17x3238, o17x4313, o17x4520, o17x3653,
   o17x3110, o17x3117, o17x3803, o17x4359, o17x3228, o17x4522, o17x4365, o17x4396] q17x6f2_part_0098
    q17x6f2_part_0099 q17x6f2_part_0104 q17x6f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0111 : Tree := (.leaf [o17x3104, o17x4303, o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0112 : Tree := (.leaf [o17x3104,o17x3311])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0113 : Tree := (.leaf [o17x3411,o17x3512])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0114 : Tree := (.leaf [o17x3411,o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0115 : Tree := (.split [o17x3238, o17x3614, o17x3321,
    o17x3228, o17x4365] q17x6f2_part_0111 q17x6f2_part_0112 q17x6f2_part_0113 q17x6f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0116 : Tree := (.leaf [o17x3104,o17x4342])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0117 : Tree := (.leaf [o17x4342,o17x3159])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0118 : Tree := (.leaf [o17x4447])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0120 : Tree := (.split
    [o17x3411,o17x3064,o17x3238,o17x3228,o17x3261] q17x6f2_part_0116 q17x6f2_part_0117
    q17x6f2_part_0118 q17x6f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0121 : Tree := (.leaf [o17x3238,o17x3261])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0122 : Tree := (.leaf [o17x3238,o17x3261])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0123 : Tree := (.leaf [o17x3238,o17x4504,o17x3261])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0124 : Tree := (.leaf [o17x4504])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0125 : Tree := (.split
    [o17x3411,o17x4503,o17x4447,o17x4453,o17x3655] q17x6f2_part_0121 q17x6f2_part_0122
    q17x6f2_part_0123 q17x6f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0126 : Tree := (.leaf [o17x3321])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0127 : Tree := (.leaf [o17x3238,o17x3321])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0128 : Tree := (.leaf [o17x4458,o17x4447,o17x4504])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0129 : Tree := (.leaf [o17x4458,o17x4504])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0130 : Tree := (.split [o17x3411,o17x4503,o17x3405]
    q17x6f2_part_0126 q17x6f2_part_0127 q17x6f2_part_0128 q17x6f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0131 : Tree := (.split [o17x3334, o17x4305, o17x4267,
    o17x4285, o17x4521, o17x4520, o17x3653, o17x3511,
   o17x3114, o17x4373, o17x3669, o17x4341, o17x4352, o17x4354, o17x4460, o17x3841, o17x3805,
   o17x3200, o17x4359, o17x4467] q17x6f2_part_0115 q17x6f2_part_0120 q17x6f2_part_0125
    q17x6f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0132 : Tree := (.leaf [o17x3436])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0133 : Tree := (.leaf [o17x4303,o17x3607,o17x4502])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0134 : Tree := (.leaf [o17x3436,o17x4520,o17x4502])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0135 : Tree := (.leaf [o17x3436,o17x4502])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0136 : Tree := (.split [o17x3104, o17x4438, o17x3110,
    o17x4492, o17x4290, o17x3087, o17x3164, o17x4317, o17x3228,
   o17x4365, o17x4481, o17x3180] q17x6f2_part_0132 q17x6f2_part_0133 q17x6f2_part_0134
    q17x6f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0137 : Tree := (.leaf [o17x4303, o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0138 : Tree := (.leaf [o17x4303,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0139 : Tree := (.leaf [o17x3411,o17x3238])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0140 : Tree := (.leaf [o17x4303,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0141 : Tree := (.split [o17x3104, o17x3334, o17x4305,
    o17x4521, o17x4520, o17x4438, o17x3653, o17x3110,
   o17x4359, o17x3228, o17x4365] q17x6f2_part_0137 q17x6f2_part_0138 q17x6f2_part_0139
    q17x6f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0142 : Tree := (.leaf [o17x3436, o17x3110])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0143 : Tree := (.leaf [o17x3321,o17x3805])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0144 : Tree := (.leaf [o17x3436,o17x3482])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0145 : Tree := (.leaf [o17x3436,o17x3482])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0146 : Tree := (.split [o17x3378, o17x3411, o17x3334,
    o17x4503, o17x4520, o17x3653, o17x4373, o17x4352,
   o17x4524, o17x3405, o17x4467, o17x3449, o17x3461] q17x6f2_part_0142 q17x6f2_part_0143
    q17x6f2_part_0144 q17x6f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0147 : Tree := (.leaf [o17x3104, o17x3110,
   o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0148 : Tree := (.leaf
    [o17x3411,o17x4520,o17x3110,o17x4317,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0149 : Tree := (.leaf [o17x3411,o17x4520,o17x4458,o17x4504])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0150 : Tree := (.leaf [o17x3411,o17x4504,o17x4506,o17x3180])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0151 : Tree := (.split [o17x3436, o17x4503, o17x3653,
    o17x4293, o17x4445, o17x3164, o17x4525, o17x3405,
   o17x4467, o17x3449, o17x4481, o17x4502, o17x3461, o17x3600] q17x6f2_part_0147 q17x6f2_part_0148
    q17x6f2_part_0149 q17x6f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0152 : Tree := (.split [o17x3137, o17x4285, o17x3614,
    o17x3117, o17x4341, o17x4291, o17x4294, o17x3604,
   o17x4497, o17x3188, o17x4523, o17x4501, o17x4493, o17x3596, o17x3620, o17x4311] q17x6f2_part_0136
    q17x6f2_part_0141 q17x6f2_part_0146 q17x6f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0153 : Tree := (.split [o17x4306, o17x3153, o17x4345,
    o17x3065, o17x4402, o17x4344, o17x4286, o17x4287,
   o17x4398, o17x4339, o17x4513, o17x4514, o17x4515, o17x3078, o17x4516, o17x4340, o17x4375,
   o17x3322, o17x3626, o17x4477, o17x3328, o17x3608, o17x4494, o17x4488, o17x4280, o17x3647,
   o17x4495, o17x4487, o17x4281, o17x4517, o17x3622, o17x4500, o17x3650, o17x4518] q17x6f2_part_0097
    q17x6f2_part_0110 q17x6f2_part_0131 q17x6f2_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0154 : Tree := (.leaf [o17x4287, o17x4506])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0155 : Tree := (.leaf [o17x4287,o17x4339])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0156 : Tree := (.leaf [o17x3482])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0157 : Tree := (.leaf [o17x3513])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0158 : Tree := (.split [o17x4344, o17x4341, o17x4459,
   o17x4497, o17x4461, o17x4300] q17x6f2_part_0154 q17x6f2_part_0155 q17x6f2_part_0156
    q17x6f2_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0159 : Tree := (.leaf [o17x3137,o17x4339])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0160 : Tree := (.leaf [o17x4339])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0161 : Tree := (.leaf [o17x4461,o17x4532])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0162 : Tree := (.leaf [o17x4461,o17x4300])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0163 : Tree := (.split [o17x3334,o17x4344,o17x4341,o17x3482]
    q17x6f2_part_0159 q17x6f2_part_0160 q17x6f2_part_0161 q17x6f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0164 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0165 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0166 : Tree := (.split [o17x3436, o17x4345, o17x4402,
   o17x4496, o17x4373, o17x4291, o17x4458, o17x4530, o17x3688, o17x4531, o17x3217, o17x3606,
   o17x4478, o17x3547, o17x4495, o17x4481, o17x3622] q17x6f2_part_0158 q17x6f2_part_0163
    q17x6f2_part_0164 q17x6f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0167 : Tree := (.leaf [o17x4305, o17x4341])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0168 : Tree := (.leaf [o17x4305,o17x4267,o17x4341])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0169 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0170 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0171 : Tree := (.split [o17x4344, o17x4535, o17x3217,
    o17x3200,
   o17x4359, o17x4495, o17x3622, o17x4532] q17x6f2_part_0167 q17x6f2_part_0168 q17x6f2_part_0169
    q17x6f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0172 : Tree := (.leaf [o17x4267, o17x3622])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0173 : Tree := (.leaf [o17x4267,o17x3261,o17x3622])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0174 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0175 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0176 : Tree := (.split [o17x4306, o17x4305, o17x4339,
    o17x4341, o17x3454, o17x4447, o17x4536, o17x4495,
   o17x3655, o17x4469] q17x6f2_part_0172 q17x6f2_part_0173 q17x6f2_part_0174 q17x6f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0177 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0178 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0179 : Tree := (.split [o17x3334, o17x4345, o17x4287,
    o17x3511, o17x4395, o17x4373, o17x4515, o17x4384,
   o17x3482, o17x4458, o17x4497, o17x4375, o17x4524, o17x4533, o17x4530, o17x4388, o17x3606,
   o17x4478, o17x3427, o17x4534, o17x4367] q17x6f2_part_0171 q17x6f2_part_0176 q17x6f2_part_0177
    q17x6f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0180 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0181 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0182 : Tree := (.split [o17x3378, o17x3411, o17x4526,
    o17x4527, o17x4503, o17x4285, o17x4520, o17x3653,
   o17x3114, o17x3183, o17x3669, o17x4472, o17x3627, o17x3663, o17x4474, o17x4501, o17x4525,
   o17x4528, o17x3672, o17x4498, o17x4504, o17x3405, o17x4467, o17x3448, o17x3449, o17x4529,
   o17x4502, o17x3461, o17x3523, o17x4500, o17x3676] q17x6f2_part_0166 q17x6f2_part_0179
    q17x6f2_part_0180 q17x6f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0183 : Tree := (.leaf [o17x4412, o17x3779])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0184 : Tree := (.leaf [o17x4412,o17x3779,o17x3072,o17x4498])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0185 : Tree := (.leaf [o17x3779,o17x4496,o17x3072,o17x4498])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0186 : Tree := (.leaf [o17x3375,o17x4543,o17x4412])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0187 : Tree := (.split [o17x3768,
   o17x4542, o17x4510, o17x3105, o17x4289, o17x4294, o17x3214, o17x4277, o17x4511, o17x3791]
    q17x6f2_part_0183 q17x6f2_part_0184 q17x6f2_part_0185 q17x6f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0188 : Tree := (.leaf [o17x3104, o17x4542, o17x3105,
    o17x3214, o17x4277, o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0189 : Tree := (.leaf
    [o17x3104,o17x4509,o17x4338,o17x4445,o17x4528,o17x4511])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0190 : Tree := (.leaf [o17x3435,o17x4509])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0191 : Tree := (.leaf
    [o17x4542,o17x4338,o17x3441,o17x4528,o17x4511,o17x3673])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0192 : Tree := (.split [o17x4510, o17x4496, o17x3157,
    o17x3072, o17x4294, o17x4498, o17x3204, o17x4281,
   o17x3097] q17x6f2_part_0188 q17x6f2_part_0189 q17x6f2_part_0190 q17x6f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0193 : Tree := (.leaf [o17x4427])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0194 : Tree := (.leaf [o17x4509])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0195 : Tree := (.leaf [o17x4427,o17x4514])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0196 : Tree := (.leaf [o17x3375])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0197 : Tree := (.split
    [o17x3435,o17x3470,o17x4496,o17x3157,o17x4281] q17x6f2_part_0193 q17x6f2_part_0194
    q17x6f2_part_0195 q17x6f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0199 : Tree := (.leaf [o17x3072])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0200 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0201 : Tree := (.leaf [o17x3435])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0202 : Tree := (.split
    [o17x3375,o17x4510,o17x3105,o17x4543,o17x3109,o17x3441,o17x4496,o17x4544] q17x6f2_part_0198
    q17x6f2_part_0199 q17x6f2_part_0200 q17x6f2_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0203 : Tree := (.split [o17x4301, o17x4302, o17x3143,
    o17x3589, o17x4290, o17x4489,
   o17x3604, o17x3634, o17x4424, o17x3475, o17x3696, o17x3122, o17x3605, o17x3606, o17x4336,
   o17x4480, o17x4539, o17x4493, o17x4540, o17x4541, o17x4495, o17x4512, o17x3631, o17x3700,
   o17x4481, o17x4482, o17x4349, o17x4499, o17x3600, o17x3100, o17x3101] q17x6f2_part_0187
    q17x6f2_part_0192 q17x6f2_part_0197 q17x6f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0205 : Tree := (.leaf [o17x3411])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0206 : Tree := (.leaf [o17x3411])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0207 : Tree := (.leaf [o17x4466])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0208 : Tree := (.split [o17x4301,
   o17x4306, o17x4302, o17x4546, o17x3475, o17x3122, o17x3605, o17x4323, o17x4540, o17x3100,
   o17x3101] q17x6f2_part_0204 q17x6f2_part_0205 q17x6f2_part_0206 q17x6f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0209 : Tree := (.leaf [o17x4301, o17x4302, o17x3101])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0210 : Tree := (.leaf
    [o17x4344,o17x3653,o17x4467,o17x3101,o17x3676])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0211 : Tree := (.leaf
    [o17x4302,o17x4344,o17x3653,o17x3844,o17x4531,o17x4467,o17x3700])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0212 : Tree := (.leaf [o17x4301,o17x4302,o17x3653,o17x3101])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0213 : Tree := (.split [o17x4306, o17x3378, o17x3411,
    o17x4503, o17x4458, o17x4530, o17x3619, o17x4502,
   o17x4547] q17x6f2_part_0209 q17x6f2_part_0210 q17x6f2_part_0211 q17x6f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0214 : Tree := (.leaf [o17x4548, o17x4540,
   o17x3101])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0215 : Tree := (.leaf [o17x4530,o17x4531,o17x4467,o17x4529])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0216 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0217 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0218 : Tree := (.split [o17x3435, o17x3378, o17x3411,
    o17x4302, o17x4503, o17x4542, o17x3541, o17x3653,
   o17x3511, o17x4458, o17x3517, o17x3844, o17x3700, o17x4502] q17x6f2_part_0214 q17x6f2_part_0215
    q17x6f2_part_0216 q17x6f2_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0219 : Tree := (.leaf [o17x4301, o17x3475])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0220 : Tree := (.leaf [o17x3411])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0221 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0222 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0223 : Tree := (.split [o17x3435, o17x4548, o17x4302,
    o17x4542, o17x3143, o17x3541, o17x3470, o17x3441,
   o17x3122, o17x3605, o17x3517, o17x4549, o17x4466, o17x4540, o17x3700, o17x3100] q17x6f2_part_0219
    q17x6f2_part_0220 q17x6f2_part_0221 q17x6f2_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0224 : Tree := (.split [o17x4509, o17x3540, o17x3589,
    o17x4496, o17x4514, o17x3072, o17x3604, o17x4445,
   o17x4459, o17x3332, o17x3797, o17x4477, o17x3217, o17x3606, o17x3214, o17x4528, o17x4511,
   o17x3673, o17x4539, o17x4498, o17x3405, o17x4494, o17x4493, o17x3596, o17x4495, o17x3631,
   o17x3449, o17x4481, o17x4482, o17x4545, o17x3523, o17x4281, o17x3600] q17x6f2_part_0208
    q17x6f2_part_0213 q17x6f2_part_0218 q17x6f2_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0225 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0226 : Tree := (.leaf [o17x3377])
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0227 : Tree := (.split [o17x3436, o17x4345, o17x4402,
    o17x4285, o17x4307, o17x4398, o17x3669, o17x4341,
   o17x4291, o17x4485, o17x4293, o17x3627, o17x3513, o17x3683, o17x3684, o17x4274, o17x4535,
   o17x4461, o17x3141, o17x3593, o17x3688, o17x4501, o17x4318, o17x4319, o17x3547, o17x4508,
   o17x3691, o17x3692, o17x4537, o17x3128, o17x3617, o17x4504, o17x4465, o17x4300, o17x4538,
   o17x3622, o17x4500] q17x6f2_part_0203 q17x6f2_part_0224 q17x6f2_part_0225 q17x6f2_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x6f2_part_0228 : Tree := (.split [] q17x6f2_part_0080 q17x6f2_part_0153
    q17x6f2_part_0182 q17x6f2_part_0227)

/-- Generated certificate tree. -/
noncomputable def q17x6f2 : Tree := q17x6f2_part_0228
theorem okq17x6f2 : (covered 17 dirs17 (3, 0, 1) (0, 1, 0) (1, 0, 1) q17x6f2 |||
  (sunMask% [
      "11z13/502z74/1z31/8z174/15z15/a001z26/104z27/c8800060400000d15120004z42/220000",
      "000001z16/2z20/1z31/1z51/2z59/8z303/2z142/8z199/8408240800002z10/4z18/32040400",
      "1z10/2z19/22z13/8z30/60000000008z19/640948122048000000048z11/400000008z31/1940",
      "000012800a000000002z62/48022008000000008z72/8z25/1z204/44z33/1z133/2080000001z",
      "201/7z10/182z63/1z36/3a00000068281z53/3020000000204008z33/2z27/2z105/410000000",
      "2z17/4z29/80801z53/18z16/2z19/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
