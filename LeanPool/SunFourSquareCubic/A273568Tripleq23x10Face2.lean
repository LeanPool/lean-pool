/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x10f2` for the tripleq23x10face2 case. -/
noncomputable def q23x10f2_part_0000 : Tree := (.leaf [o23x4167, o23x7254, o23x4099,
    o23x3993, o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0001 : Tree := (.leaf [o23x4082,o23x4167,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0002 : Tree := (.leaf
    [o23x4082,o23x7254,o23x7356,o23x4099,o23x3993,o23x4704])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0003 : Tree := (.leaf [o23x4082,o23x7254,o23x4704])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0004 : Tree := (.split [o23x4202, o23x7177, o23x7472,
    o23x4388] q23x10f2_part_0000 q23x10f2_part_0001 q23x10f2_part_0002 q23x10f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0005 : Tree := (.leaf [o23x4167])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0006 : Tree := (.leaf [o23x4167])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0009 : Tree := (.split [o23x4082, o23x4202, o23x4078,
    o23x4081, o23x7177, o23x7356, o23x4099, o23x3993,
   o23x4704, o23x4388] q23x10f2_part_0005 q23x10f2_part_0006 q23x10f2_part_0007 q23x10f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0010 : Tree := (.leaf [o23x7177,
   o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0011 : Tree := (.leaf [o23x7177])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0012 : Tree := (.leaf [o23x7177,o23x7254])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0013 : Tree := (.leaf [o23x7254,o23x4156,o23x4702,o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0014 : Tree := (.split [o23x4082, o23x4202, o23x7508,
    o23x4081, o23x7450, o23x4704, o23x4388] q23x10f2_part_0010 q23x10f2_part_0011 q23x10f2_part_0012
    q23x10f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0015 : Tree := (.leaf [o23x7177])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0016 : Tree := (.leaf [o23x7177])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0017 : Tree := (.leaf [o23x4702])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0018 : Tree := (.leaf [o23x4702])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0019 : Tree := (.split [o23x4082, o23x4202, o23x7508,
    o23x7450, o23x7254, o23x7472, o23x4704, o23x4663,
   o23x4388] q23x10f2_part_0015 q23x10f2_part_0016 q23x10f2_part_0017 q23x10f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0020 : Tree := (.split [o23x4361, o23x7449, o23x4018,
    o23x7176,
    o23x7242, o23x3959, o23x7207, o23x7208, o23x4059, o23x7365, o23x3964, o23x4379, o23x3968,
    o23x4027, o23x4380, o23x7328, o23x7396, o23x4033, o23x7565, o23x7183, o23x4886, o23x4095,
    o23x7211, o23x7186, o23x7249, o23x4360, o23x4730, o23x7198, o23x7664, o23x7224, o23x4396,
    o23x4320, o23x7202, o23x4003, o23x4004, o23x7397] q23x10f2_part_0004 q23x10f2_part_0009
    q23x10f2_part_0014 q23x10f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0021 : Tree := (.leaf [o23x7449,
   o23x4167, o23x7209, o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0022 : Tree := (.leaf [o23x4167,o23x4027])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0023 : Tree := (.leaf [o23x7782,o23x7366,o23x7370,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0024 : Tree := (.leaf [o23x7449,o23x7209,o23x4027])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0025 : Tree := (.split [o23x4059, o23x7211, o23x7356,
    o23x3993, o23x4003] q23x10f2_part_0021 q23x10f2_part_0022 q23x10f2_part_0023 q23x10f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0026 : Tree := (.leaf [o23x4167,o23x3982])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0027 : Tree := (.leaf [o23x3982,o23x4266])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0028 : Tree := (.leaf [o23x4266])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0029 : Tree := (.leaf [o23x7782])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0030 : Tree := (.split [o23x4184,o23x7218,o23x7366,o23x4147]
    q23x10f2_part_0026 q23x10f2_part_0027 q23x10f2_part_0028 q23x10f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0031 : Tree := (.leaf [o23x7211])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0032 : Tree := (.leaf [o23x4266])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0033 : Tree := (.leaf [o23x4266,o23x4706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0034 : Tree := (.leaf [o23x7211,o23x4706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0035 : Tree := (.split [o23x4184,o23x7508,o23x7782,o23x4147]
    q23x10f2_part_0031 q23x10f2_part_0032 q23x10f2_part_0033 q23x10f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0036 : Tree := (.leaf [o23x7449,
   o23x4202])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0037 : Tree := (.leaf [o23x7356])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0038 : Tree := (.leaf [o23x4202,o23x7356,o23x4706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0039 : Tree := (.leaf [o23x7449,o23x4202])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0040 : Tree := (.split [o23x7508, o23x7450, o23x7782,
    o23x7211, o23x4910, o23x4147, o23x4003] q23x10f2_part_0036 q23x10f2_part_0037 q23x10f2_part_0038
    q23x10f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0041 : Tree := (.split [o23x4082, o23x4018, o23x7176,
    o23x4078, o23x4081, o23x7177, o23x7242, o23x3959,
   o23x7207, o23x7208, o23x7259, o23x7365, o23x7180, o23x3968, o23x4886, o23x7371, o23x7186,
   o23x7249, o23x7569, o23x4360, o23x4730, o23x4099, o23x4704, o23x3995, o23x4320, o23x4004,
   o23x4326] q23x10f2_part_0025 q23x10f2_part_0030 q23x10f2_part_0035 q23x10f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0042 : Tree := (.leaf [o23x3959, o23x4099, o23x4320,
    o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0043 : Tree := (.leaf [o23x3959,o23x7305,o23x4320,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0044 : Tree := (.leaf [o23x7305])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0045 : Tree := (.leaf [o23x7254,o23x4369,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0046 : Tree := (.split [o23x4202,
   o23x7555, o23x7207, o23x7208, o23x4185, o23x7396, o23x4886, o23x7211, o23x7249, o23x7556,
   o23x4730, o23x4004] q23x10f2_part_0042 q23x10f2_part_0043 q23x10f2_part_0044 q23x10f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0047 : Tree := (.leaf [o23x4184, o23x7259, o23x7211,
    o23x4320, o23x4004, o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0048 : Tree := (.leaf
    [o23x4184,o23x7259,o23x4328,o23x4266,o23x7570,o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0049 : Tree := (.leaf [o23x4184,o23x4328,o23x4747,o23x7570])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0050 : Tree := (.leaf [o23x4184,o23x4202,o23x4747,o23x7211])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0051 : Tree := (.split [o23x7207, o23x7208, o23x4185,
    o23x4886, o23x7249, o23x7305, o23x4730, o23x4099] q23x10f2_part_0047 q23x10f2_part_0048
    q23x10f2_part_0049 q23x10f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0052 : Tree := (.leaf [o23x7555, o23x7207, o23x7208,
   o23x7396, o23x4886, o23x7559, o23x4787, o23x7211, o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0053 : Tree := (.leaf
    [o23x7178,o23x7207,o23x7208,o23x4328,o23x4886,o23x7249,o23x4730,o23x4099,o23x7570])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0054 : Tree := (.leaf [o23x4710, o23x4343, o23x4532,
    o23x4328, o23x7452, o23x7372, o23x4787, o23x4730,
   o23x7570, o23x7582])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0055 : Tree := (.leaf
    [o23x4710,o23x7555,o23x7208,o23x7452,o23x7396,o23x4886,o23x7559,o23x4787])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0056 : Tree := (.split [o23x4185, o23x7504, o23x4747,
    o23x7305, o23x7356] q23x10f2_part_0052 q23x10f2_part_0053 q23x10f2_part_0054 q23x10f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0057 : Tree := (.leaf [o23x4202, o23x7254, o23x7249,
    o23x4369, o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0058 : Tree := (.leaf [o23x4202,o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0059 : Tree := (.leaf [o23x4710])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0060 : Tree := (.leaf [o23x4202,o23x7254,o23x4620,o23x4911])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0061 : Tree := (.split [o23x4580, o23x7207, o23x7208,
    o23x7504, o23x7396, o23x4886, o23x7559, o23x4787,
   o23x7211, o23x4633, o23x4166] q23x10f2_part_0057 q23x10f2_part_0058 q23x10f2_part_0059
    q23x10f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0062 : Tree := (.split [o23x4082, o23x4018, o23x7508,
    o23x4078, o23x4081, o23x7242, o23x4691, o23x7450,
   o23x7427, o23x7180, o23x3968, o23x4505, o23x7371, o23x7186, o23x7569, o23x4061, o23x7553,
   o23x4360, o23x4702, o23x4704, o23x4910, o23x4706, o23x4147, o23x7783] q23x10f2_part_0046
    q23x10f2_part_0051 q23x10f2_part_0056 q23x10f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0063 : Tree := (.leaf [o23x7255, o23x4320])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0064 : Tree := (.leaf [o23x4081,o23x4156,o23x3968,o23x4320])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0065 : Tree := (.leaf [o23x4784,o23x4081,o23x4156])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0066 : Tree := (.leaf [o23x4719,o23x4784])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0067 : Tree := (.split [o23x4082, o23x4059, o23x4027,
    o23x4095, o23x4004, o23x7397, o23x4388] q23x10f2_part_0063 q23x10f2_part_0064 q23x10f2_part_0065
    q23x10f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0068 : Tree := (.leaf [o23x4320, o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0069 : Tree := (.leaf [o23x4320,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0071 : Tree := (.leaf [o23x4784,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0072 : Tree := (.split [o23x4082, o23x4081, o23x4156,
    o23x4059, o23x3968, o23x4027, o23x4004, o23x7397] q23x10f2_part_0068 q23x10f2_part_0069
    q23x10f2_part_0070 q23x10f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0073 : Tree := (.leaf [o23x4027,o23x4004,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0074 : Tree := (.leaf [o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0075 : Tree := (.leaf [o23x4719])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0076 : Tree := (.leaf [o23x4719,o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0077 : Tree := (.split [o23x4082,o23x4784,o23x4081,o23x4156]
    q23x10f2_part_0073 q23x10f2_part_0074 q23x10f2_part_0075 q23x10f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0078 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0079 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0080 : Tree := (.leaf [o23x4081,o23x4620,o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0081 : Tree := (.leaf [o23x4620,o23x4625,o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0082 : Tree := (.split [o23x4719, o23x4784, o23x4156,
    o23x7418, o23x7524, o23x4911, o23x4004, o23x4388] q23x10f2_part_0078 q23x10f2_part_0079
    q23x10f2_part_0080 q23x10f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0083 : Tree := (.split [o23x4580, o23x4202, o23x4018,
    o23x7508, o23x7176, o23x7450, o23x7207, o23x7208,
   o23x7254, o23x7365, o23x4379, o23x7328, o23x7396, o23x7351, o23x7565, o23x4205, o23x4886,
   o23x7559, o23x7211, o23x7186, o23x7249, o23x7569, o23x4360, o23x4046, o23x4702, o23x7472,
   o23x4633, o23x4369, o23x4704, o23x7664, o23x4910, o23x7784, o23x4663, o23x4761, o23x4323]
    q23x10f2_part_0067 q23x10f2_part_0072 q23x10f2_part_0077 q23x10f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0084 : Tree := (.split [o23x7205, o23x4015, o23x7364,
    o23x4019, o23x4056, o23x7179, o23x7491,
    o23x4026, o23x7568, o23x7543, o23x3974, o23x4742, o23x7388, o23x4036, o23x4043, o23x4045,
    o23x7286, o23x7194, o23x7544, o23x7545, o23x7245, o23x7251, o23x4063, o23x4171, o23x4672,
    o23x7359, o23x7360, o23x4373, o23x4251, o23x7546, o23x7295, o23x4675, o23x7548, o23x4010,
    o23x7348, o23x4678, o23x7367, o23x7746] q23x10f2_part_0020 q23x10f2_part_0041 q23x10f2_part_0062
    q23x10f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0085 : Tree := (.leaf [o23x4084, o23x7258])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0086 : Tree := (.leaf [o23x4084,o23x7343,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0087 : Tree := (.leaf [o23x7343,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0088 : Tree := (.leaf [o23x7491,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0089 : Tree := (.split [o23x4015, o23x7176, o23x7218,
    o23x7259, o23x4187, o23x4886,
   o23x7186, o23x7289, o23x7749, o23x7367] q23x10f2_part_0085 q23x10f2_part_0086 q23x10f2_part_0087
    q23x10f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0090 : Tree := (.leaf [o23x4018, o23x4155, o23x7749])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0091 : Tree := (.leaf [o23x4155,o23x7369,o23x7391,o23x7749])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0092 : Tree := (.leaf
    [o23x4155,o23x7369,o23x4924,o23x7391,o23x4923,o23x7749])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0093 : Tree := (.leaf [o23x7749])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0094 : Tree := (.split [o23x4219, o23x7218, o23x7259,
    o23x4803, o23x4187, o23x7338, o23x4916, o23x7186,
   o23x7343, o23x7197, o23x7703, o23x4104] q23x10f2_part_0090 q23x10f2_part_0091 q23x10f2_part_0092
    q23x10f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0095 : Tree := (.leaf [o23x7501, o23x7259, o23x4886])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0096 : Tree := (.leaf [o23x7387,o23x7259,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0097 : Tree := (.leaf [o23x7387,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0098 : Tree := (.leaf [o23x7501,o23x7259])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0099 : Tree := (.split [o23x4343, o23x7508, o23x4350,
    o23x4219, o23x4187, o23x7511, o23x7703, o23x4498,
   o23x4180, o23x7579, o23x4923, o23x7367] q23x10f2_part_0095 q23x10f2_part_0096 q23x10f2_part_0097
    q23x10f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0100 : Tree := (.leaf [o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0101 : Tree := (.leaf [o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0102 : Tree := (.leaf [o23x4343,o23x4187,o23x4706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0103 : Tree := (.leaf [o23x4706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0104 : Tree := (.split [o23x4015, o23x7508, o23x4350,
    o23x7259, o23x4886, o23x7703, o23x7783, o23x7367] q23x10f2_part_0100 q23x10f2_part_0101
    q23x10f2_part_0102 q23x10f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0105 : Tree := (.split [o23x7205, o23x4184, o23x7364,
    o23x4081, o23x4019, o23x7297, o23x7208, o23x7179,
   o23x3963, o23x7377, o23x4026, o23x4962, o23x7185, o23x4742, o23x7388, o23x4043, o23x7249,
   o23x4045, o23x7495, o23x4266, o23x3993, o23x3995, o23x4931, o23x4320, o23x4004, o23x7548,
   o23x7348, o23x7349] q23x10f2_part_0089 q23x10f2_part_0094 q23x10f2_part_0099 q23x10f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0106 : Tree := (.leaf [o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0110 : Tree := (.split [o23x7205, o23x7387, o23x7208,
    o23x7259] q23x10f2_part_0106 q23x10f2_part_0107 q23x10f2_part_0108 q23x10f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0112 : Tree := (.leaf [o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0113 : Tree := (.leaf [o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0115 : Tree := (.split
    [o23x7387,o23x7481,o23x7502,o23x7291,o23x7521,o23x4050] q23x10f2_part_0111 q23x10f2_part_0112
    q23x10f2_part_0113 q23x10f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0116 : Tree := (.leaf [o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0117 : Tree := (.leaf [o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0120 : Tree := (.split
    [o23x7387,o23x7481,o23x7502,o23x4930,o23x7521] q23x10f2_part_0116 q23x10f2_part_0117
    q23x10f2_part_0118 q23x10f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0121 : Tree := (.leaf [o23x7208])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0122 : Tree := (.leaf [o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0124 : Tree := (.leaf [o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0125 : Tree := (.split [o23x7205,o23x7387,o23x7481]
    q23x10f2_part_0121 q23x10f2_part_0122 q23x10f2_part_0123 q23x10f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0126 : Tree := (.split [o23x4178, o23x4695, o23x4343,
    o23x4350, o23x7350, o23x4155, o23x4019, o23x4219,
   o23x3956, o23x7337, o23x7323, o23x7369, o23x7297, o23x3963, o23x4334, o23x4187, o23x4924,
   o23x4224, o23x7185, o23x7512, o23x7220, o23x4266, o23x3993, o23x7703, o23x7737, o23x7708,
   o23x4931, o23x4320, o23x7391, o23x7552, o23x7579, o23x4004, o23x7375, o23x4923, o23x7367]
    q23x10f2_part_0110 q23x10f2_part_0115 q23x10f2_part_0120 q23x10f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0127 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0129 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0130 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0131 : Tree := (.split [o23x4219, o23x3963, o23x7579]
    q23x10f2_part_0127 q23x10f2_part_0128 q23x10f2_part_0129 q23x10f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0133 : Tree := (.leaf [o23x7701])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0134 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0135 : Tree := (.leaf [o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0136 : Tree := (.split [o23x4768,o23x3963]
    q23x10f2_part_0132 q23x10f2_part_0133 q23x10f2_part_0134 q23x10f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0141 : Tree := (.split [o23x4768,o23x4548,o23x7312]
    q23x10f2_part_0137 q23x10f2_part_0138 q23x10f2_part_0139 q23x10f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0146 : Tree := (.split [o23x4768,o23x4548,o23x7428]
    q23x10f2_part_0142 q23x10f2_part_0143 q23x10f2_part_0144 q23x10f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0147 : Tree := (.split [o23x7387, o23x4178, o23x4695,
    o23x7501, o23x4710, o23x4343, o23x7508, o23x4350,
   o23x4155, o23x7323, o23x7502, o23x4334, o23x4930, o23x7703, o23x7552, o23x7487, o23x7367]
    q23x10f2_part_0131 q23x10f2_part_0136 q23x10f2_part_0141 q23x10f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0148 : Tree := (.leaf [o23x7208, o23x7259, o23x4886])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0149 : Tree := (.leaf [o23x4343,o23x7208,o23x4187,o23x4886])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0150 : Tree := (.leaf [o23x4343])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0151 : Tree := (.leaf [o23x4343,o23x7208,o23x4886])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0152 : Tree := (.split [o23x4184, o23x4019, o23x4026,
    o23x4505, o23x7185, o23x7249, o23x4045, o23x3995, o23x4004] q23x10f2_part_0148
    q23x10f2_part_0149 q23x10f2_part_0150 q23x10f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0153 : Tree := (.leaf [o23x7208])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0154 : Tree := (.leaf [o23x7387,o23x7481])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0155 : Tree := (.leaf [o23x7387,o23x4710,o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0156 : Tree := (.leaf [o23x7387,o23x4710])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0157 : Tree := (.split [o23x4178, o23x4343, o23x4019,
    o23x7368, o23x7185, o23x4043, o23x3995, o23x7708,
   o23x4004, o23x7375] q23x10f2_part_0153 q23x10f2_part_0154 q23x10f2_part_0155 q23x10f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0162 : Tree := (.split [o23x7387,o23x4710,o23x4548]
    q23x10f2_part_0158 q23x10f2_part_0159 q23x10f2_part_0160 q23x10f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0163 : Tree := (.leaf [o23x4018,o23x7249,o23x4045,o23x7251])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0164 : Tree := (.leaf [o23x4184,o23x7185,o23x4483,o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0165 : Tree := (.leaf [o23x7387,o23x4548])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0166 : Tree := (.leaf
    [o23x7452,o23x4483,o23x4492,o23x7251,o23x7560,o23x4910])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0167 : Tree := (.split [o23x4710,o23x4343,o23x7450,o23x7582]
    q23x10f2_part_0163 q23x10f2_part_0164 q23x10f2_part_0165 q23x10f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0168 : Tree := (.split [o23x7205, o23x7501, o23x7364,
    o23x7508, o23x4350, o23x4081, o23x7179, o23x7504,
   o23x4698, o23x4742, o23x7388, o23x4747, o23x7553, o23x4360, o23x7356, o23x7703, o23x4738,
   o23x4498, o23x4373, o23x4251, o23x7783, o23x7548, o23x7348, o23x7367, o23x7574]
    q23x10f2_part_0152 q23x10f2_part_0157 q23x10f2_part_0162 q23x10f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0169 : Tree := (.split [o23x4082, o23x4283, o23x4078,
    o23x4056, o23x4182, o23x4327, o23x4336, o23x4188,
   o23x7178, o23x4204, o23x7206, o23x4324, o23x7180, o23x4328, o23x4726, o23x3968, o23x7366,
   o23x4185, o23x4317, o23x7568, o23x4207, o23x4697, o23x7370, o23x7247, o23x7371, o23x7372,
   o23x4036, o23x4332, o23x7244, o23x4728, o23x7352, o23x4904, o23x4729, o23x7189, o23x7354,
   o23x7373, o23x7785, o23x4248, o23x7355, o23x4181, o23x7305, o23x7569, o23x4061, o23x4730,
   o23x4099, o23x7245, o23x7570, o23x4704, o23x4177, o23x4147, o23x7546, o23x4694, o23x4010]
    q23x10f2_part_0105 q23x10f2_part_0126 q23x10f2_part_0147 q23x10f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0170 : Tree := (.leaf [o23x4019, o23x7372, o23x7348])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0171 : Tree := (.leaf [o23x7387,o23x7348])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0172 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0173 : Tree := (.leaf [o23x7502,o23x7348])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0174 : Tree := (.split [o23x7205, o23x4082,
   o23x4283, o23x4548, o23x4532, o23x4718, o23x7244, o23x7522, o23x7305, o23x4061, o23x7545,
   o23x7245, o23x4704, o23x7359, o23x4373] q23x10f2_part_0170 q23x10f2_part_0171 q23x10f2_part_0172
    q23x10f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0175 : Tree := (.leaf [o23x7348])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0179 : Tree := (.split
    [o23x7205,o23x7387,o23x4548,o23x7428,o23x7244] q23x10f2_part_0175 q23x10f2_part_0176
    q23x10f2_part_0177 q23x10f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0180 : Tree := (.leaf [o23x4729, o23x4061, o23x4704])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0181 : Tree := (.leaf [o23x7387,o23x4729])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0182 : Tree := (.leaf [o23x4541,o23x7297,o23x7488,o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0183 : Tree := (.leaf [o23x4541,o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0184 : Tree := (.split [o23x4082, o23x4768, o23x7499,
    o23x4283, o23x4580, o23x4548, o23x4679, o23x7509,
   o23x4419, o23x4422, o23x7502, o23x7428, o23x4903, o23x7244, o23x4598, o23x7522, o23x7570,
   o23x7708, o23x4177] q23x10f2_part_0180 q23x10f2_part_0181 q23x10f2_part_0182 q23x10f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0185 : Tree := (.leaf [o23x4201, o23x4283, o23x4620,
    o23x4245, o23x4061, o23x7588])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0186 : Tree := (.leaf
    [o23x7499,o23x4283,o23x7509,o23x4422,o23x4729,o23x4061])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0187 : Tree := (.leaf [o23x4540,o23x7499,o23x7509,o23x4541])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0188 : Tree := (.leaf [o23x4540,o23x7499,o23x4503,o23x4903])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0189 : Tree := (.split [o23x4082, o23x4768, o23x4580,
    o23x4548, o23x4679, o23x4419, o23x7502, o23x7428,
   o23x7453, o23x7372, o23x4718, o23x4598, o23x4704, o23x7708, o23x7359, o23x4769]
    q23x10f2_part_0185 q23x10f2_part_0186 q23x10f2_part_0187 q23x10f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0190 : Tree := (.split [o23x7364, o23x7508, o23x4078,
    o23x4021, o23x7179, o23x4079,
   o23x7550, o23x4505, o23x7452, o23x4317, o23x7511, o23x7504, o23x7787, o23x4093, o23x7388,
   o23x4762, o23x7643, o23x4483, o23x4728, o23x7706, o23x4763, o23x7788, o23x4683, o23x7719,
   o23x4487, o23x7569, o23x7495, o23x4098, o23x3989, o23x7553, o23x4360, o23x4730, o23x4746,
   o23x7246, o23x4492, o23x7435, o23x7563, o23x7554, o23x7367] q23x10f2_part_0174 q23x10f2_part_0179
    q23x10f2_part_0184 q23x10f2_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0192 : Tree := (.leaf [o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0195 : Tree := (.split [o23x7244] q23x10f2_part_0191
    q23x10f2_part_0192 q23x10f2_part_0193 q23x10f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0196 : Tree := (.leaf [o23x4019,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0197 : Tree := (.leaf [o23x4019,o23x4334,o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0198 : Tree := (.leaf [o23x4019,o23x4334,o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0199 : Tree := (.leaf [o23x7244,o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0200 : Tree := (.split [] q23x10f2_part_0196
    q23x10f2_part_0197 q23x10f2_part_0198 q23x10f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0203 : Tree := (.leaf [o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0204 : Tree := (.leaf [o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0205 : Tree := (.split [o23x7488] q23x10f2_part_0201
    q23x10f2_part_0202 q23x10f2_part_0203 q23x10f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0206 : Tree := (.leaf [o23x7244])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0207 : Tree := (.leaf [o23x7244])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0208 : Tree := (.leaf [o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0209 : Tree := (.leaf [o23x7244,o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0210 : Tree := (.split [o23x7488] q23x10f2_part_0206
    q23x10f2_part_0207 q23x10f2_part_0208 q23x10f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0211 : Tree := (.split [o23x7387, o23x4178, o23x4082,
    o23x4768, o23x4548, o23x7428, o23x7180, o23x7550,
   o23x7643, o23x7367] q23x10f2_part_0195 q23x10f2_part_0200 q23x10f2_part_0205 q23x10f2_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0212 : Tree := (.leaf [o23x7550, o23x7244, o23x4098])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0213 : Tree := (.leaf [o23x7387,o23x4178])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0214 : Tree := (.leaf [o23x4178,o23x7453])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0215 : Tree := (.leaf [o23x4184,o23x7463])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0216 : Tree := (.split [o23x4078, o23x7464, o23x7475,
    o23x7778, o23x7495, o23x4492, o23x7367] q23x10f2_part_0212 q23x10f2_part_0213 q23x10f2_part_0214
    q23x10f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0217 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0218 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0219 : Tree := (.leaf [o23x7387,o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0220 : Tree := (.leaf [o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0221 : Tree := (.split [o23x4178,o23x4273,o23x7514]
    q23x10f2_part_0217 q23x10f2_part_0218 q23x10f2_part_0219 q23x10f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0222 : Tree := (.leaf [o23x4273])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0223 : Tree := (.leaf [o23x4273])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0224 : Tree := (.leaf [o23x4273])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0225 : Tree := (.leaf [o23x7463])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0226 : Tree := (.split [o23x4178,o23x7453,o23x7475,o23x7495]
    q23x10f2_part_0222 q23x10f2_part_0223 q23x10f2_part_0224 q23x10f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0227 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0228 : Tree := (.leaf [o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0229 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0230 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0231 : Tree := (.split
    [o23x4184,o23x7463,o23x4472,o23x7464,o23x7475,o23x7778,o23x7495] q23x10f2_part_0227
    q23x10f2_part_0228 q23x10f2_part_0229 q23x10f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0232 : Tree := (.split [o23x4082, o23x4768, o23x7499,
    o23x4580, o23x4548, o23x7508, o23x4679, o23x4188,
   o23x4419, o23x4422, o23x4541, o23x7297, o23x7502, o23x7428, o23x4324, o23x4328, o23x7483,
   o23x7452, o23x4317, o23x7511, o23x7542, o23x4903, o23x7372, o23x7643, o23x4483, o23x4728,
   o23x7706, o23x4598, o23x7688, o23x4763, o23x7522, o23x4487, o23x4765, o23x4587, o23x7708,
   o23x7505, o23x4177, o23x7486, o23x4457, o23x4779, o23x7771, o23x7772, o23x7326, o23x7488,
   o23x7448] q23x10f2_part_0216 q23x10f2_part_0221 q23x10f2_part_0226 q23x10f2_part_0231)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0233 : Tree := (.leaf [o23x4566])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0235 : Tree := (.leaf [o23x4467,o23x7464])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0236 : Tree := (.leaf [o23x4467])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0237 : Tree := (.split [o23x4540, o23x7499, o23x7463,
    o23x7502, o23x4079, o23x7542, o23x7706, o23x4487, o23x4360,
   o23x7776] q23x10f2_part_0233 q23x10f2_part_0234 q23x10f2_part_0235 q23x10f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0238 : Tree := (.leaf [o23x4540, o23x4360])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0239 : Tree := (.leaf [o23x4078,o23x7550,o23x7475,o23x4360])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0240 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0241 : Tree := (.leaf [o23x4540,o23x4360,o23x7776])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0242 : Tree := (.split [o23x7499, o23x4188, o23x7463,
    o23x7297, o23x7502, o23x4324, o23x7706, o23x7522,
   o23x4487, o23x7435, o23x7505, o23x7486, o23x7488] q23x10f2_part_0238 q23x10f2_part_0239
    q23x10f2_part_0240 q23x10f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0243 : Tree := (.leaf [o23x7706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0244 : Tree := (.leaf [o23x7778,o23x7706])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0245 : Tree := (.leaf [o23x4184])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0246 : Tree := (.leaf [o23x7484])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0247 : Tree := (.split [o23x4540, o23x7499, o23x4467,
    o23x7463, o23x7502, o23x7464, o23x7522, o23x7776,
   o23x7505] q23x10f2_part_0243 q23x10f2_part_0244 q23x10f2_part_0245 q23x10f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0248 : Tree := (.leaf [o23x7426, o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0249 : Tree := (.leaf [o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0250 : Tree := (.leaf [o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0251 : Tree := (.leaf [o23x7426])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0252 : Tree := (.split [o23x4540, o23x7499, o23x4467,
    o23x7425, o23x7463, o23x7464, o23x4079, o23x4888,
   o23x7776] q23x10f2_part_0248 q23x10f2_part_0249 q23x10f2_part_0250 q23x10f2_part_0251)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0253 : Tree := (.split [o23x4082, o23x4768, o23x7364,
    o23x4580, o23x4548, o23x4503, o23x4679, o23x4419,
   o23x4422, o23x7428, o23x7366, o23x7483, o23x7452, o23x4317, o23x7453, o23x4903, o23x7492,
   o23x7504, o23x7372, o23x7643, o23x4718, o23x4763, o23x4683, o23x7495, o23x4765, o23x7466,
   o23x4730, o23x7498, o23x4492, o23x4587, o23x7359, o23x4457, o23x4779, o23x7448]
    q23x10f2_part_0237 q23x10f2_part_0242 q23x10f2_part_0247 q23x10f2_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0254 : Tree := (.split [o23x4695, o23x7501, o23x4330,
    o23x4710, o23x4343, o23x4350, o23x7350, o23x4155,
   o23x7242, o23x7491, o23x4428, o23x4026, o23x7455, o23x4113, o23x7370, o23x4698, o23x4506,
   o23x7379, o23x4536, o23x4747, o23x7558, o23x4752, o23x4740, o23x7521, o23x7373, o23x7430,
   o23x4754, o23x7583, o23x7582, o23x7786, o23x7391, o23x7585, o23x7768, o23x7362, o23x4759,
   o23x4760, o23x4761] q23x10f2_part_0190 q23x10f2_part_0211 q23x10f2_part_0232 q23x10f2_part_0253)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0255 : Tree := (.leaf [o23x7207, o23x7328,
   o23x4625, o23x4216, o23x4602, o23x7294, o23x7546, o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0256 : Tree := (.leaf
    [o23x7242,o23x7207,o23x4156,o23x4602,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0257 : Tree := (.leaf
    [o23x7426,o23x4625,o23x4718,o23x7433,o23x7563,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0258 : Tree := (.leaf
    [o23x7177,o23x7426,o23x4625,o23x4216,o23x4602,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0259 : Tree := (.split [o23x7205, o23x4019, o23x7208,
    o23x4059,
   o23x4379, o23x7418, o23x7592, o23x7565, o23x7185, o23x7211, o23x4045, o23x4707, o23x4794,
   o23x4369, o23x7549, o23x7296, o23x7295, o23x4678, o23x7367] q23x10f2_part_0255 q23x10f2_part_0256
    q23x10f2_part_0257 q23x10f2_part_0258)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0260 : Tree := (.leaf [o23x7205, o23x7207, o23x4156,
    o23x7351, o23x7185, o23x7211])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0261 : Tree := (.leaf
    [o23x7205,o23x4018,o23x4156,o23x7211,o23x4061,o23x7296,o23x7519])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0262 : Tree := (.leaf
    [o23x4710,o23x4638,o23x7426,o23x4156,o23x7592,o23x7538,o23x4492])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0263 : Tree := (.leaf [o23x7205, o23x7426, o23x7185,
    o23x7211, o23x4718, o23x7433, o23x7538, o23x7296,
   o23x7458, o23x7519, o23x4595])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0264 : Tree := (.split [o23x4202, o23x7350, o23x4019,
    o23x7242, o23x7208, o23x4697, o23x7561, o23x7565,
   o23x4338, o23x7191, o23x4045, o23x4707, o23x7545, o23x4369, o23x7563, o23x4341, o23x7295,
   o23x7367] q23x10f2_part_0260 q23x10f2_part_0261 q23x10f2_part_0262 q23x10f2_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0265 : Tree := (.leaf [o23x7205, o23x7208, o23x4697,
    o23x7185, o23x4045, o23x4707])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0266 : Tree := (.leaf
    [o23x4710,o23x7208,o23x4697,o23x7592,o23x4045])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0267 : Tree := (.leaf [o23x4540,o23x4710,o23x4728])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0268 : Tree := (.leaf
    [o23x7205,o23x4540,o23x7465,o23x7185,o23x4045])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0269 : Tree := (.split [o23x4518, o23x7350, o23x4019,
    o23x7242, o23x7425, o23x4638, o23x7426, o23x4059,
   o23x4506, o23x4566, o23x7561, o23x7191, o23x7761, o23x7433, o23x7756, o23x4492, o23x7458,
   o23x4592, o23x7459] q23x10f2_part_0265 q23x10f2_part_0266 q23x10f2_part_0267 q23x10f2_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0270 : Tree := (.leaf [o23x4019, o23x4379, o23x4707,
    o23x7549, o23x4388, o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0271 : Tree := (.leaf
    [o23x7350,o23x4019,o23x4707,o23x7549,o23x7563,o23x4678,o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0272 : Tree := (.leaf [o23x4540,o23x4637])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0273 : Tree := (.leaf [o23x4540,o23x4637])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0274 : Tree := (.split [o23x7205, o23x7177, o23x4638,
    o23x7208, o23x7426, o23x4059, o23x4566, o23x4625,
   o23x4216, o23x7592, o23x7185, o23x7433, o23x4045, o23x7756, o23x4794, o23x4369, o23x7458,
   o23x4595] q23x10f2_part_0270 q23x10f2_part_0271 q23x10f2_part_0272 q23x10f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0275 : Tree := (.split [o23x4015,
   o23x4719, o23x4784, o23x7508, o23x4021, o23x4658, o23x7450, o23x7451, o23x7179, o23x7254,
   o23x4620, o23x4542, o23x4262, o23x7396, o23x3974, o23x7566, o23x7559, o23x4787, o23x4382,
   o23x4036, o23x7760, o23x4643, o23x7788, o23x7190, o23x4720, o23x4684, o23x7590, o23x3982,
   o23x7194, o23x4360, o23x4685, o23x4046, o23x4633, o23x7664, o23x4910, o23x4911, o23x7591,
   o23x7360, o23x4663, o23x7448, o23x7746] q23x10f2_part_0259 q23x10f2_part_0264 q23x10f2_part_0269
    q23x10f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0276 : Tree := (.leaf [o23x7205, o23x4082, o23x4018,
    o23x7208,
   o23x7254, o23x3968, o23x4707])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0277 : Tree := (.leaf
    [o23x7205,o23x4082,o23x4518,o23x4018,o23x7208,o23x4886,o23x7286])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0278 : Tree := (.leaf
    [o23x7205,o23x4518,o23x7426,o23x3968,o23x7457,o23x4759])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0279 : Tree := (.leaf
    [o23x4719,o23x4784,o23x4518,o23x4658,o23x4638,o23x4728,o23x7190])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0280 : Tree := (.split [o23x4015, o23x4330, o23x4019,
    o23x4156, o23x4620, o23x4697, o23x4262,
   o23x7396, o23x7559, o23x4036, o23x4245, o23x7227, o23x7590, o23x7191, o23x4045, o23x4061,
   o23x4685, o23x4046, o23x7545, o23x7245, o23x4166, o23x4910, o23x4911, o23x7440, o23x4373,
   o23x7733, o23x7554, o23x7448, o23x7746] q23x10f2_part_0276 q23x10f2_part_0277 q23x10f2_part_0278
    q23x10f2_part_0279)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0281 : Tree := (.leaf [o23x4018, o23x4620, o23x7396,
    o23x4045])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0282 : Tree := (.leaf [o23x4343,o23x4018,o23x7305,o23x7789])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0283 : Tree := (.leaf [o23x4343,o23x4620,o23x7789])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0284 : Tree := (.leaf
    [o23x4518,o23x4343,o23x7426,o23x4262,o23x7789,o23x7440])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0285 : Tree := (.split [o23x7205, o23x4015, o23x4082,
    o23x4078, o23x4019, o23x3968, o23x4697, o23x4536,
   o23x4061, o23x4765, o23x7545, o23x7245, o23x4492, o23x4910, o23x4373, o23x4759, o23x7348]
    q23x10f2_part_0281 q23x10f2_part_0282 q23x10f2_part_0283 q23x10f2_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0286 : Tree := (.leaf [o23x4015, o23x4019, o23x7425,
    o23x3968, o23x4262, o23x4685,
   o23x7245, o23x4910, o23x4911])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0287 : Tree := (.leaf
    [o23x4283,o23x4548,o23x3968,o23x7182,o23x7373,o23x4061,o23x7245,o23x7708])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0288 : Tree := (.leaf [o23x4540, o23x4503, o23x7425,
    o23x4419, o23x4422, o23x7550, o23x7372, o23x7373,
   o23x7430, o23x4730, o23x7776])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0289 : Tree := (.leaf [o23x4540, o23x4503, o23x4566,
    o23x4886, o23x7559, o23x7372, o23x4685, o23x7756,
   o23x7776, o23x4911])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0290 : Tree := (.split [o23x4330, o23x4518, o23x4343,
    o23x4078, o23x4155, o23x7426, o23x7428, o23x4620,
   o23x7492, o23x7379, o23x7787, o23x7457, o23x4728, o23x4765, o23x7789, o23x7440, o23x7768,
   o23x7554, o23x4759] q23x10f2_part_0286 q23x10f2_part_0287 q23x10f2_part_0288 q23x10f2_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0291 : Tree := (.leaf [o23x4719, o23x4330,
   o23x4784, o23x4658, o23x4697, o23x4566, o23x7227, o23x7190, o23x7590, o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0292 : Tree := (.leaf [o23x4330,o23x4078,o23x4697,o23x7554])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0293 : Tree := (.leaf
    [o23x4540,o23x4330,o23x4343,o23x4503,o23x7483,o23x4566])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0294 : Tree := (.leaf [o23x4540, o23x4719, o23x4784,
    o23x4503, o23x4658, o23x4566, o23x7493, o23x7697,
   o23x7190, o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0295 : Tree := (.split [o23x4015, o23x4518, o23x4019,
    o23x7425, o23x4638, o23x7426, o23x4620, o23x4262,
   o23x7457, o23x4886, o23x7559, o23x4728, o23x4685, o23x7756, o23x4046, o23x7245, o23x7538,
   o23x4492, o23x4910, o23x4911, o23x7360, o23x7440, o23x7519] q23x10f2_part_0291 q23x10f2_part_0292
    q23x10f2_part_0293 q23x10f2_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0296 : Tree := (.split [o23x4201, o23x7501, o23x4710,
    o23x7508, o23x7350, o23x7242, o23x4021, o23x4504,
   o23x7450, o23x7179, o23x4026, o23x7542, o23x4506, o23x7561, o23x7236, o23x4787, o23x4718,
   o23x4752, o23x7788, o23x4684, o23x7761, o23x7194, o23x7495, o23x4098, o23x7553, o23x4360,
   o23x4633, o23x7251, o23x4063, o23x7563, o23x4723, o23x7588, o23x4769, o23x7585, o23x7444,
   o23x7367] q23x10f2_part_0280 q23x10f2_part_0285 q23x10f2_part_0290 q23x10f2_part_0295)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0297 : Tree := (.leaf [o23x4719, o23x4784, o23x4019,
    o23x4658, o23x4858, o23x7190, o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0298 : Tree := (.leaf
    [o23x4330,o23x4343,o23x4019,o23x7483,o23x4262,o23x7372,o23x4752])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0299 : Tree := (.leaf
    [o23x4719,o23x4330,o23x4784,o23x7473,o23x4658,o23x4858,o23x7372])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0300 : Tree := (.leaf
    [o23x4719,o23x4784,o23x4343,o23x4658,o23x7372,o23x7459,o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0301 : Tree := (.split [o23x4201, o23x7501,
   o23x4021, o23x7179, o23x7593, o23x4903, o23x7236, o23x7559, o23x7433, o23x7768]
    q23x10f2_part_0297 q23x10f2_part_0298 q23x10f2_part_0299 q23x10f2_part_0300)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0302 : Tree := (.leaf [o23x7236, o23x7559])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0303 : Tree := (.leaf [o23x4082,o23x4903,o23x4730])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0304 : Tree := (.leaf [o23x4082,o23x4903,o23x4489,o23x4462])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0305 : Tree := (.leaf [o23x7236,o23x7559,o23x4489,o23x4462])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0306 : Tree := (.split [o23x4201, o23x7501, o23x4330,
    o23x4548, o23x7473, o23x4419, o23x7179, o23x7483,
   o23x7379, o23x7372, o23x4752, o23x4911, o23x7768] q23x10f2_part_0302 q23x10f2_part_0303
    q23x10f2_part_0304 q23x10f2_part_0305)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0307 : Tree := (.leaf [o23x4201, o23x7593])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0308 : Tree := (.leaf [o23x4467,o23x7464,o23x7373,o23x7467])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0309 : Tree := (.leaf [o23x7461,o23x7423])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0310 : Tree := (.leaf [o23x7423,o23x4201,o23x7424])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0311 : Tree := (.split [o23x4082, o23x7501, o23x4548,
    o23x7473, o23x4419, o23x7483, o23x4903, o23x7372,
   o23x4489, o23x4587, o23x7768, o23x4462] q23x10f2_part_0307 q23x10f2_part_0308 q23x10f2_part_0309
    q23x10f2_part_0310)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0312 : Tree := (.leaf [o23x7501,
   o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0313 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0314 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0315 : Tree := (.leaf [o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0316 : Tree := (.split [o23x7423, o23x4201, o23x4719,
    o23x4784, o23x4343, o23x4658, o23x4858, o23x4903,
   o23x7559, o23x7372, o23x4608, o23x7571, o23x7764, o23x7768, o23x4462] q23x10f2_part_0312
    q23x10f2_part_0313 q23x10f2_part_0314 q23x10f2_part_0315)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0317 : Tree := (.split [o23x4540, o23x4710, o23x7350,
    o23x4503, o23x7242, o23x7425, o23x4504, o23x7463,
   o23x4638, o23x7426, o23x7428, o23x4620, o23x4428, o23x7366, o23x7453, o23x7492, o23x7370,
   o23x4506, o23x4566, o23x7493, o23x7561, o23x4431, o23x7457, o23x4886, o23x4728, o23x7697,
   o23x7759, o23x7521, o23x7761, o23x7495, o23x4765, o23x4685, o23x7756, o23x7498, o23x7776,
   o23x4723, o23x7588, o23x7440, o23x4906, o23x7519, o23x4759] q23x10f2_part_0301 q23x10f2_part_0306
    q23x10f2_part_0311 q23x10f2_part_0316)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0318 : Tree := (.leaf [o23x7205, o23x4015, o23x7177,
    o23x7185, o23x7194, o23x4794, o23x4489])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0319 : Tree := (.leaf [o23x4015, o23x7592, o23x4643,
    o23x7590, o23x3982])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0320 : Tree := (.leaf [o23x4015,o23x4728,o23x3982])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0321 : Tree := (.leaf [o23x7423,o23x7501,o23x4503,o23x4728])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0322 : Tree := (.leaf
    [o23x4015,o23x7423,o23x4728,o23x3982,o23x4794])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0323 : Tree := (.split [o23x4201, o23x4710, o23x7350,
    o23x7463, o23x7668, o23x4262, o23x7759, o23x7709,
   o23x4684] q23x10f2_part_0319 q23x10f2_part_0320 q23x10f2_part_0321 q23x10f2_part_0322)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0324 : Tree := (.leaf [o23x4794])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0325 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0326 : Tree := (.leaf [o23x4343,o23x7764])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0327 : Tree := (.leaf [o23x7531,o23x4794])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0328 : Tree := (.split [o23x7423, o23x4201, o23x4710,
    o23x7350, o23x4503, o23x4618, o23x7463, o23x4728] q23x10f2_part_0324 q23x10f2_part_0325
    q23x10f2_part_0326 q23x10f2_part_0327)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0329 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0330 : Tree := (.split [o23x4540, o23x4719, o23x4784,
    o23x7508, o23x7425, o23x4658, o23x7450, o23x7451,
   o23x4638, o23x7206, o23x7426, o23x7179, o23x7254, o23x4059, o23x4620, o23x7452, o23x7453,
   o23x4858, o23x4903, o23x7492, o23x4506, o23x4566, o23x7561, o23x4431, o23x7465, o23x3974,
   o23x7559, o23x7760, o23x4904, o23x7237, o23x7788, o23x4720, o23x7761, o23x7433, o23x7495,
   o23x4765, o23x4685, o23x7756, o23x7571, o23x7458, o23x4906, o23x7459, o23x7519, o23x4663,
   o23x4637] q23x10f2_part_0318 q23x10f2_part_0323 q23x10f2_part_0328 q23x10f2_part_0329)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0331 : Tree := (.split [o23x7589, o23x7216, o23x7364,
    o23x7449, o23x4056, o23x4679, o23x4715, o23x4691,
   o23x7427, o23x7365, o23x7491, o23x4726, o23x7455, o23x7504, o23x4698, o23x7456, o23x7371,
   o23x7186, o23x4763, o23x4683, o23x7524, o23x4181, o23x7569, o23x7238, o23x7478, o23x4702,
   o23x7435, o23x4704, o23x7471, o23x4776, o23x7479, o23x7359, o23x7224, o23x4722, o23x4588,
   o23x7577, o23x4779, o23x4116, o23x7375, o23x4781, o23x4783, o23x7784] q23x10f2_part_0275
    q23x10f2_part_0296 q23x10f2_part_0317 q23x10f2_part_0330)
/-- Generated certificate helper. -/
noncomputable def q23x10f2_part_0332 : Tree := (.split [] q23x10f2_part_0084
    q23x10f2_part_0169 q23x10f2_part_0254 q23x10f2_part_0331)

/-- Generated certificate tree. -/
noncomputable def q23x10f2 : Tree := q23x10f2_part_0332
theorem okq23x10f2 : (covered 23 dirs23 (5, 2, 5) (0, 1, 0) (1, 0, 1) q23x10f2 |||
  (sunMask% [
      "8084z31/8z10/1z21/480204006040000401000081z25/8102z432/84z46/1z436/4z547/408z1",
      "446/1z68/300e400000000880032z27/110902z28/1az22/5001z24/10000054064z10/2032200",
      "000191z21/912z14/800000000406040088800000000018140000001200000001000011000004z",
      "88/4004z30/4z16/410080000000201z26/8z62/820004z46/8z28/1z21/4001000100010064z1",
      "1/432z11/8z18/90200000042z10/400000000100800000001008000100000000az12/40002z88",
      "/20c8140302z20/40140140000804000000002410000480808000002000080c08000000000101z",
      "22/102z164/2002z38/2z10/1400402z12/408z33/11z12/1008400040000000008z142/2z21/6",
      "0400000000102z65/2z40/101z26/1z220/4z14/200c080002z29/8102z54/4z19/8001410c050",
      "84008z19/8020004z20/4002408z210/200000000406z21/1z23/8000000000202z31/118z12/4",
      "0000000008z104/2002z21/4z325/1z174/102000808z25/110002000000000440000000090000",
      "0000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
