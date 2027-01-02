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


/-- Subdivision tree `q23x10f0` for the tripleq23x10face0 case. -/
noncomputable def q23x10f0Part0000 : Tree := (.leaf [o23x7254, o23x7472, o23x7294])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0001 : Tree := (.leaf [o23x4191])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0002 : Tree := (.leaf [o23x7491,o23x7472])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0003 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0004 : Tree := (.split [o23x4056, o23x4167, o23x4059,
    o23x7418,
    o23x7388, o23x4099] q23x10f0Part0000 q23x10f0Part0001 q23x10f0Part0002 q23x10f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0005 : Tree := (.leaf [o23x7214, o23x7399,
   o23x7558])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0006 : Tree := (.leaf [o23x7214,o23x7399])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0007 : Tree := (.leaf [o23x7214,o23x4078])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0008 : Tree := (.leaf [o23x7214,o23x7399])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0009 : Tree := (.split [o23x7215, o23x4167, o23x7218,
    o23x4059, o23x4099, o23x4101] q23x10f0Part0005 q23x10f0Part0006 q23x10f0Part0007
    q23x10f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0010 : Tree := (.leaf [o23x4078, o23x4081,
   o23x7491])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0011 : Tree := (.leaf [o23x4078,o23x4081,o23x7218,o23x7491])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0012 : Tree := (.leaf [o23x4082,o23x4081,o23x7491])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0013 : Tree := (.leaf [o23x7218])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0014 : Tree := (.split [o23x4056, o23x4167, o23x4059,
    o23x7388, o23x4099, o23x4063] q23x10f0Part0010 q23x10f0Part0011 q23x10f0Part0012
    q23x10f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0015 : Tree := (.leaf [o23x4073,o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0016 : Tree := (.split [o23x7205, o23x4015, o23x7364,
    o23x7449, o23x4018, o23x4019, o23x7206, o23x7207, o23x7208, o23x7209, o23x7259, o23x7365,
    o23x4026, o23x4379, o23x4380, o23x4698, o23x4033, o23x4886, o23x4095, o23x4157, o23x4762,
    o23x4036, o23x7211, o23x7249, o23x7720, o23x4045, o23x7670, o23x7356, o23x4746, o23x7549,
    o23x7224, o23x4106, o23x7546, o23x4388] q23x10f0Part0004 q23x10f0Part0009 q23x10f0Part0014
    q23x10f0Part0015)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0017 : Tree := (.leaf [o23x7449, o23x4078, o23x7399,
    o23x4116])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0018 : Tree := (.leaf [o23x7230,o23x4078,o23x7399,o23x7271])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0019 : Tree := (.leaf [o23x7449,o23x4078,o23x4151])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0020 : Tree := (.leaf [o23x7449,o23x7230,o23x7209,o23x7399])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0021 : Tree := (.split [o23x7205, o23x7364, o23x4018,
    o23x7418, o23x4113, o23x7249, o23x7238,
   o23x7722] q23x10f0Part0017 q23x10f0Part0018 q23x10f0Part0019 q23x10f0Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0022 : Tree := (.leaf [o23x4018,
   o23x7230, o23x7242, o23x7399, o23x4246, o23x7238])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0023 : Tree := (.leaf
    [o23x7292,o23x7399,o23x4382,o23x4246,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0024 : Tree := (.leaf [o23x7242,o23x4151,o23x4246,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0025 : Tree := (.leaf [o23x7230,o23x7399,o23x4382,o23x4246])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0026 : Tree := (.split [o23x4078, o23x7337, o23x4124,
    o23x4187, o23x4112, o23x4133, o23x4120, o23x7673,
   o23x7227, o23x4074, o23x7287, o23x7228, o23x7229, o23x7723, o23x7271] q23x10f0Part0022
    q23x10f0Part0023 q23x10f0Part0024 q23x10f0Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0027 : Tree := (.leaf [o23x7205, o23x7364, o23x4079,
    o23x7670,
   o23x7238])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0028 : Tree := (.leaf
    [o23x4155,o23x4187,o23x4112,o23x4120,o23x7232,o23x7287,o23x7271,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0029 : Tree := (.leaf
    [o23x7205,o23x7364,o23x7350,o23x4155,o23x4079,o23x4187,o23x7287,o23x7271,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0030 : Tree := (.leaf
    [o23x4079,o23x4187,o23x4120,o23x7673,o23x7238,o23x7287,o23x7228,o23x7271])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0031 : Tree := (.split [o23x4018, o23x4078, o23x7242,
    o23x7337, o23x4124, o23x4151, o23x4026, o23x7706,
   o23x7227, o23x7249, o23x7229, o23x7723] q23x10f0Part0027 q23x10f0Part0028 q23x10f0Part0029
    q23x10f0Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0032 : Tree := (.leaf [o23x7337, o23x7706,
   o23x7240, o23x7722])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0033 : Tree := (.leaf
    [o23x7337,o23x4124,o23x7241,o23x7287,o23x7723])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0034 : Tree := (.leaf
    [o23x7337,o23x4124,o23x7706,o23x7722,o23x7723])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0035 : Tree := (.leaf [o23x7241,o23x7240])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0036 : Tree := (.split [o23x4018, o23x7230, o23x4156,
    o23x7418, o23x4112, o23x7399, o23x4120, o23x7673,
   o23x4169, o23x4074, o23x7249, o23x7238, o23x7724, o23x7271] q23x10f0Part0032 q23x10f0Part0033
    q23x10f0Part0034 q23x10f0Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0037 : Tree := (.split [o23x7215, o23x7216, o23x7214,
    o23x4084, o23x4057, o23x4021, o23x7258, o23x4087,
   o23x7208, o23x7218, o23x7259, o23x7279, o23x4027, o23x7210, o23x7280, o23x4207, o23x4033,
   o23x7351, o23x4093, o23x7211, o23x7220, o23x4043, o23x4045, o23x4098, o23x7721, o23x4101,
   o23x7289] q23x10f0Part0021 q23x10f0Part0026 q23x10f0Part0031 q23x10f0Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0038 : Tree := (.leaf [o23x7209, o23x4059, o23x4063,
    o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0039 : Tree := (.leaf [o23x7215,o23x7209])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0040 : Tree := (.leaf [o23x7371,o23x4704,o23x4063])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0041 : Tree := (.leaf [o23x7209,o23x4059,o23x4063,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0042 : Tree := (.split [o23x4015, o23x4082, o23x7449,
    o23x4081, o23x7491, o23x4886, o23x7670,
   o23x7569] q23x10f0Part0038 q23x10f0Part0039 q23x10f0Part0040 q23x10f0Part0041)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0043 : Tree := (.leaf [o23x4015,
   o23x4082, o23x7215, o23x7449])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0044 : Tree := (.leaf [o23x4178,o23x4187,o23x7287,o23x7573])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0045 : Tree := (.leaf
    [o23x4015,o23x4178,o23x4081,o23x4187,o23x7287])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0046 : Tree := (.leaf [o23x7215,o23x7214,o23x7501,o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0047 : Tree := (.split [o23x4084, o23x7258, o23x4151,
    o23x4224, o23x7551, o23x7246, o23x4326] q23x10f0Part0043 q23x10f0Part0044 q23x10f0Part0045
    q23x10f0Part0046)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0048 : Tree := (.leaf [o23x4184, o23x4185])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0049 : Tree := (.leaf [o23x4178,o23x7277,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0050 : Tree := (.leaf [o23x4178,o23x4187,o23x4185])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0051 : Tree := (.leaf [o23x7670])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0052 : Tree := (.split [o23x4015, o23x4082, o23x4081,
    o23x4151, o23x4886, o23x7246, o23x4704, o23x7725,
   o23x4326] q23x10f0Part0048 q23x10f0Part0049 q23x10f0Part0050 q23x10f0Part0051)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0053 : Tree := (.leaf [o23x4015,
   o23x4081, o23x4059])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0054 : Tree := (.leaf [o23x7214,o23x7501,o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0055 : Tree := (.leaf [o23x4015,o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0056 : Tree := (.leaf [o23x7214,o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0057 : Tree := (.split [o23x7215, o23x7449, o23x7258,
    o23x7209, o23x7211, o23x7670, o23x7722] q23x10f0Part0053 q23x10f0Part0054 q23x10f0Part0055
    q23x10f0Part0056)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0058 : Tree := (.split [o23x7205, o23x7364, o23x4018,
    o23x4078, o23x4019, o23x7242, o23x4167, o23x7207,
   o23x7208, o23x7218, o23x4079, o23x7259, o23x7365, o23x4026, o23x4033, o23x4742, o23x7388,
   o23x4036, o23x4043, o23x7249, o23x4045, o23x7238, o23x7356, o23x4730, o23x4099, o23x7549,
   o23x4104] q23x10f0Part0042 q23x10f0Part0047 q23x10f0Part0052 q23x10f0Part0057)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0059 : Tree := (.leaf [o23x7205, o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0060 : Tree := (.leaf [o23x7205,
   o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0062 : Tree := (.leaf [o23x7449,o23x7337,o23x7208,o23x4113])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0063 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0064 : Tree := (.split [o23x7230, o23x7258, o23x4112,
    o23x4391, o23x4134, o23x7222, o23x7271] q23x10f0Part0060 q23x10f0Part0061 q23x10f0Part0062
    q23x10f0Part0063)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0065 : Tree := (.leaf [o23x4059])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0066 : Tree := (.leaf [o23x7258,o23x7721])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0067 : Tree := (.leaf [o23x7258,o23x4059])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0068 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0069 : Tree := (.split
    [o23x7205,o23x7364,o23x7449,o23x7218,o23x4113,o23x4045,o23x4099] q23x10f0Part0065
    q23x10f0Part0066 q23x10f0Part0067 q23x10f0Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0070 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0072 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0073 : Tree := (.leaf [o23x7205])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0074 : Tree := (.split [o23x4073,o23x4201,o23x7351]
    q23x10f0Part0070 q23x10f0Part0071 q23x10f0Part0072 q23x10f0Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0075 : Tree := (.split [o23x7215, o23x7216, o23x7214,
    o23x4018, o23x4057, o23x4021, o23x7225, o23x4087,
   o23x7207, o23x7209, o23x4027, o23x4191, o23x7418, o23x7210, o23x4380, o23x7219, o23x7328,
   o23x7399, o23x7235, o23x4192, o23x4093, o23x7211, o23x7673, o23x7726, o23x4169, o23x7240,
   o23x4074, o23x4043, o23x7249, o23x4046, o23x7251, o23x4171, o23x4101, o23x7252, o23x7591,
   o23x7253, o23x7546, o23x4116] q23x10f0Part0059 q23x10f0Part0064 q23x10f0Part0069
    q23x10f0Part0074)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0076 : Tree := (.split [o23x3953, o23x7175, o23x4361,
    o23x7176, o23x7177, o23x3956, o23x7178,
    o23x3961, o23x7179, o23x3963, o23x3964, o23x3967, o23x7181, o23x3968, o23x3971, o23x3973,
    o23x7182, o23x3974, o23x7183, o23x7184, o23x7185, o23x7186, o23x3977, o23x3978, o23x3979,
    o23x7187, o23x7719, o23x7190, o23x7191, o23x7192, o23x3982, o23x7194, o23x3985, o23x3986,
    o23x7195, o23x3988, o23x3989, o23x4360, o23x7196, o23x3990, o23x3993, o23x7197, o23x7198,
    o23x7199, o23x3999, o23x7201, o23x4000, o23x4396, o23x4320, o23x7202, o23x4003, o23x4004,
    o23x7295, o23x4899, o23x4010, o23x4012, o23x4013] q23x10f0Part0016 q23x10f0Part0037
    q23x10f0Part0058 q23x10f0Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0077 : Tree := (.leaf [o23x7337,
   o23x7208, o23x4262, o23x7733])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0078 : Tree := (.leaf [o23x7734,o23x7307,o23x4842])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0079 : Tree := (.leaf [o23x7337,o23x7734])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0080 : Tree := (.leaf [o23x4268,o23x7307,o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0081 : Tree := (.split [o23x3956, o23x4124, o23x7290,
   o23x7178, o23x4087, o23x3962, o23x7292, o23x7181, o23x7351, o23x4093, o23x4254, o23x7719,
   o23x4043, o23x7250, o23x7198, o23x7293, o23x7200, o23x4320, o23x4400] q23x10f0Part0077
    q23x10f0Part0078 q23x10f0Part0079 q23x10f0Part0080)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0082 : Tree := (.leaf [o23x4087, o23x7292, o23x7181,
    o23x7307, o23x7351, o23x7303, o23x4043, o23x7250,
   o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0083 : Tree := (.leaf
    [o23x4178,o23x4285,o23x4286,o23x7311,o23x7609])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0084 : Tree := (.leaf
    [o23x4285,o23x7181,o23x7250,o23x7570,o23x7198,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0085 : Tree := (.leaf [o23x4268,o23x7292,o23x7407,o23x7609])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0086 : Tree := (.split [o23x4273, o23x4124, o23x7734,
    o23x7298, o23x7377, o23x7300, o23x7244, o23x4254,
   o23x3985, o23x4292, o23x4842, o23x7617, o23x7293, o23x7302, o23x7735, o23x7736, o23x7332]
    q23x10f0Part0082 q23x10f0Part0083 q23x10f0Part0084 q23x10f0Part0085)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0087 : Tree := (.leaf [o23x7176, o23x4155,
   o23x7290, o23x7178, o23x4043, o23x7552])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0088 : Tree := (.leaf [o23x4155,o23x7298,o23x4292,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0089 : Tree := (.leaf
    [o23x4155,o23x7178,o23x7737,o23x7552,o23x4341])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0090 : Tree := (.leaf
    [o23x7290,o23x7178,o23x7298,o23x7292,o23x4043,o23x4292])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0091 : Tree := (.split [o23x4178, o23x4273, o23x3956,
    o23x4124, o23x7297, o23x4087, o23x7734, o23x7181,
   o23x7351, o23x4093, o23x4254, o23x7250, o23x7198, o23x4842] q23x10f0Part0087 q23x10f0Part0088
    q23x10f0Part0089 q23x10f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0092 : Tree := (.leaf [o23x4124, o23x3962, o23x7181,
    o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0093 : Tree := (.leaf
    [o23x4273,o23x4124,o23x7734,o23x4842,o23x7617,o23x7609])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0094 : Tree := (.leaf
    [o23x4273,o23x4124,o23x7734,o23x7181,o23x4842,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0095 : Tree := (.leaf [o23x4407,o23x7617,o23x7609,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0096 : Tree := (.split [o23x4268, o23x7176, o23x7290,
    o23x7292, o23x7307, o23x4269, o23x7407, o23x7303,
   o23x4254, o23x7198, o23x4400] q23x10f0Part0092 q23x10f0Part0093 q23x10f0Part0094
    q23x10f0Part0095)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0097 : Tree := (.split [o23x3953,
   o23x7214, o23x7175, o23x4084, o23x4078, o23x4130, o23x7277, o23x3967, o23x7278, o23x7279,
   o23x7231, o23x7338, o23x4112, o23x7281, o23x7339, o23x4033, o23x4244, o23x7211, o23x4134,
   o23x7227, o23x4074, o23x7731, o23x7317, o23x7222, o23x7286, o23x7732, o23x7287, o23x7288,
   o23x4370, o23x4371, o23x4251, o23x7397, o23x4253] q23x10f0Part0081 q23x10f0Part0086
    q23x10f0Part0091 q23x10f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0098 : Tree := (.leaf [o23x4084, o23x7339, o23x4823])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0099 : Tree := (.leaf [o23x4407,o23x4823])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0100 : Tree := (.leaf [o23x4084,o23x4932])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0101 : Tree := (.leaf [o23x4268,o23x4407,o23x4823])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0102 : Tree := (.split [o23x7214, o23x4078, o23x7377,
    o23x7300, o23x7235, o23x7227, o23x7286,
   o23x7617, o23x7293] q23x10f0Part0098 q23x10f0Part0099 q23x10f0Part0100 q23x10f0Part0101)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0103 : Tree := (.leaf [o23x4078, o23x7377])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0104 : Tree := (.leaf
    [o23x7489,o23x4553,o23x4650,o23x4412,o23x7381])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0105 : Tree := (.leaf [o23x7489,o23x4078,o23x4553,o23x4650])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0106 : Tree := (.leaf [o23x4268,o23x7377,o23x4412,o23x7659])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0107 : Tree := (.split [o23x7214, o23x4407, o23x4269,
    o23x7300, o23x4430, o23x4823, o23x4244, o23x7617,
   o23x7293, o23x7505, o23x7601, o23x4563, o23x7203] q23x10f0Part0103 q23x10f0Part0104
    q23x10f0Part0105 q23x10f0Part0106)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0108 : Tree := (.leaf [o23x7214, o23x7377, o23x7300,
    o23x7235, o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0109 : Tree := (.leaf
    [o23x4130,o23x7377,o23x7742,o23x7300,o23x4553,o23x7688,o23x7617,o23x7505])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0110 : Tree := (.leaf
    [o23x4155,o23x4331,o23x4553,o23x7688,o23x4701,o23x7505,o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0111 : Tree := (.leaf
    [o23x7214,o23x7377,o23x7300,o23x4823,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0112 : Tree := (.split [o23x7489, o23x4078, o23x4124,
    o23x7684, o23x7227, o23x4932, o23x7293, o23x7741,
   o23x7203] q23x10f0Part0108 q23x10f0Part0109 q23x10f0Part0110 q23x10f0Part0111)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0113 : Tree := (.leaf [o23x4033, o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0114 : Tree := (.leaf [o23x4412,o23x7293,o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0115 : Tree := (.leaf [o23x7293])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0116 : Tree := (.leaf [o23x4033,o23x4412])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0117 : Tree := (.split [o23x4268, o23x4407, o23x7377,
    o23x7300, o23x4823, o23x7283, o23x7617, o23x4563,
   o23x7743] q23x10f0Part0113 q23x10f0Part0114 q23x10f0Part0115 q23x10f0Part0116)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0118 : Tree := (.split [o23x4285, o23x4286, o23x7175,
    o23x4273, o23x7311, o23x7312, o23x4287, o23x7738,
   o23x7277, o23x7734, o23x3967, o23x7279, o23x4191, o23x7398, o23x7316, o23x4134, o23x4254,
   o23x7380, o23x4074, o23x7405, o23x7317, o23x7305, o23x7318, o23x4290, o23x4292, o23x4370,
   o23x4922, o23x4842, o23x7609, o23x7302, o23x4293, o23x7739, o23x7321, o23x7735, o23x7740,
   o23x7346] q23x10f0Part0102 q23x10f0Part0107 q23x10f0Part0112 q23x10f0Part0117)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0119 : Tree := (.leaf [o23x4019,
   o23x7178, o23x4087, o23x4331, o23x4254, o23x4074, o23x7250, o23x4341])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0120 : Tree := (.leaf
    [o23x4285,o23x7502,o23x7298,o23x4331,o23x4254,o23x7405,o23x7735])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0121 : Tree := (.leaf
    [o23x7350,o23x4019,o23x7502,o23x4331,o23x7250,o23x4341])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0122 : Tree := (.leaf
    [o23x4285,o23x7298,o23x4207,o23x4244,o23x4254,o23x4074,o23x7250])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0123 : Tree := (.split [o23x4178, o23x4155, o23x3956,
    o23x7297, o23x7378, o23x4932, o23x7222,
   o23x7327, o23x7198, o23x4370, o23x7609, o23x4147, o23x7552, o23x7389] q23x10f0Part0119
    q23x10f0Part0120 q23x10f0Part0121 q23x10f0Part0122)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0124 : Tree := (.leaf [o23x4178, o23x3956, o23x7405])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0125 : Tree := (.leaf [o23x4553,o23x7688,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0126 : Tree := (.leaf [o23x4178,o23x3956,o23x4553])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0127 : Tree := (.leaf [o23x7339,o23x7405])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0128 : Tree := (.split [o23x4285, o23x7489, o23x4286,
    o23x7311, o23x4155, o23x4287, o23x7378, o23x4191,
   o23x7745, o23x4331, o23x7316, o23x4254, o23x4074, o23x4932, o23x4701, o23x4370, o23x7609,
   o23x4293, o23x7735] q23x10f0Part0124 q23x10f0Part0125 q23x10f0Part0126 q23x10f0Part0127)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0129 : Tree := (.leaf [o23x7350, o23x4019,
   o23x7222, o23x3993, o23x7198, o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0130 : Tree := (.leaf
    [o23x4768,o23x7489,o23x4019,o23x7322,o23x7735,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0131 : Tree := (.leaf
    [o23x4768,o23x7489,o23x4019,o23x7322,o23x3993,o23x7552])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0132 : Tree := (.leaf
    [o23x7489,o23x7311,o23x4254,o23x4370,o23x7735])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0133 : Tree := (.split [o23x4178, o23x4155, o23x3956,
    o23x7297, o23x7502, o23x7378, o23x4331, o23x4553,
   o23x7385, o23x4932, o23x7327, o23x7609, o23x4147, o23x4341] q23x10f0Part0129 q23x10f0Part0130
    q23x10f0Part0131 q23x10f0Part0132)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0134 : Tree := (.leaf [o23x4178, o23x3956, o23x7378,
   o23x7222, o23x7198])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0135 : Tree := (.leaf [o23x7300,o23x4932,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0136 : Tree := (.leaf
    [o23x4178,o23x3956,o23x7378,o23x4331,o23x4932])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0137 : Tree := (.leaf [o23x7377,o23x4207,o23x7300,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0138 : Tree := (.split [o23x4285, o23x7214, o23x4286,
    o23x7311, o23x4084, o23x4244, o23x7316, o23x4254,
   o23x4074, o23x7405, o23x4370, o23x7609, o23x7735] q23x10f0Part0134 q23x10f0Part0135
    q23x10f0Part0136 q23x10f0Part0137)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0139 : Tree := (.split [o23x7175, o23x4273, o23x4078,
    o23x7312, o23x4124, o23x4305, o23x4204, o23x7277,
   o23x7734, o23x7291, o23x3967, o23x7278, o23x7279, o23x7338, o23x7235, o23x7211, o23x7244,
   o23x3979, o23x7684, o23x7227, o23x7286, o23x7305, o23x3985, o23x7325, o23x4307, o23x7318,
   o23x4250, o23x4266, o23x7409, o23x7570, o23x4842, o23x7293, o23x7302, o23x7744, o23x7326,
   o23x7741] q23x10f0Part0123 q23x10f0Part0128 q23x10f0Part0133 q23x10f0Part0138)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0140 : Tree := (.leaf [o23x4078, o23x7290, o23x3962,
    o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0141 : Tree := (.leaf
    [o23x4273,o23x7311,o23x3962,o23x7734,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0142 : Tree := (.leaf
    [o23x4273,o23x7311,o23x4078,o23x7290,o23x7734])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0143 : Tree := (.leaf [o23x7311,o23x7290,o23x3962,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0144 : Tree := (.split [o23x7175, o23x4084,
   o23x7176, o23x7292, o23x3967, o23x7227] q23x10f0Part0140 q23x10f0Part0141 q23x10f0Part0142
    q23x10f0Part0143)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0145 : Tree := (.leaf [o23x7175, o23x7176,
   o23x4514, o23x7734, o23x3967, o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0146 : Tree := (.leaf [o23x7175,o23x7734,o23x3967,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0147 : Tree := (.leaf [o23x7175,o23x7734,o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0148 : Tree := (.leaf [o23x7230,o23x7176,o23x4514,o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0149 : Tree := (.split [o23x4273, o23x7311, o23x4084,
    o23x7380, o23x4922, o23x4563] q23x10f0Part0145 q23x10f0Part0146 q23x10f0Part0147
    q23x10f0Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0150 : Tree := (.leaf [o23x7176, o23x4078])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0151 : Tree := (.leaf [o23x4078])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0152 : Tree := (.leaf [o23x4078,o23x7339])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0153 : Tree := (.leaf [o23x7176])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0154 : Tree := (.split [o23x7175, o23x4273, o23x7311,
    o23x4084, o23x7734, o23x3967, o23x7380, o23x7227,
   o23x4922] q23x10f0Part0150 q23x10f0Part0151 q23x10f0Part0152 q23x10f0Part0153)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0155 : Tree := (.leaf [o23x4273, o23x7565, o23x7336,
    o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0156 : Tree := (.leaf [o23x4273,o23x4514,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0157 : Tree := (.leaf [o23x7175,o23x4273,o23x4514,o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0158 : Tree := (.leaf [o23x4273,o23x4514,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0159 : Tree := (.split [o23x7311, o23x7230, o23x4084,
    o23x7176, o23x7209, o23x3962, o23x4563, o23x4388] q23x10f0Part0155 q23x10f0Part0156
    q23x10f0Part0157 q23x10f0Part0158)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0160 : Tree := (.split [o23x4268, o23x7312, o23x7218,
    o23x4407, o23x7277, o23x7298, o23x7377, o23x7278,
   o23x7279, o23x4191, o23x4269, o23x7398, o23x7300, o23x4823, o23x7407, o23x4033, o23x7303,
   o23x4244, o23x4134, o23x4254, o23x7283, o23x7731, o23x7330, o23x4370, o23x4371, o23x7617,
   o23x7609, o23x7301, o23x7331, o23x4300, o23x4200, o23x7332] q23x10f0Part0144 q23x10f0Part0149
    q23x10f0Part0154 q23x10f0Part0159)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0161 : Tree := (.split [o23x4217, o23x7256, o23x4219,
    o23x4389, o23x7217, o23x7226, o23x4354, o23x7258,
   o23x4167, o23x4221, o23x7259, o23x3964, o23x7260, o23x4187, o23x4223, o23x7219, o23x4224,
   o23x7261, o23x7262, o23x3973, o23x4192, o23x4120, o23x7263, o23x7188, o23x7264, o23x7266,
   o23x7192, o23x4228, o23x7268, o23x7269, o23x7376, o23x7270, o23x7727, o23x7728, o23x7687,
   o23x4232, o23x7228, o23x7271, o23x4101, o23x7252, o23x7273, o23x4146, o23x4050, o23x4235,
   o23x7729, o23x4138, o23x4239, o23x7276, o23x4242, o23x4012, o23x7730] q23x10f0Part0097
    q23x10f0Part0118 q23x10f0Part0139 q23x10f0Part0160)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0162 : Tree := (.leaf [o23x4015, o23x4886, o23x7367])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0163 : Tree := (.leaf [o23x4217,o23x7211])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0164 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0165 : Tree := (.leaf [o23x4015,o23x4217,o23x7211])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0166 : Tree := (.split [o23x7205, o23x4082, o23x4018,
    o23x7176, o23x4056, o23x7258, o23x7277, o23x4803, o23x4036,
   o23x4061, o23x7495, o23x4704] q23x10f0Part0162 q23x10f0Part0163 q23x10f0Part0164
    q23x10f0Part0165)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0167 : Tree := (.leaf [o23x7205,
   o23x4082, o23x4056, o23x4036, o23x7245])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0168 : Tree := (.leaf
    [o23x4056,o23x7734,o23x7280,o23x7271,o23x4345])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0169 : Tree := (.leaf
    [o23x7205,o23x4082,o23x4056,o23x4036,o23x7245])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0170 : Tree := (.leaf
    [o23x4361,o23x7176,o23x4056,o23x7280,o23x7184,o23x7271])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0171 : Tree := (.split [o23x4217, o23x4330, o23x4155,
    o23x4188, o23x7258, o23x7369, o23x7291, o23x4803,
   o23x4331, o23x7395, o23x7232, o23x3986, o23x4061, o23x4704, o23x7375] q23x10f0Part0167
    q23x10f0Part0168 q23x10f0Part0169 q23x10f0Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0172 : Tree := (.leaf [o23x4018, o23x4962, o23x7495,
    o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0173 : Tree := (.leaf [o23x4217,o23x4343,o23x7369,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0174 : Tree := (.leaf [o23x4343,o23x7369,o23x7495,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0175 : Tree := (.leaf [o23x4217,o23x4018,o23x7258,o23x7369])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0176 : Tree := (.split [o23x7205, o23x4082, o23x4155,
    o23x4056, o23x4803, o23x7377, o23x7512, o23x4036,
   o23x4061, o23x7245, o23x4704] q23x10f0Part0172 q23x10f0Part0173 q23x10f0Part0174
    q23x10f0Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0177 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0178 : Tree := (.leaf [o23x7271])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0179 : Tree := (.leaf [o23x4704])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0181 : Tree := (.split [o23x7205, o23x4082, o23x4217,
    o23x4155, o23x7258, o23x3961, o23x4079, o23x7280,
   o23x4036, o23x7211] q23x10f0Part0177 q23x10f0Part0178 q23x10f0Part0179 q23x10f0Part0180)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0182 : Tree := (.split [o23x4178, o23x4695, o23x7175,
   o23x4084, o23x7350, o23x7177, o23x4019, o23x7242, o23x7234, o23x4305, o23x7178, o23x7208,
   o23x3963, o23x4324, o23x7180, o23x7181, o23x7351, o23x4175, o23x7185, o23x4742, o23x7186,
   o23x7220, o23x7352, o23x3978, o23x4904, o23x4280, o23x7747, o23x4359, o23x7330, o23x4248,
   o23x4043, o23x7355, o23x4045, o23x4098, o23x7246, o23x7357, o23x4099, o23x7737, o23x4263,
   o23x7198, o23x7360, o23x7680, o23x4104, o23x7748, o23x7552, o23x4342, o23x7749]
    q23x10f0Part0166 q23x10f0Part0171 q23x10f0Part0176 q23x10f0Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0183 : Tree := (.leaf [o23x4330, o23x4324, o23x4359,
    o23x4043])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0184 : Tree := (.leaf [o23x7312,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0185 : Tree := (.leaf [o23x7312,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0186 : Tree := (.leaf [o23x4330,o23x7312,o23x4043])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0187 : Tree := (.split [o23x4343, o23x7242, o23x4188,
    o23x7178,
   o23x3962, o23x4328, o23x7351, o23x7747, o23x4248, o23x7355, o23x7727, o23x7737, o23x4263,
   o23x4345] q23x10f0Part0183 q23x10f0Part0184 q23x10f0Part0185 q23x10f0Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0188 : Tree := (.leaf [o23x4343, o23x4389, o23x7178,
    o23x7737,
   o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0189 : Tree := (.leaf [o23x4768,o23x7489,o23x4343])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0190 : Tree := (.leaf [o23x4768,o23x4343,o23x4834,o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0191 : Tree := (.leaf [o23x4343,o23x4389,o23x7178])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0192 : Tree := (.split [o23x7256, o23x7312, o23x7502,
    o23x4553, o23x7385, o23x4168, o23x7266, o23x7727,
   o23x7327, o23x7302, o23x4235, o23x4345] q23x10f0Part0188 q23x10f0Part0189 q23x10f0Part0190
    q23x10f0Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0193 : Tree := (.leaf [o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0194 : Tree := (.leaf [o23x4834,o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0195 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0196 : Tree := (.leaf [o23x4389])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0197 : Tree := (.split [o23x7256, o23x4343, o23x7312,
    o23x7242, o23x4188, o23x7178, o23x7502, o23x4324,
   o23x4328, o23x4553, o23x7385, o23x7355, o23x7727, o23x7737, o23x4263] q23x10f0Part0193
    q23x10f0Part0194 q23x10f0Part0195 q23x10f0Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0198 : Tree := (.leaf [o23x7242, o23x7747, o23x7355,
    o23x7737, o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0199 : Tree := (.leaf [o23x7502,o23x4168,o23x7302])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0200 : Tree := (.leaf
    [o23x7242,o23x7502,o23x7737,o23x4263,o23x4345])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0201 : Tree := (.leaf [o23x7355,o23x7737,o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0202 : Tree := (.split [o23x7256, o23x7312, o23x4389,
    o23x7226, o23x7258, o23x7178, o23x4087, o23x7351,
   o23x7727, o23x7198, o23x4235] q23x10f0Part0198 q23x10f0Part0199 q23x10f0Part0200
    q23x10f0Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0203 : Tree := (.split [o23x4178, o23x4217, o23x7175,
    o23x7304, o23x4084, o23x7350, o23x4155, o23x4019,
   o23x7217, o23x4305, o23x7369, o23x4221, o23x3963, o23x7378, o23x7734, o23x7291, o23x4334,
   o23x3967, o23x7181, o23x4223, o23x7281, o23x4331, o23x7395, o23x4338, o23x7232, o23x7382,
   o23x4932, o23x7222, o23x4061, o23x7390, o23x4340, o23x7409, o23x7271, o23x7411, o23x7360,
   o23x7609, o23x7552, o23x4341, o23x4242] q23x10f0Part0187 q23x10f0Part0192 q23x10f0Part0197
    q23x10f0Part0202)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0204 : Tree := (.leaf [o23x7205, o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0205 : Tree := (.leaf [o23x7387,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0206 : Tree := (.leaf [o23x7205,o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0207 : Tree := (.leaf [o23x7205,o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0208 : Tree := (.split [o23x4082, o23x4283, o23x4084,
    o23x4350, o23x4056, o23x4223, o23x4036, o23x7220, o23x7353,
   o23x4043, o23x7245, o23x7703, o23x7708, o23x4104, o23x7749] q23x10f0Part0204 q23x10f0Part0205
    q23x10f0Part0206 q23x10f0Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0212 : Tree := (.leaf [o23x3962])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0213 : Tree := (.split [o23x7387, o23x4217, o23x7481,
    o23x7175, o23x7312, o23x7217, o23x7502, o23x4223,
   o23x7708] q23x10f0Part0209 q23x10f0Part0210 q23x10f0Part0211 q23x10f0Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0214 : Tree := (.leaf [o23x7353, o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0215 : Tree := (.leaf [o23x4223,o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0216 : Tree := (.leaf [o23x4036,o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0217 : Tree := (.leaf [o23x7353,o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0218 : Tree := (.split [o23x7387, o23x4082, o23x7481,
    o23x7175, o23x7502, o23x7378, o23x7703, o23x7708,
   o23x4104] q23x10f0Part0214 q23x10f0Part0215 q23x10f0Part0216 q23x10f0Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0219 : Tree := (.leaf [o23x4082, o23x7208,
   o23x7245, o23x7703])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0220 : Tree := (.leaf [o23x7481,o23x7502,o23x7516])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0221 : Tree := (.leaf [o23x7387,o23x7481])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0222 : Tree := (.leaf [o23x7734])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0223 : Tree := (.split [o23x4217, o23x7175, o23x4084,
    o23x3962, o23x7378, o23x7181, o23x4223, o23x7220,
   o23x7232, o23x7353, o23x4359, o23x4043, o23x7271, o23x4342] q23x10f0Part0219 q23x10f0Part0220
    q23x10f0Part0221 q23x10f0Part0222)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0224 : Tree := (.split [o23x4178, o23x4695, o23x4330,
    o23x4343, o23x7350, o23x4155, o23x4019, o23x7242,
   o23x4182, o23x4188, o23x4305, o23x7369, o23x7178, o23x3963, o23x7291, o23x4324, o23x4334,
   o23x4328, o23x7281, o23x4331, o23x7351, o23x7185, o23x7512, o23x4916, o23x7371, o23x7372,
   o23x7395, o23x4904, o23x7747, o23x4248, o23x7355, o23x4045, o23x4061, o23x4704, o23x7737,
   o23x4263, o23x7198, o23x7391, o23x7552, o23x7375, o23x7750, o23x4923, o23x4345]
    q23x10f0Part0208 q23x10f0Part0213 q23x10f0Part0218 q23x10f0Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0225 : Tree := (.leaf [o23x4079, o23x4324, o23x4027])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0226 : Tree := (.leaf
    [o23x4305,o23x7369,o23x7734,o23x7721,o23x7751])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0227 : Tree := (.leaf [o23x4305,o23x7369,o23x7734,o23x4324])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0228 : Tree := (.leaf [o23x4027,o23x4120,o23x4246,o23x7721])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0229 : Tree := (.split [o23x4178, o23x4361, o23x7176,
   o23x7350, o23x7177, o23x7242, o23x4021, o23x7208, o23x3961, o23x7179, o23x3974, o23x7184]
    q23x10f0Part0225 q23x10f0Part0226 q23x10f0Part0227 q23x10f0Part0228)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0230 : Tree := (.leaf [o23x7176, o23x7350, o23x7177,
    o23x7242, o23x4021, o23x4130, o23x4134])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0231 : Tree := (.leaf
    [o23x7256,o23x4273,o23x7350,o23x4130,o23x4331,o23x4134,o23x4932,o23x7609])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0232 : Tree := (.leaf
    [o23x7256,o23x7304,o23x7350,o23x7177,o23x7242,o23x4331,o23x7747,o23x4340])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0233 : Tree := (.leaf
    [o23x7256,o23x4273,o23x7176,o23x7177,o23x4021,o23x4130,o23x4134,o23x4074,o23x4842])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0234 : Tree := (.split [o23x4178, o23x4389, o23x4305,
    o23x4221, o23x7734, o23x7291, o23x4120, o23x7352,
   o23x7266, o23x7268, o23x7727, o23x7409, o23x4232, o23x7737, o23x7552, o23x4341, o23x4253]
    q23x10f0Part0230 q23x10f0Part0231 q23x10f0Part0232 q23x10f0Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0235 : Tree := (.leaf [o23x4330, o23x7176, o23x7208,
    o23x4803, o23x4324, o23x3974])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0236 : Tree := (.leaf [o23x7304,o23x4221,o23x4803,o23x7727])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0237 : Tree := (.leaf
    [o23x4330,o23x4188,o23x7208,o23x4803,o23x4324,o23x4345])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0238 : Tree := (.leaf
    [o23x7176,o23x7208,o23x4221,o23x3974,o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0239 : Tree := (.split [o23x4178, o23x7350, o23x7177,
    o23x7242, o23x4305, o23x7369, o23x7734, o23x7291,
   o23x4331, o23x7379, o23x7395, o23x7747, o23x4359, o23x7409, o23x7737, o23x7552, o23x4341,
   o23x7375] q23x10f0Part0235 q23x10f0Part0236 q23x10f0Part0237 q23x10f0Part0238)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0240 : Tree := (.leaf [o23x4178, o23x4361, o23x7242,
    o23x3961, o23x7179, o23x4112])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0241 : Tree := (.leaf
    [o23x4178,o23x7256,o23x4389,o23x7734,o23x3964,o23x7552])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0242 : Tree := (.leaf
    [o23x4178,o23x7242,o23x7734,o23x7395,o23x7352,o23x7737,o23x7552])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0243 : Tree := (.leaf
    [o23x4361,o23x4389,o23x3961,o23x7179,o23x3964,o23x7292,o23x7673])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0244 : Tree := (.split [o23x7214, o23x7176, o23x7177,
    o23x4021, o23x4130, o23x7207, o23x7208, o23x4027,
   o23x4120, o23x3974, o23x4134, o23x4246, o23x4074, o23x4232, o23x4101, o23x7293, o23x7202,
   o23x4242] q23x10f0Part0240 q23x10f0Part0241 q23x10f0Part0242 q23x10f0Part0243)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0245 : Tree := (.split [o23x4217, o23x7175, o23x4084,
    o23x4057, o23x4354, o23x7258, o23x7178, o23x4087,
   o23x3962, o23x7277, o23x3967, o23x7181, o23x7280, o23x4223, o23x7281, o23x4207, o23x3971,
   o23x7351, o23x7282, o23x7211, o23x7186, o23x4338, o23x7232, o23x7192, o23x4248, o23x4043,
   o23x7355, o23x4045, o23x7376, o23x7270, o23x3990, o23x7356, o23x4122, o23x4263, o23x7198,
   o23x7271, o23x7411, o23x7360, o23x4251, o23x4342] q23x10f0Part0229 q23x10f0Part0234
    q23x10f0Part0239 q23x10f0Part0244)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0246 : Tree := (.split [o23x3953, o23x4078, o23x4219,
    o23x3956, o23x7337, o23x4124, o23x7297, o23x7218,
   o23x7259, o23x7260, o23x7279, o23x4187, o23x4317, o23x7338, o23x4224, o23x7339, o23x7182,
   o23x7235, o23x4093, o23x7244, o23x7340, o23x3979, o23x7227, o23x7341, o23x7286, o23x3985,
   o23x4307, o23x4308, o23x7342, o23x7343, o23x7287, o23x3993, o23x7197, o23x7273, o23x4050,
   o23x4147, o23x7289, o23x4320, o23x4004, o23x4138, o23x7705, o23x4240, o23x7346, o23x4322,
   o23x7348, o23x4749, o23x7349, o23x7746, o23x4323] q23x10f0Part0182 q23x10f0Part0203
    q23x10f0Part0224 q23x10f0Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0247 : Tree := (.leaf [o23x4073,
   o23x7216, o23x4021])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0248 : Tree := (.leaf [o23x4073, o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0249 : Tree := (.leaf
    [o23x7256,o23x7216,o23x7477,o23x3967,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0250 : Tree := (.leaf
    [o23x7216,o23x7175,o23x7477,o23x3967,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0251 : Tree := (.leaf [o23x4073,o23x4015,o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0252 : Tree := (.split [o23x7277, o23x4877, o23x7415,
    o23x7307, o23x4224, o23x4816, o23x4818, o23x7404,
   o23x4248, o23x7308, o23x4137, o23x4239] q23x10f0Part0248 q23x10f0Part0249 q23x10f0Part0250
    q23x10f0Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0253 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0254 : Tree := (.leaf [o23x7255,o23x4239])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0256 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0257 : Tree := (.split [o23x7216, o23x7175, o23x4715,
    o23x3967, o23x3968, o23x7184, o23x7201, o23x4000,
   o23x7289, o23x7295] q23x10f0Part0253 q23x10f0Part0254 q23x10f0Part0255 q23x10f0Part0256)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0258 : Tree := (.leaf [o23x4073,o23x4015,o23x7216])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0259 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x7177, o23x7234, o23x3963, o23x4212,
   o23x7181, o23x4027, o23x7210, o23x4380, o23x7605, o23x4262, o23x7328, o23x3973, o23x7399,
   o23x4382, o23x7211, o23x4169, o23x7240, o23x4383, o23x7251, o23x4166, o23x7198, o23x7239,
   o23x7591, o23x7400, o23x7331, o23x7546, o23x4008, o23x7410, o23x4013] q23x10f0Part0247
    q23x10f0Part0252 q23x10f0Part0257 q23x10f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0260 : Tree := (.leaf [o23x4361,
   o23x7477, o23x3963, o23x7251, o23x4008])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0261 : Tree := (.leaf
    [o23x7226,o23x4221,o23x4187,o23x4294,o23x4216,o23x7617,o23x7273,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0262 : Tree := (.leaf
    [o23x4361,o23x7290,o23x3967,o23x4187,o23x3974,o23x4008])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0263 : Tree := (.leaf [o23x4361,o23x7477,o23x7412,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0264 : Tree := (.split [o23x7181, o23x7605, o23x4262,
    o23x4382,
   o23x7211, o23x4390, o23x4169, o23x4383, o23x7400, o23x7331, o23x7276] q23x10f0Part0260
    q23x10f0Part0261 q23x10f0Part0262 q23x10f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0265 : Tree := (.leaf [o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0266 : Tree := (.leaf [o23x7263,o23x4563])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0267 : Tree := (.leaf [o23x7263,o23x4169])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0268 : Tree := (.leaf [o23x4514,o23x4216,o23x7532])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0269 : Tree := (.split [o23x7311, o23x7312, o23x7226,
    o23x7209, o23x4221, o23x4187, o23x4294, o23x4120,
   o23x4390, o23x7617, o23x7273, o23x7301, o23x7331, o23x7276, o23x7603] q23x10f0Part0265
    q23x10f0Part0266 q23x10f0Part0267 q23x10f0Part0268)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0270 : Tree := (.leaf [o23x7175, o23x3967, o23x4382])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0271 : Tree := (.leaf
    [o23x7311,o23x7312,o23x3967,o23x7263,o23x7331])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0272 : Tree := (.leaf [o23x7175,o23x7312,o23x3967,o23x7263])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0273 : Tree := (.leaf [o23x4262,o23x4382,o23x4383,o23x7331])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0274 : Tree := (.split [o23x7226, o23x4221, o23x4187,
    o23x4294, o23x4120, o23x4390, o23x4169, o23x7227,
   o23x7617, o23x7273, o23x4146, o23x7301, o23x7276] q23x10f0Part0270 q23x10f0Part0271
    q23x10f0Part0272 q23x10f0Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0275 : Tree := (.leaf [o23x4361, o23x7477, o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0276 : Tree := (.leaf [o23x7477,o23x4187,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0277 : Tree := (.leaf [o23x7477,o23x4187,o23x7273])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0278 : Tree := (.leaf
    [o23x7477,o23x7415,o23x4187,o23x7412,o23x7754,o23x4539])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0279 : Tree := (.split [o23x7209, o23x4221, o23x7181,
    o23x7605, o23x4262, o23x4294, o23x4216, o23x4382,
   o23x4390, o23x7598, o23x4169, o23x7617, o23x7301, o23x7331, o23x7276, o23x7603]
    q23x10f0Part0275 q23x10f0Part0276 q23x10f0Part0277 q23x10f0Part0278)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0280 : Tree := (.split [o23x4268, o23x7256, o23x3953,
    o23x4389, o23x4354, o23x3962, o23x7277, o23x7259,
   o23x4212, o23x7278, o23x7279, o23x4027, o23x7307, o23x4269, o23x4224, o23x7399, o23x7407,
   o23x7565, o23x7404, o23x4254, o23x7192, o23x7609, o23x4050, o23x4137, o23x4300, o23x4200,
   o23x4239, o23x4242, o23x4388, o23x4400] q23x10f0Part0264 q23x10f0Part0269 q23x10f0Part0274
    q23x10f0Part0279)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0281 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0282 : Tree := (.leaf [o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0283 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0284 : Tree := (.leaf [o23x7605,o23x7308])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0285 : Tree := (.split [o23x7216, o23x4361, o23x4156,
    o23x3963,
   o23x7181, o23x4262, o23x7192, o23x7251, o23x7591, o23x4000] q23x10f0Part0281 q23x10f0Part0282
    q23x10f0Part0283 q23x10f0Part0284)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0286 : Tree := (.leaf [o23x7181, o23x3974, o23x7404,
    o23x7591])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0287 : Tree := (.leaf [o23x7404,o23x7617,o23x7609,o23x7301])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0288 : Tree := (.leaf [o23x4124,o23x7181,o23x7281])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0289 : Tree := (.leaf [o23x3974,o23x7404,o23x7609])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0290 : Tree := (.split [o23x7256, o23x4389, o23x4156,
    o23x7277, o23x7259, o23x4212, o23x7307, o23x4187,
   o23x4269, o23x4382, o23x4254, o23x7227, o23x7192, o23x4050, o23x7276, o23x7417]
    q23x10f0Part0286 q23x10f0Part0287 q23x10f0Part0288 q23x10f0Part0289)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0291 : Tree := (.leaf [o23x7216, o23x4021, o23x4269,
    o23x4000])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0292 : Tree := (.leaf [o23x7256,o23x4269,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0293 : Tree := (.leaf [o23x4021,o23x7337,o23x4246,o23x4000])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0294 : Tree := (.leaf [o23x7256,o23x4269,o23x4254,o23x4000])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0295 : Tree := (.split [o23x4361, o23x4389, o23x3956,
    o23x4124, o23x4156, o23x7181, o23x4187, o23x7281,
   o23x4262, o23x3974, o23x4382, o23x7192, o23x7591, o23x4050, o23x4251, o23x7729]
    q23x10f0Part0291 q23x10f0Part0292 q23x10f0Part0293 q23x10f0Part0294)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0296 : Tree := (.leaf [o23x7216,
   o23x4156, o23x3963, o23x7605, o23x7251])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0297 : Tree := (.leaf [o23x7256,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0298 : Tree := (.leaf [o23x7256,o23x4156,o23x4187])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0299 : Tree := (.leaf [o23x7256,o23x7605,o23x4390,o23x7619])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0300 : Tree := (.split [o23x4361, o23x4389, o23x4212,
    o23x7181, o23x7307, o23x4269, o23x3974, o23x4382,
   o23x7404, o23x4254, o23x4383, o23x7192, o23x7591, o23x4050, o23x7331] q23x10f0Part0296
    q23x10f0Part0297 q23x10f0Part0298 q23x10f0Part0299)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0301 : Tree := (.split [o23x4268, o23x3953, o23x7175,
    o23x7290, o23x4354, o23x3962, o23x3967, o23x7278,
   o23x7279, o23x3968, o23x4027, o23x7210, o23x4144, o23x7399, o23x4120, o23x7211, o23x4245,
   o23x4818, o23x4169, o23x4248, o23x7198, o23x7723, o23x7411, o23x3999, o23x7400, o23x4137,
   o23x7416, o23x4239, o23x4242, o23x4400] q23x10f0Part0285 q23x10f0Part0290 q23x10f0Part0295
    q23x10f0Part0300)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0302 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0303 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0304 : Tree := (.leaf [o23x4221,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0305 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0306 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0307 : Tree := (.split [o23x7256, o23x7415, o23x4411,
    o23x7412, o23x7413, o23x7192, o23x4300, o23x4539,
   o23x7613] q23x10f0Part0303 q23x10f0Part0304 q23x10f0Part0305 q23x10f0Part0306)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0308 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0309 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0310 : Tree := (.leaf [o23x3995])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0311 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0312 : Tree := (.split [o23x4015,o23x7256,o23x7591,o23x4300]
    q23x10f0Part0308 q23x10f0Part0309 q23x10f0Part0310 q23x10f0Part0311)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0313 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0314 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x7477, o23x7234, o23x7209, o23x3962, o23x7277,
   o23x4877, o23x4212, o23x7278, o23x7181, o23x4027, o23x7307, o23x4224, o23x7605, o23x4262,
   o23x7399, o23x4216, o23x4382, o23x4390, o23x7419, o23x4818, o23x4169, o23x4254, o23x7619,
   o23x7308, o23x7600, o23x7331, o23x4239] q23x10f0Part0302 q23x10f0Part0307 q23x10f0Part0312
    q23x10f0Part0313)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0315 : Tree := (.split [o23x7215, o23x7214, o23x7230,
    o23x4084, o23x7176, o23x4057, o23x7225, o23x7207,
   o23x7218, o23x7241, o23x3964, o23x7260, o23x7280, o23x4112, o23x7396, o23x4033, o23x7183,
   o23x4134, o23x7220, o23x3977, o23x7673, o23x7187, o23x4364, o23x4074, o23x7731, o23x7268,
   o23x4043, o23x7222, o23x7269, o23x7250, o23x4369, o23x4370, o23x7228, o23x7271, o23x4371,
   o23x4101, o23x7294, o23x7200, o23x7202, o23x7752, o23x7397, o23x7753, o23x4375, o23x4253,
   o23x7686] q23x10f0Part0259 q23x10f0Part0280 q23x10f0Part0301 q23x10f0Part0314)
/-- Generated certificate helper. -/
noncomputable def q23x10f0Part0316 : Tree := (.split [] q23x10f0Part0076
    q23x10f0Part0161 q23x10f0Part0246 q23x10f0Part0315)

/-- Generated certificate tree. -/
noncomputable def q23x10f0 : Tree := q23x10f0Part0316
theorem okq23x10f0 : (covered 23 dirs23 (5, 2, 5) (1, 0, 0) (0, 1, 1) q23x10f0 |||
  (sunMask% [
      "2z253/2102z128/2000000304z340/401100008z112/80000000004000085z29/200000a020001",
      "z137/1z131/8z28/2100100004z16/208z12/2z12/6905cz11/100400110000020800000000028",
      "z13/1z86/30002000002100400a1z18/2000000010000az29/1z19/104002z118/2z11/az120/4",
      "04400100008z12/400000840000008z354/8z16/4z24/8z16/4z25/8z194/8z40/2z68/2z109/4",
      "z144/40300018z104/c8000120000301000000021220008z17/10000000008z12/809800026z34",
      "/6000000002z37/31a00408000ez13/5001003004z24/20110000000022z31/8z38/48z15/4z11",
      "2/b002060100b04z15/3008002010040080000000050088z18/22z31/8z13/244000000004z13/",
      "2020400002302000000008z90/4z68/420400000000408z21/2z48/20100002z71/406140002z1",
      "4/800000001080800000004z232/4100008z126/308004000048z10/4z603/40040082z35/8000",
      "400801z27/2z31/82400001z27/2z35/5604z26/800000000010002808001z42/4000068820000",
      "000140128080010100002z12/2z36/2z29/242z22/4020001002100000048z24/2042z14/84z27",
      "/4z160/24z32/21z10/4z53/88000000001000020800041000000004z74/8052000048z36/2400",
      "0008z110/4z45/2z65/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
