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


/-- Subdivision tree `q23x10f5` for the tripleq23x10face5 case. -/
noncomputable def q23x10f5_part_0000 : Tree := (.leaf [o23x4082, o23x7242, o23x7291,
    o23x4904, o23x7521, o23x7737,
    o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0001 : Tree := (.leaf [o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0003 : Tree := (.leaf [o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0004 : Tree := (.leaf [o23x7521])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0005 : Tree := (.split
    [o23x4330,o23x7242,o23x7291,o23x4904,o23x7737,o23x4104] q23x10f5_part_0001 q23x10f5_part_0002
    q23x10f5_part_0003 q23x10f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0006 : Tree := (.leaf [o23x7291,o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0007 : Tree := (.leaf [o23x7291,o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0009 : Tree := (.leaf [o23x7291,o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0010 : Tree := (.split [o23x4082,o23x7501]
    q23x10f5_part_0006 q23x10f5_part_0007 q23x10f5_part_0008 q23x10f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0011 : Tree := (.leaf [o23x7501,o23x7291,o23x4930,o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0012 : Tree := (.split [o23x7387, o23x4178, o23x4695,
    o23x7481, o23x7304,
    o23x4019, o23x4219, o23x3956, o23x4182, o23x7323, o23x4188, o23x4156, o23x4328, o23x4924,
    o23x7182, o23x7566, o23x7352, o23x7516, o23x7382, o23x4932, o23x7703, o23x7708, o23x7273,
    o23x4147, o23x7807] q23x10f5_part_0000 q23x10f5_part_0005 q23x10f5_part_0010 q23x10f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0013 : Tree := (.leaf [o23x4330,
   o23x4223])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0014 : Tree := (.leaf [o23x7256,o23x4223,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0015 : Tree := (.leaf [o23x4930,o23x4904,o23x7516,o23x7737])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0016 : Tree := (.leaf [o23x7256])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0017 : Tree := (.split [o23x7387, o23x4217, o23x7481,
    o23x4084, o23x7242, o23x4188] q23x10f5_part_0013 q23x10f5_part_0014 q23x10f5_part_0015
    q23x10f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0018 : Tree := (.leaf [o23x4223, o23x7703,
   o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0019 : Tree := (.leaf [o23x4223,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0020 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0021 : Tree := (.leaf [o23x7387,o23x4287,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0022 : Tree := (.split [o23x4217, o23x7256, o23x7489,
    o23x7481, o23x7266, o23x7286] q23x10f5_part_0018 q23x10f5_part_0019 q23x10f5_part_0020
    q23x10f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0023 : Tree := (.leaf [o23x7516])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0025 : Tree := (.leaf [o23x7516])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0026 : Tree := (.leaf [o23x7516])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0027 : Tree := (.split
    [o23x7387,o23x7501,o23x7481,o23x4182,o23x4188,o23x4930] q23x10f5_part_0023 q23x10f5_part_0024
    q23x10f5_part_0025 q23x10f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0028 : Tree := (.leaf [o23x7256, o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0029 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0030 : Tree := (.leaf [o23x7501,o23x4182])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0031 : Tree := (.leaf [o23x7256,o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0032 : Tree := (.split [o23x7387, o23x4217, o23x7481,
    o23x4269, o23x4410, o23x7266, o23x4452, o23x4493] q23x10f5_part_0028 q23x10f5_part_0029
    q23x10f5_part_0030 q23x10f5_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0033 : Tree := (.split [o23x4178, o23x4695, o23x7304,
    o23x4078, o23x4019, o23x4219, o23x7217, o23x3956,
   o23x7226, o23x7734, o23x7291, o23x4924, o23x4224, o23x7182, o23x4331, o23x7352, o23x4834,
   o23x4932, o23x3985, o23x7376, o23x4307, o23x4266, o23x7409, o23x7327, o23x3993, o23x7199,
   o23x7273, o23x7609, o23x4104, o23x4147, o23x7302, o23x7807, o23x7752, o23x4927, o23x7685]
    q23x10f5_part_0017 q23x10f5_part_0022 q23x10f5_part_0027 q23x10f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0035 : Tree := (.leaf [o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0038 : Tree := (.split [o23x7701] q23x10f5_part_0034
    q23x10f5_part_0035 q23x10f5_part_0036 q23x10f5_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0039 : Tree := (.leaf [o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0040 : Tree := (.leaf [o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0041 : Tree := (.leaf [o23x7701])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0042 : Tree := (.leaf [o23x7291])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0043 : Tree := (.split [o23x4104] q23x10f5_part_0039
    q23x10f5_part_0040 q23x10f5_part_0041 q23x10f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0046 : Tree := (.leaf [o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0047 : Tree := (.leaf [o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0048 : Tree := (.split [o23x7701] q23x10f5_part_0044
    q23x10f5_part_0045 q23x10f5_part_0046 q23x10f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0049 : Tree := (.leaf [o23x7701,o23x7488])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0050 : Tree := (.split [o23x7387, o23x4178, o23x4082,
    o23x4695, o23x7501, o23x4710, o23x4019, o23x4095,
   o23x7333, o23x4147, o23x7807] q23x10f5_part_0038 q23x10f5_part_0043 q23x10f5_part_0048
    q23x10f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0051 : Tree := (.leaf [o23x4182, o23x4156])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0052 : Tree := (.leaf [o23x4182,o23x4156])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0053 : Tree := (.leaf [o23x4182,o23x4156])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0054 : Tree := (.leaf [o23x7808,o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0055 : Tree := (.split [o23x4178, o23x4695, o23x4219,
    o23x3956, o23x7291,
   o23x7182, o23x3977, o23x7516, o23x4147] q23x10f5_part_0051 q23x10f5_part_0052 q23x10f5_part_0053
    q23x10f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0056 : Tree := (.leaf [o23x7182, o23x7516])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0057 : Tree := (.leaf [o23x7256,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0058 : Tree := (.leaf [o23x4427,o23x7516,o23x7808])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0059 : Tree := (.leaf [o23x4403,o23x4427])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0060 : Tree := (.split [o23x4178, o23x4695, o23x4219,
    o23x3956, o23x7291, o23x3977, o23x7685, o23x7417] q23x10f5_part_0056 q23x10f5_part_0057
    q23x10f5_part_0058 q23x10f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0061 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0062 : Tree := (.leaf [o23x4219])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0063 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0065 : Tree := (.split [o23x4178, o23x4695, o23x4182,
    o23x4472, o23x4427, o23x7561, o23x7182, o23x7808] q23x10f5_part_0061 q23x10f5_part_0062
    q23x10f5_part_0063 q23x10f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0066 : Tree := (.leaf [o23x4695, o23x4398, o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0067 : Tree := (.leaf [o23x4403,o23x7417])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0068 : Tree := (.leaf [o23x4182])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0069 : Tree := (.leaf [o23x4547,o23x7510])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0070 : Tree := (.split [o23x4178, o23x4305, o23x4472,
    o23x4427, o23x7561, o23x4556, o23x7514, o23x7352,
   o23x7808] q23x10f5_part_0066 q23x10f5_part_0067 q23x10f5_part_0068 q23x10f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0071 : Tree := (.split [o23x7387, o23x7501, o23x7481,
    o23x7304, o23x4350, o23x4503, o23x4468, o23x7490,
   o23x7278, o23x4477, o23x4030, o23x4095, o23x7324, o23x4752, o23x7394, o23x4834, o23x4932,
   o23x4960, o23x7703, o23x4452, o23x4493, o23x3999, o23x7609, o23x4104, o23x7807, o23x4694,
   o23x4927, o23x7554, o23x7692] q23x10f5_part_0055 q23x10f5_part_0060 q23x10f5_part_0065
    q23x10f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0072 : Tree := (.split [o23x4768, o23x4184, o23x4283,
    o23x4343, o23x4081, o23x4155, o23x7312,
    o23x7369, o23x7297, o23x7502, o23x7378, o23x4334, o23x3967, o23x7550, o23x4346, o23x7368,
    o23x7379, o23x4553, o23x7512, o23x4916, o23x7388, o23x7322, o23x7385, o23x4168, o23x7395,
    o23x4246, o23x4918, o23x7380, o23x7381, o23x7264, o23x4920, o23x7267, o23x4061, o23x7523,
    o23x7575, o23x7682, o23x4529, o23x4922, o23x7391, o23x4341, o23x7326, o23x4242, o23x4923,
    o23x4759, o23x4345, o23x4760] q23x10f5_part_0012 q23x10f5_part_0033 q23x10f5_part_0050
    q23x10f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0074 : Tree := (.leaf [o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0076 : Tree := (.leaf [o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0077 : Tree := (.split [o23x4178, o23x4019, o23x4187,
    o23x4223, o23x7235, o23x4331, o23x7286, o23x3985, o23x4307,
   o23x7411, o23x4147, o23x4341, o23x4345] q23x10f5_part_0073 q23x10f5_part_0074 q23x10f5_part_0075
    q23x10f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0078 : Tree := (.leaf [o23x4178, o23x7235])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0079 : Tree := (.leaf [o23x3979,o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0080 : Tree := (.leaf [o23x4184,o23x3979,o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0081 : Tree := (.leaf [o23x7601])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0082 : Tree := (.split [o23x4285, o23x4286, o23x4877,
    o23x4187, o23x4191, o23x7210, o23x4331, o23x4101,
   o23x7397] q23x10f5_part_0078 q23x10f5_part_0079 q23x10f5_part_0080 q23x10f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0083 : Tree := (.leaf [o23x7387, o23x4178, o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0084 : Tree := (.leaf [o23x7411,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0085 : Tree := (.leaf [o23x7387,o23x4178])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0086 : Tree := (.leaf [o23x7387,o23x7481,o23x7411])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0087 : Tree := (.split [o23x4184, o23x4019, o23x7368,
    o23x4269, o23x4331, o23x3979, o23x4493, o23x7601,
   o23x4147, o23x4732, o23x4341, o23x4345] q23x10f5_part_0083 q23x10f5_part_0084 q23x10f5_part_0085
    q23x10f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0088 : Tree := (.leaf [o23x4285, o23x4184,
   o23x4286, o23x4191, o23x4331, o23x7812, o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0089 : Tree := (.leaf
    [o23x4285,o23x4286,o23x4130,o23x4191,o23x4331,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0090 : Tree := (.leaf [o23x4184,o23x4548,o23x4331])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0091 : Tree := (.leaf [o23x4285,o23x4286,o23x4548,o23x4191])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0092 : Tree := (.split [o23x7311, o23x4187, o23x4269,
    o23x4223, o23x7779, o23x7612, o23x7811, o23x7793,
   o23x4493, o23x7411, o23x4101, o23x7601, o23x4732, o23x4345] q23x10f5_part_0088 q23x10f5_part_0089
    q23x10f5_part_0090 q23x10f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0093 : Tree := (.split [o23x4217, o23x7256, o23x4768,
    o23x7175, o23x4078, o23x7312, o23x4219, o23x7217,
   o23x4221, o23x7277, o23x7378, o23x7260, o23x3967, o23x7742, o23x7278, o23x7550, o23x4410,
   o23x7219, o23x4224, o23x7262, o23x3973, o23x4192, o23x7379, o23x7385, o23x7188, o23x7684,
   o23x7265, o23x7266, o23x7810, o23x7720, o23x7305, o23x7376, o23x7523, o23x7409, o23x7570,
   o23x7252, o23x4146, o23x7391, o23x7752, o23x7326, o23x4242, o23x4760, o23x7686]
    q23x10f5_part_0077 q23x10f5_part_0082 q23x10f5_part_0087 q23x10f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0094 : Tree := (.leaf [o23x7398, o23x4331, o23x4701])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0095 : Tree := (.leaf
    [o23x4130,o23x7398,o23x4331,o23x7617,o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0096 : Tree := (.leaf [o23x4768,o23x4130,o23x4331])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0097 : Tree := (.leaf [o23x4130,o23x7398,o23x7617])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0098 : Tree := (.split [o23x4078, o23x4327,
   o23x7260, o23x3967, o23x7742, o23x7244, o23x4370, o23x4852, o23x4050, o23x7391]
    q23x10f5_part_0094 q23x10f5_part_0095 q23x10f5_part_0096 q23x10f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0099 : Tree := (.leaf [o23x4078, o23x7742, o23x7300,
    o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0100 : Tree := (.leaf [o23x4547,o23x7300,o23x4412])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0101 : Tree := (.leaf [o23x4547,o23x7300,o23x4412])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0102 : Tree := (.leaf [o23x4547,o23x7300,o23x4412])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0103 : Tree := (.split [o23x4130, o23x7260, o23x3967,
    o23x7398, o23x4686, o23x4370, o23x7617, o23x4852,
   o23x4050, o23x4563] q23x10f5_part_0099 q23x10f5_part_0100 q23x10f5_part_0101 q23x10f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0104 : Tree := (.leaf [o23x4768, o23x4078, o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0105 : Tree := (.leaf [o23x4547,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0106 : Tree := (.leaf [o23x4547,o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0107 : Tree := (.leaf [o23x4547,o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0108 : Tree := (.split [o23x4327, o23x4468, o23x4130,
    o23x7260, o23x3967, o23x7742, o23x4878, o23x4852,
   o23x7391] q23x10f5_part_0104 q23x10f5_part_0105 q23x10f5_part_0106 q23x10f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0109 : Tree := (.leaf [o23x7260])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0110 : Tree := (.leaf [o23x7470,o23x7260,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0111 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0112 : Tree := (.leaf [o23x7470,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0113 : Tree := (.split [o23x4547, o23x7398, o23x7385,
    o23x4412, o23x4686, o23x7617, o23x4050, o23x4563] q23x10f5_part_0109 q23x10f5_part_0110
    q23x10f5_part_0111 q23x10f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0114 : Tree := (.split [o23x4217, o23x7256, o23x4285,
    o23x4286, o23x7175, o23x7311, o23x7312, o23x4219,
   o23x7217, o23x4221, o23x7277, o23x4877, o23x7259, o23x7279, o23x7550, o23x4187, o23x4191,
   o23x7219, o23x4430, o23x7745, o23x7262, o23x3973, o23x4192, o23x4120, o23x7316, o23x4254,
   o23x7188, o23x7381, o23x4945, o23x4074, o23x7266, o23x4228, o23x7305, o23x7376, o23x7793,
   o23x7505, o23x4146, o23x7601, o23x4138, o23x7346, o23x4242] q23x10f5_part_0098 q23x10f5_part_0103
    q23x10f5_part_0108 q23x10f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0115 : Tree := (.leaf [o23x4078, o23x7217, o23x3956,
   o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0116 : Tree := (.leaf [o23x4078,o23x7217,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0117 : Tree := (.leaf [o23x4427,o23x4935])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0118 : Tree := (.leaf [o23x4548,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0119 : Tree := (.split [o23x7387, o23x7215,
   o23x7481, o23x4350, o23x4081, o23x4503, o23x4155, o23x4219, o23x7550, o23x4030, o23x7265,
   o23x7266, o23x7812, o23x3999, o23x7601, o23x4732] q23x10f5_part_0115 q23x10f5_part_0116
    q23x10f5_part_0117 q23x10f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0120 : Tree := (.leaf [o23x7387, o23x4350, o23x4078,
    o23x7217])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0121 : Tree := (.leaf [o23x4285,o23x4286,o23x4078,o23x7217])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0122 : Tree := (.leaf [o23x7387,o23x4350,o23x4472])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0123 : Tree := (.leaf [o23x7387,o23x4350,o23x4472,o23x4877])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0124 : Tree := (.split [o23x4547, o23x7215, o23x4548,
    o23x4219, o23x7277, o23x3967, o23x7742, o23x7278,
   o23x7550, o23x7262, o23x4650, o23x7265, o23x7266, o23x7612, o23x7812, o23x4830, o23x3999,
   o23x4146, o23x4399] q23x10f5_part_0120 q23x10f5_part_0121 q23x10f5_part_0122 q23x10f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0125 : Tree := (.leaf [o23x4155,
   o23x4931, o23x4952])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0126 : Tree := (.leaf [o23x7215,o23x7266])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0127 : Tree := (.leaf
    [o23x4514,o23x4155,o23x7510,o23x4931,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0128 : Tree := (.leaf [o23x4514,o23x7510,o23x4931,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0129 : Tree := (.split [o23x7387, o23x4547, o23x4178,
    o23x4548, o23x4350, o23x4081, o23x4503, o23x4427,
   o23x4924, o23x4556, o23x4959, o23x4935, o23x3999, o23x7601, o23x4104] q23x10f5_part_0125
    q23x10f5_part_0126 q23x10f5_part_0127 q23x10f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0130 : Tree := (.leaf [o23x7215, o23x4081, o23x4503,
    o23x7812, o23x3999])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0131 : Tree := (.leaf
    [o23x7215,o23x7470,o23x7277,o23x7765,o23x7812,o23x3999])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0132 : Tree := (.leaf [o23x4178,o23x7215,o23x7812])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0133 : Tree := (.leaf [o23x4178,o23x7215,o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0134 : Tree := (.split [o23x7387, o23x4547, o23x4548,
    o23x4350, o23x7474, o23x4219, o23x4472, o23x7510,
   o23x4650, o23x4556, o23x7643, o23x4959, o23x7265, o23x7266, o23x4935, o23x4830, o23x4146]
    q23x10f5_part_0130 q23x10f5_part_0131 q23x10f5_part_0132 q23x10f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0135 : Tree := (.split [o23x4403, o23x4768, o23x7175,
    o23x7473, o23x7312, o23x4327, o23x4468, o23x7369,
   o23x7608, o23x4334, o23x7368, o23x4269, o23x4133, o23x4477, o23x7379, o23x4824, o23x4917,
   o23x4868, o23x7385, o23x7316, o23x7395, o23x4918, o23x7779, o23x4557, o23x4960, o23x7305,
   o23x7376, o23x7767, o23x7811, o23x4493, o23x7813, o23x7505, o23x4398, o23x4852, o23x7391,
   o23x4326, o23x7326, o23x4927, o23x4242, o23x7488, o23x4345] q23x10f5_part_0119 q23x10f5_part_0124
    q23x10f5_part_0129 q23x10f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0136 : Tree := (.leaf [o23x7217, o23x7812])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0137 : Tree := (.leaf [o23x7470,o23x7217,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0138 : Tree := (.leaf [o23x7470,o23x7217,o23x7812])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0139 : Tree := (.leaf [o23x7470,o23x4411,o23x4846])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0140 : Tree := (.split [o23x4768, o23x7175, o23x4548,
    o23x7473, o23x4327, o23x4192, o23x4120,
   o23x3999, o23x4242] q23x10f5_part_0136 q23x10f5_part_0137 q23x10f5_part_0138 q23x10f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0141 : Tree := (.leaf [o23x4768, o23x7175, o23x7188])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0142 : Tree := (.leaf [o23x7259,o23x4579,o23x7188,o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0143 : Tree := (.leaf [o23x4768,o23x4548,o23x7473,o23x7643])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0144 : Tree := (.leaf [o23x4548,o23x7473,o23x4686])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0145 : Tree := (.split [o23x7470, o23x4389, o23x4221,
    o23x4411, o23x7329, o23x4192, o23x4120, o23x7659,
   o23x4846, o23x7301] q23x10f5_part_0141 q23x10f5_part_0142 q23x10f5_part_0143 q23x10f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0146 : Tree := (.leaf [o23x7175, o23x4120])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0147 : Tree := (.leaf [o23x4411,o23x4120])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0148 : Tree := (.leaf [o23x4120,o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0149 : Tree := (.leaf [o23x4411,o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0150 : Tree := (.split [o23x4768, o23x7470, o23x4548,
    o23x7473, o23x4350, o23x7643, o23x7765, o23x4846] q23x10f5_part_0146 q23x10f5_part_0147
    q23x10f5_part_0148 q23x10f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0153 : Tree := (.leaf [o23x7503])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0155 : Tree := (.split [o23x4768, o23x7470, o23x4548,
    o23x7473, o23x4579, o23x4411, o23x7643, o23x7659,
   o23x4846] q23x10f5_part_0151 q23x10f5_part_0152 q23x10f5_part_0153 q23x10f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0156 : Tree := (.split [o23x4547, o23x7215, o23x4285,
    o23x4286, o23x7311, o23x7474, o23x4219, o23x4468,
   o23x7608, o23x4877, o23x4334, o23x7279, o23x4223, o23x7219, o23x7653, o23x4430, o23x7262,
   o23x4650, o23x4878, o23x7385, o23x7316, o23x4412, o23x4254, o23x4557, o23x7354, o23x7265,
   o23x7266, o23x4228, o23x4873, o23x4830, o23x7505, o23x4146, o23x4852, o23x4137, o23x7657,
   o23x4563] q23x10f5_part_0140 q23x10f5_part_0145 q23x10f5_part_0150 q23x10f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0157 : Tree := (.split [o23x7489, o23x7499, o23x4273,
    o23x4287, o23x7323, o23x7226, o23x4305, o23x7258,
   o23x7314, o23x4151, o23x7502, o23x4407, o23x7734, o23x7291, o23x7414, o23x7281, o23x7261,
   o23x4553, o23x7282, o23x7512, o23x7322, o23x7263, o23x7693, o23x7688, o23x7515, o23x4834,
   o23x4932, o23x4859, o23x7374, o23x7325, o23x4934, o23x4256, o23x7318, o23x4290, o23x7319,
   o23x4266, o23x7327, o23x7320, o23x4922, o23x7293, o23x7609, o23x7694, o23x7302, o23x4180,
   o23x7739, o23x7744, o23x7579, o23x7809, o23x7735, o23x4843, o23x7740, o23x7392, o23x7363]
    q23x10f5_part_0093 q23x10f5_part_0114 q23x10f5_part_0135 q23x10f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0158 : Tree := (.leaf [o23x4695, o23x4019, o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0159 : Tree := (.leaf [o23x4695,o23x4019,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0160 : Tree := (.leaf [o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0161 : Tree := (.leaf [o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0162 : Tree := (.leaf [o23x7448])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0163 : Tree := (.leaf [o23x4878])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0164 : Tree := (.split [o23x4695] q23x10f5_part_0160
    q23x10f5_part_0161 q23x10f5_part_0162 q23x10f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0165 : Tree := (.leaf [o23x4695,o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0166 : Tree := (.leaf [o23x4695,o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0167 : Tree := (.leaf [o23x4695])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0168 : Tree := (.leaf [o23x4019,o23x4581])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0169 : Tree := (.split [o23x4878] q23x10f5_part_0165
    q23x10f5_part_0166 q23x10f5_part_0167 q23x10f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0170 : Tree := (.split [o23x7387, o23x4082, o23x4768,
    o23x7501, o23x4283,
   o23x4343, o23x7508, o23x4124, o23x7428, o23x7550, o23x7368, o23x4536, o23x4095, o23x7388,
   o23x7372, o23x7703] q23x10f5_part_0158 q23x10f5_part_0159 q23x10f5_part_0164 q23x10f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0171 : Tree := (.leaf [o23x4082, o23x4695])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0172 : Tree := (.leaf [o23x4695,o23x4932])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0173 : Tree := (.leaf [o23x4082,o23x4695])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0174 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0175 : Tree := (.split [o23x4283, o23x7508,
   o23x4019, o23x4095, o23x7372, o23x7324, o23x4242, o23x4595] q23x10f5_part_0171 q23x10f5_part_0172
    q23x10f5_part_0173 q23x10f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0176 : Tree := (.leaf [o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0177 : Tree := (.leaf [o23x4547,o23x4104])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0178 : Tree := (.leaf [o23x4330])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0179 : Tree := (.leaf [o23x4547,o23x4146])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0180 : Tree := (.split
    [o23x4283,o23x7510,o23x7608,o23x7491,o23x7324,o23x4932,o23x4242] q23x10f5_part_0176
    q23x10f5_part_0177 q23x10f5_part_0178 q23x10f5_part_0179)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0181 : Tree := (.leaf [o23x4019,o23x4457])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0182 : Tree := (.leaf [o23x7608])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0183 : Tree := (.leaf [o23x7608,o23x4457])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0184 : Tree := (.leaf [o23x7608,o23x4457])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0185 : Tree := (.split
    [o23x4082,o23x7508,o23x7510,o23x7372,o23x7380] q23x10f5_part_0181 q23x10f5_part_0182
    q23x10f5_part_0183 q23x10f5_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0186 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0187 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0188 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0189 : Tree := (.leaf [o23x4547])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0190 : Tree := (.split
    [o23x4330,o23x7508,o23x7510,o23x7608,o23x4334,o23x4133,o23x7534] q23x10f5_part_0186
    q23x10f5_part_0187 q23x10f5_part_0188 q23x10f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0191 : Tree := (.split [o23x7387, o23x4768, o23x7501,
    o23x7473, o23x4350, o23x4081, o23x7312, o23x4124,
   o23x4468, o23x4472, o23x7368, o23x4553, o23x7512, o23x7513, o23x7388, o23x4878, o23x7395,
   o23x4959, o23x4834, o23x7703, o23x7690, o23x7347, o23x4461] q23x10f5_part_0175 q23x10f5_part_0180
    q23x10f5_part_0185 q23x10f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0194 : Tree := (.leaf [o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0195 : Tree := (.leaf [o23x7475])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0196 : Tree := (.split [o23x7387, o23x4124, o23x4728]
    q23x10f5_part_0192 q23x10f5_part_0193 q23x10f5_part_0194 q23x10f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0197 : Tree := (.leaf [o23x7368])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0198 : Tree := (.leaf [o23x7368])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0199 : Tree := (.leaf [o23x7475,o23x4728])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0200 : Tree := (.leaf [o23x7475,o23x4728])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0201 : Tree := (.split [o23x7387,o23x4124]
    q23x10f5_part_0197 q23x10f5_part_0198 q23x10f5_part_0199 q23x10f5_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0202 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0206 : Tree := (.split [o23x4124,o23x7464,o23x7475,o23x7582]
    q23x10f5_part_0202 q23x10f5_part_0203 q23x10f5_part_0204 q23x10f5_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0208 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0210 : Tree := (.leaf [o23x7387])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0211 : Tree := (.split [o23x4124,o23x7464,o23x7475,o23x7582]
    q23x10f5_part_0207 q23x10f5_part_0208 q23x10f5_part_0209 q23x10f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0212 : Tree := (.split [o23x4082, o23x4768, o23x7501,
    o23x4580, o23x4548, o23x7473, o23x7508, o23x4155,
   o23x7242, o23x4419, o23x4422, o23x7297, o23x7502, o23x4472, o23x7428, o23x4026, o23x7483,
   o23x4581, o23x4903, o23x7455, o23x4536, o23x7372, o23x7643, o23x7522, o23x4487, o23x4457,
   o23x7361, o23x7771, o23x7443, o23x4595] q23x10f5_part_0196 q23x10f5_part_0201 q23x10f5_part_0206
    q23x10f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0213 : Tree := (.leaf [o23x4082, o23x4768, o23x7501,
   o23x4124, o23x7368])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0214 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0215 : Tree := (.leaf [o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0216 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0217 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0218 : Tree := (.split
    [o23x4547,o23x7501,o23x4514,o23x7312,o23x4124,o23x4862,o23x7301] q23x10f5_part_0214
    q23x10f5_part_0215 q23x10f5_part_0216 q23x10f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0219 : Tree := (.leaf [o23x4124])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0220 : Tree := (.leaf [o23x4124])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0221 : Tree := (.leaf [o23x4124])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0222 : Tree := (.leaf [o23x4124])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0223 : Tree := (.split [o23x4082,o23x4768,o23x7501,o23x7464]
    q23x10f5_part_0219 q23x10f5_part_0220 q23x10f5_part_0221 q23x10f5_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0224 : Tree := (.leaf [o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0226 : Tree := (.leaf [o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0227 : Tree := (.leaf [o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0228 : Tree := (.split
    [o23x4547,o23x4082,o23x4580,o23x4514,o23x7312] q23x10f5_part_0224 q23x10f5_part_0225
    q23x10f5_part_0226 q23x10f5_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0229 : Tree := (.split [o23x7387, o23x4330, o23x4548,
    o23x7473, o23x7508, o23x4472, o23x7510, o23x7428,
   o23x4334, o23x4185, o23x7455, o23x7512, o23x7513, o23x7475, o23x7643, o23x4878, o23x7627,
   o23x7534, o23x4959, o23x7517, o23x7703, o23x7479, o23x4457, o23x7476, o23x4779, o23x7579,
   o23x7690, o23x7795, o23x7771, o23x4592, o23x4345] q23x10f5_part_0213 q23x10f5_part_0218
    q23x10f5_part_0223 q23x10f5_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0230 : Tree := (.split [o23x4178, o23x7489, o23x7499,
    o23x4710, o23x4273, o23x4503, o23x4182, o23x4327,
   o23x4336, o23x4188, o23x4851, o23x7378, o23x7490, o23x4427, o23x4324, o23x4328, o23x4930,
   o23x4962, o23x7511, o23x7561, o23x7379, o23x4175, o23x4916, o23x4556, o23x7691, o23x7551,
   o23x7514, o23x7697, o23x7778, o23x4280, o23x7688, o23x7516, o23x7808, o23x4660, o23x7814,
   o23x7325, o23x4934, o23x7576, o23x7699, o23x4935, o23x4922, o23x7384, o23x4498, o23x7807,
   o23x4927, o23x7488, o23x4465] q23x10f5_part_0170 q23x10f5_part_0191 q23x10f5_part_0212
    q23x10f5_part_0229)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0231 : Tree := (.leaf [o23x7175, o23x7324, o23x4931,
    o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0232 : Tree := (.leaf [o23x4283,o23x7324,o23x4931,o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0233 : Tree := (.leaf [o23x4182,o23x4188,o23x7324,o23x4242])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0234 : Tree := (.leaf [o23x4841,o23x4398])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0235 : Tree := (.split [o23x4081,
   o23x7312, o23x4287, o23x7502, o23x7511, o23x7379, o23x7513, o23x4917, o23x4918, o23x7808,
   o23x7347, o23x4462] q23x10f5_part_0231 q23x10f5_part_0232 q23x10f5_part_0233 q23x10f5_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0236 : Tree := (.leaf [o23x4283, o23x4081, o23x7379])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0237 : Tree := (.leaf [o23x4389,o23x7653,o23x7597,o23x7266])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0238 : Tree := (.leaf [o23x4081,o23x4389,o23x7511,o23x7379])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0239 : Tree := (.leaf [o23x4389,o23x7511,o23x7653,o23x4613])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0240 : Tree := (.split [o23x7311, o23x7312, o23x4219,
    o23x4287, o23x7386, o23x4868, o23x4918, o23x4841] q23x10f5_part_0236 q23x10f5_part_0237
    q23x10f5_part_0238 q23x10f5_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0241 : Tree := (.leaf [o23x4330, o23x7502, o23x4426])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0242 : Tree := (.leaf [o23x4330,o23x7502,o23x4426])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0243 : Tree := (.leaf [o23x4330,o23x4426,o23x4324])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0244 : Tree := (.leaf [o23x4330,o23x4426,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0245 : Tree := (.split [o23x4081, o23x7312, o23x4182,
    o23x7511, o23x7379, o23x7386, o23x7513, o23x7516,
   o23x4862, o23x7808, o23x7347] q23x10f5_part_0241 q23x10f5_part_0242 q23x10f5_part_0243
    q23x10f5_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0246 : Tree := (.leaf [o23x7311, o23x7312, o23x7513,
    o23x4660,
   o23x4398])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0247 : Tree := (.leaf
    [o23x7311,o23x4219,o23x7414,o23x4411,o23x4613,o23x7618])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0248 : Tree := (.leaf
    [o23x7312,o23x4182,o23x4426,o23x7513,o23x4660])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0249 : Tree := (.leaf
    [o23x4219,o23x4426,o23x4411,o23x4660,o23x7618])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0250 : Tree := (.split [o23x4389, o23x4287, o23x7511,
    o23x7653, o23x7281, o23x7645, o23x7386, o23x4276,
   o23x4862, o23x4841, o23x7718, o23x7815] q23x10f5_part_0246 q23x10f5_part_0247 q23x10f5_part_0248
    q23x10f5_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0251 : Tree := (.split [o23x4178, o23x4768, o23x4350,
    o23x7474, o23x4503, o23x4514,
   o23x4468, o23x4305, o23x7510, o23x4407, o23x7490, o23x4427, o23x4175, o23x4834, o23x4960,
   o23x4935, o23x7503, o23x4146, o23x7384, o23x4180, o23x4843, o23x4927] q23x10f5_part_0235
    q23x10f5_part_0240 q23x10f5_part_0245 q23x10f5_part_0250)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0252 : Tree := (.leaf [o23x7215,
   o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0253 : Tree := (.leaf [o23x7215,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0254 : Tree := (.leaf [o23x7618])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0255 : Tree := (.leaf [o23x7329,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0256 : Tree := (.split [o23x4178,
   o23x4768, o23x7470, o23x7311, o23x7510, o23x4411, o23x7282, o23x7597] q23x10f5_part_0252
    q23x10f5_part_0253 q23x10f5_part_0254 q23x10f5_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0257 : Tree := (.leaf [o23x7354])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0258 : Tree := (.leaf [o23x7312])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0259 : Tree := (.leaf [o23x4178])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0260 : Tree := (.leaf [o23x4178])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0261 : Tree := (.split [o23x7215, o23x4768, o23x7470,
    o23x7311, o23x7226, o23x4411, o23x7329, o23x7282,
   o23x4254] q23x10f5_part_0257 q23x10f5_part_0258 q23x10f5_part_0259 q23x10f5_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0262 : Tree := (.leaf [o23x4768, o23x7311, o23x7414,
    o23x7511, o23x7597, o23x4927])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0263 : Tree := (.leaf
    [o23x4768,o23x7470,o23x7311,o23x7597,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0264 : Tree := (.leaf [o23x4768,o23x4426,o23x7511,o23x7384])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0265 : Tree := (.leaf [o23x7470,o23x7511,o23x7597,o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0266 : Tree := (.split [o23x4178, o23x7510, o23x7734,
    o23x4411, o23x4622, o23x7787, o23x7282, o23x7645,
   o23x7432] q23x10f5_part_0262 q23x10f5_part_0263 q23x10f5_part_0264 q23x10f5_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0267 : Tree := (.leaf [o23x4768, o23x7282, o23x7645])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0268 : Tree := (.leaf [o23x4768,o23x7282,o23x7797])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0269 : Tree := (.leaf [o23x7511,o23x7282,o23x7645,o23x7432])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0270 : Tree := (.leaf [o23x7645,o23x7266,o23x7718,o23x7540])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0271 : Tree := (.split [o23x4178, o23x7470, o23x7311,
    o23x4411, o23x7329, o23x7597, o23x4254, o23x7467] q23x10f5_part_0267 q23x10f5_part_0268
    q23x10f5_part_0269 q23x10f5_part_0270)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0272 : Tree := (.split [o23x7474, o23x4514, o23x4219,
    o23x4389, o23x4287, o23x4468, o23x7482, o23x4305,
   o23x4407, o23x4579, o23x7653, o23x7281, o23x4144, o23x7386, o23x7322, o23x7263, o23x4276,
   o23x4412, o23x4557, o23x4834, o23x7659, o23x7382, o23x7503, o23x4841, o23x4830, o23x4146,
   o23x4613, o23x4180, o23x4843, o23x7815, o23x4923, o23x7774, o23x4400] q23x10f5_part_0256
    q23x10f5_part_0261 q23x10f5_part_0266 q23x10f5_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0273 : Tree := (.leaf [o23x4768])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0275 : Tree := (.leaf [o23x4779])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0277 : Tree := (.split [o23x4330, o23x7312, o23x4182,
    o23x4336, o23x7509, o23x4305, o23x4407,
   o23x4324, o23x7479, o23x4457, o23x4592] q23x10f5_part_0273 q23x10f5_part_0274 q23x10f5_part_0275
    q23x10f5_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0278 : Tree := (.leaf [o23x4389, o23x4182, o23x7281,
    o23x7815, o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0279 : Tree := (.leaf
    [o23x4389,o23x4411,o23x4622,o23x7281,o23x7815,o23x4927])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0280 : Tree := (.leaf
    [o23x4442,o23x7479,o23x7584,o23x4457,o23x4927,o23x7447])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0281 : Tree := (.leaf
    [o23x4389,o23x4411,o23x4622,o23x7281,o23x4442,o23x4457,o23x7815])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0282 : Tree := (.split [o23x7474, o23x4305, o23x4407,
    o23x7653, o23x7645, o23x4834, o23x4146, o23x4592] q23x10f5_part_0278 q23x10f5_part_0279
    q23x10f5_part_0280 q23x10f5_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0283 : Tree := (.leaf [o23x7508, o23x4779])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0284 : Tree := (.leaf [o23x4182])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0285 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0286 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0287 : Tree := (.split [o23x4416, o23x4330, o23x4504,
    o23x4336, o23x4429, o23x7551, o23x4442, o23x7479,
   o23x7816, o23x7476, o23x7447] q23x10f5_part_0283 q23x10f5_part_0284 q23x10f5_part_0285
    q23x10f5_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0288 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0289 : Tree := (.split [o23x4178, o23x4350, o23x4503,
    o23x4514, o23x4468, o23x4419, o23x4472, o23x4426,
   o23x7510, o23x7490, o23x4427, o23x7794, o23x7511, o23x7626, o23x7282, o23x4433, o23x7386,
   o23x7513, o23x7627, o23x4276, o23x4862, o23x4660, o23x7432, o23x7814, o23x4935, o23x7384,
   o23x4635] q23x10f5_part_0277 q23x10f5_part_0282 q23x10f5_part_0287 q23x10f5_part_0288)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0290 : Tree := (.leaf [o23x4219,
   o23x7490, o23x4660, o23x7384, o23x4400])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0291 : Tree := (.leaf
    [o23x4219,o23x7734,o23x4254,o23x7445,o23x4400])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0292 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0293 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0294 : Tree := (.split [o23x4178,
   o23x4350, o23x4389, o23x4469, o23x4407, o23x7282, o23x7263, o23x7716] q23x10f5_part_0290
    q23x10f5_part_0291 q23x10f5_part_0292 q23x10f5_part_0293)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0295 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0296 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0297 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0298 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0299 : Tree := (.split [o23x4178, o23x7470, o23x4389,
    o23x4469, o23x4407, o23x7422, o23x7597, o23x7263,
   o23x4254, o23x7659, o23x7716, o23x7540, o23x4400] q23x10f5_part_0295 q23x10f5_part_0296
    q23x10f5_part_0297 q23x10f5_part_0298)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0300 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0301 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0302 : Tree := (.split [o23x4418, o23x7474, o23x4514,
    o23x4468, o23x7482, o23x4305, o23x4419, o23x4426,
   o23x7510, o23x4427, o23x4579, o23x4411, o23x7511, o23x7653, o23x4622, o23x4479, o23x7787,
   o23x4433, o23x7645, o23x7386, o23x7322, o23x4276, o23x7640, o23x7649, o23x4834, o23x4279,
   o23x4862, o23x7432, o23x4935, o23x4146, o23x7796, o23x7718, o23x7815] q23x10f5_part_0294
    q23x10f5_part_0299 q23x10f5_part_0300 q23x10f5_part_0301)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0303 : Tree := (.split [o23x7387, o23x4547, o23x4548,
    o23x7473, o23x4273, o23x7608, o23x7378, o23x4334,
   o23x4430, o23x7745, o23x7512, o23x7475, o23x4556, o23x7643, o23x4878, o23x7385, o23x7395,
   o23x7534, o23x7792, o23x4959, o23x4560, o23x4857, o23x7683, o23x4846, o23x4612, o23x7572,
   o23x7617, o23x7293, o23x7301, o23x7710, o23x7750, o23x7690, o23x7711, o23x7518, o23x7488,
   o23x4345, o23x4465] q23x10f5_part_0251 q23x10f5_part_0272 q23x10f5_part_0289 q23x10f5_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x10f5_part_0304 : Tree := (.split [] q23x10f5_part_0072
    q23x10f5_part_0157 q23x10f5_part_0230 q23x10f5_part_0303)

/-- Generated certificate tree. -/
noncomputable def q23x10f5 : Tree := q23x10f5_part_0304
theorem okq23x10f5 : (covered 23 dirs23 (5, 2, 5) (0, 0, -1) (1, 1, 0) q23x10f5 |||
  (sunMask% [
      "408z51/2z108/100004002000001z70/204z10/2z77/19z57/9000000022200190008z22/13z11",
      "/4044z20/218z22/2z22/1z28/400002z13/8z40/1z205/4320400000002z22/90202z11/8z52/",
      "8z59/2z11/4z484/2z54/1z68/1000000008000008z182/214z20/az14/2z52/48400001080000",
      "0004z47/840008z54/10808000000000888z13/88z11/c400011000008z56/809000024z34/4z1",
      "76/2z46/11000004z803/4z471/101z26/1z521/c8800000910044000000004z46/408z272/2z6",
      "6/4z13/2z38/404z13/2000000010002z19/4z39/6z10/1z229/1002z35/2104z22/4z14/808z2",
      "6/100000800000004000000000100000000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
