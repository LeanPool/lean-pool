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


/-- Subdivision tree `q23x10f1` for the tripleq23x10face1 case. -/
noncomputable def q23x10f1_part_0000 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0001 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0002 : Tree := (.leaf [o23x4621,o23x4625])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0003 : Tree := (.leaf [o23x7473,o23x7206,o23x4904])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0004 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0005 : Tree := (.split [o23x7461, o23x4503, o23x7255,
    o23x4205, o23x4481, o23x4627, o23x7633, o23x7764,
   o23x4848] q23x10f1_part_0001 q23x10f1_part_0002 q23x10f1_part_0003 q23x10f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0006 : Tree := (.leaf [o23x7531, o23x4794, o23x7471,
    o23x7633])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0007 : Tree := (.leaf
    [o23x7461,o23x7473,o23x7531,o23x4848,o23x4588])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0008 : Tree := (.leaf
    [o23x7473,o23x7350,o23x4924,o23x7471,o23x4588])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0009 : Tree := (.leaf [o23x7461,o23x7531,o23x7471,o23x7633])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0010 : Tree := (.split [o23x7589, o23x4710, o23x4503,
    o23x4679, o23x7206, o23x7561, o23x4728, o23x7764] q23x10f1_part_0006 q23x10f1_part_0007
    q23x10f1_part_0008 q23x10f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0011 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0012 : Tree := (.split [o23x4784, o23x4056, o23x4715,
    o23x7463, o23x7450,
    o23x7451, o23x4059, o23x7365, o23x4620, o23x4428, o23x4726, o23x7593, o23x4858, o23x7492,
    o23x7455, o23x7465, o23x7456, o23x4867, o23x4886, o23x7559, o23x7371, o23x4898, o23x7759,
    o23x7760, o23x4740, o23x7521, o23x7237, o23x7248, o23x7761, o23x4044, o23x7495, o23x4604,
    o23x7762, o23x7583, o23x4778, o23x4722, o23x7458, o23x4116, o23x7725, o23x4780, o23x4781,
    o23x7763, o23x4783, o23x7459, o23x7519, o23x4663, o23x4637] q23x10f1_part_0000
    q23x10f1_part_0005 q23x10f1_part_0010 q23x10f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0013 : Tree := (.leaf [o23x7469, o23x4082, o23x4621,
    o23x4781])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0014 : Tree := (.leaf
    [o23x7469,o23x4082,o23x7474,o23x4469,o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0015 : Tree := (.leaf
    [o23x4082,o23x7473,o23x4851,o23x7497,o23x7471])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0016 : Tree := (.leaf
    [o23x4073,o23x7474,o23x4469,o23x7412,o23x4621,o23x7605])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0017 : Tree := (.split [o23x4056, o23x7365, o23x4726,
    o23x7559, o23x7583, o23x4857, o23x4848, o23x7577, o23x4779,
   o23x4780, o23x7763, o23x4663] q23x10f1_part_0013 q23x10f1_part_0014 q23x10f1_part_0015
    q23x10f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0018 : Tree := (.leaf [o23x7473,
   o23x4726, o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0019 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0020 : Tree := (.leaf [o23x7473,o23x4726,o23x7767,o23x7497])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0021 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0022 : Tree := (.split [o23x7469, o23x7470, o23x7474,
    o23x4469, o23x4622, o23x7530, o23x4663] q23x10f1_part_0018 q23x10f1_part_0019 q23x10f1_part_0020
    q23x10f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0023 : Tree := (.leaf [o23x4851, o23x7577, o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0024 : Tree := (.leaf [o23x4851,o23x7513,o23x4457])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0025 : Tree := (.leaf [o23x4851,o23x7513,o23x4457,o23x7768])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0026 : Tree := (.leaf [o23x7469,o23x7513,o23x4663])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0027 : Tree := (.split [o23x4082, o23x7473, o23x7474,
    o23x4056, o23x4469, o23x4472, o23x4726, o23x7497,
   o23x4779] q23x10f1_part_0023 q23x10f1_part_0024 q23x10f1_part_0025 q23x10f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0028 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0029 : Tree := (.leaf [o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0030 : Tree := (.leaf [o23x4726,o23x4622])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0031 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0032 : Tree := (.split [o23x4073, o23x7470, o23x7474,
    o23x4469, o23x7412, o23x4621, o23x7605, o23x7530,
   o23x7559, o23x4663] q23x10f1_part_0028 q23x10f1_part_0029 q23x10f1_part_0030 q23x10f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0033 : Tree := (.split [o23x7461, o23x4416, o23x4503,
    o23x4467, o23x7482, o23x7463, o23x7450, o23x7464,
   o23x4428, o23x7492, o23x7465, o23x4205, o23x4867, o23x4481, o23x7765, o23x4959, o23x4660,
   o23x7495, o23x7567, o23x7762, o23x7766, o23x7764, o23x7467, o23x7468, o23x7519]
    q23x10f1_part_0017 q23x10f1_part_0022 q23x10f1_part_0027 q23x10f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0034 : Tree := (.leaf [o23x7589, o23x7508, o23x4867])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0035 : Tree := (.leaf [o23x4082,o23x7497])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0036 : Tree := (.leaf [o23x4082,o23x7589])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0037 : Tree := (.leaf [o23x4205,o23x4867,o23x7248,o23x7497])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0038 : Tree := (.split [o23x4784, o23x7350, o23x4422,
   o23x7206, o23x7491, o23x4858, o23x7455, o23x7465, o23x7559, o23x7237, o23x7471, o23x7224,
   o23x4781, o23x4783] q23x10f1_part_0034 q23x10f1_part_0035 q23x10f1_part_0036 q23x10f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0039 : Tree := (.leaf [o23x7350, o23x7242, o23x7491,
   o23x4781, o23x7768])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0040 : Tree := (.leaf
    [o23x4548,o23x7350,o23x7242,o23x4457,o23x7768])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0041 : Tree := (.leaf
    [o23x4548,o23x7350,o23x7242,o23x7491,o23x4026,o23x4457,o23x7768,o23x4759])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0042 : Tree := (.leaf [o23x4481,o23x7577,o23x4780,o23x7768])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0043 : Tree := (.split [o23x4082, o23x7206, o23x4660,
    o23x7497, o23x7471] q23x10f1_part_0039 q23x10f1_part_0040 q23x10f1_part_0041 q23x10f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0044 : Tree := (.leaf [o23x4695, o23x7588, o23x4759])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0045 : Tree := (.leaf [o23x4548,o23x4457,o23x4759])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0046 : Tree := (.leaf [o23x4695,o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0047 : Tree := (.leaf [o23x4759])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0048 : Tree := (.split [o23x4082, o23x7350, o23x7242,
    o23x7491, o23x4026, o23x7455, o23x7497, o23x7471,
   o23x7768] q23x10f1_part_0044 q23x10f1_part_0045 q23x10f1_part_0046 q23x10f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0049 : Tree := (.leaf [o23x7206,
   o23x4924, o23x7455, o23x7248])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0050 : Tree := (.leaf [o23x4082])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0051 : Tree := (.leaf [o23x4082,o23x7455])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0052 : Tree := (.leaf [o23x4924,o23x7248])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0053 : Tree := (.split [o23x4784, o23x4467, o23x7465,
    o23x4205, o23x4867, o23x7559, o23x4481, o23x4660,
   o23x7497, o23x4778, o23x4848, o23x4780, o23x4781, o23x4783, o23x4663] q23x10f1_part_0049
    q23x10f1_part_0050 q23x10f1_part_0051 q23x10f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0054 : Tree := (.split [o23x7461, o23x7473, o23x4503,
    o23x4056, o23x4679, o23x4504, o23x7482, o23x7463,
   o23x7451, o23x4851, o23x4620, o23x4428, o23x4726, o23x7492, o23x7561, o23x4886, o23x7372,
   o23x7765, o23x7761, o23x7769, o23x7770, o23x7495, o23x7478, o23x7498, o23x4857, o23x7764,
   o23x4722, o23x4588, o23x7467, o23x4779, o23x7519] q23x10f1_part_0038 q23x10f1_part_0043
    q23x10f1_part_0048 q23x10f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0055 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0056 : Tree := (.split [o23x7423, o23x4540, o23x7424,
    o23x4580, o23x4202, o23x4618, o23x7425,
    o23x4638, o23x7426, o23x7427, o23x7755, o23x7428, o23x4429, o23x4581, o23x7668, o23x4542,
    o23x4903, o23x4431, o23x7429, o23x4510, o23x7433, o23x7756, o23x4608, o23x7757, o23x4489,
    o23x7436, o23x7437, o23x7438, o23x7439, o23x7716, o23x7440, o23x4906, o23x7758, o23x7445,
    o23x4902, o23x7446, o23x4462] q23x10f1_part_0012 q23x10f1_part_0033 q23x10f1_part_0054
    q23x10f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0057 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0058 : Tree := (.leaf [o23x7461,
   o23x7499, o23x7500, o23x7364, o23x4536, o23x7718])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0060 : Tree := (.leaf [o23x7684])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0061 : Tree := (.leaf [o23x7684])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0063 : Tree := (.split
    [o23x7461,o23x7499,o23x7500,o23x7508,o23x4155,o23x4421] q23x10f1_part_0059 q23x10f1_part_0060
    q23x10f1_part_0061 q23x10f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0064 : Tree := (.leaf [o23x4695, o23x7364, o23x4683])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0065 : Tree := (.leaf [o23x4184,o23x7514,o23x7684])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0066 : Tree := (.leaf [o23x4184,o23x7364])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0067 : Tree := (.leaf [o23x7461,o23x7364])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0068 : Tree := (.split [o23x7499, o23x4155, o23x7502,
    o23x4324, o23x4113, o23x7504, o23x4536, o23x4044,
   o23x7776, o23x7505] q23x10f1_part_0064 q23x10f1_part_0065 q23x10f1_part_0066 q23x10f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0069 : Tree := (.leaf
    [o23x7461,o23x7500,o23x7364,o23x7513,o23x4660,o23x7757])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0070 : Tree := (.split [o23x4082, o23x4540, o23x4548,
    o23x7350, o23x4467, o23x7242,
   o23x4679, o23x7425, o23x4422, o23x4638, o23x7427, o23x7428, o23x7491, o23x4428, o23x4026,
   o23x4726, o23x7366, o23x7492, o23x7455, o23x7370, o23x4506, o23x7493, o23x7494, o23x4916,
   o23x7475, o23x4762, o23x7372, o23x4728, o23x7765, o23x7373, o23x4510, o23x7495, o23x7526,
   o23x4765, o23x7498, o23x7775, o23x4672, o23x4779, o23x7768, o23x7443] q23x10f1_part_0058
    q23x10f1_part_0063 q23x10f1_part_0068 q23x10f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0071 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0072 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0073 : Tree := (.leaf [o23x4178, o23x4327, o23x4336,
    o23x7502, o23x7378, o23x4324, o23x7742, o23x4916,
   o23x4556, o23x7322, o23x4332, o23x7579])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0074 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0075 : Tree := (.split [o23x7387, o23x4082, o23x4768,
    o23x4548, o23x7508, o23x4467, o23x4679, o23x7426,
   o23x4472, o23x7510, o23x4328, o23x7626, o23x7455, o23x7520, o23x7512, o23x7513, o23x7475,
   o23x7777, o23x4878, o23x7627, o23x7514, o23x4728, o23x7778, o23x4437, o23x7688, o23x7779,
   o23x7780, o23x4660, o23x7505, o23x4177, o23x7384, o23x4779, o23x7744, o23x7518, o23x7447]
    q23x10f1_part_0071 q23x10f1_part_0072 q23x10f1_part_0073 q23x10f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0076 : Tree := (.leaf [o23x7504])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0077 : Tree := (.leaf [o23x7779])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0078 : Tree := (.leaf [o23x7504])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0080 : Tree := (.split [o23x4540, o23x4428, o23x4762]
    q23x10f1_part_0076 q23x10f1_part_0077 q23x10f1_part_0078 q23x10f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0081 : Tree := (.leaf [o23x4540,o23x4762])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0082 : Tree := (.leaf [o23x7387,o23x7378])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0083 : Tree := (.leaf [o23x7378])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0084 : Tree := (.leaf [o23x7387,o23x7378])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0085 : Tree := (.split [o23x4178,o23x4273,o23x4467]
    q23x10f1_part_0081 q23x10f1_part_0082 q23x10f1_part_0083 q23x10f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0086 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0087 : Tree := (.leaf [o23x4273])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0088 : Tree := (.leaf [o23x4273])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0089 : Tree := (.leaf [o23x4540])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0090 : Tree := (.split [o23x4178,o23x4762]
    q23x10f1_part_0086 q23x10f1_part_0087 q23x10f1_part_0088 q23x10f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0091 : Tree := (.leaf [o23x4762])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0093 : Tree := (.leaf [o23x4762])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0094 : Tree := (.leaf [o23x7461])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0095 : Tree := (.split [o23x4540,o23x4428,o23x7779]
    q23x10f1_part_0091 q23x10f1_part_0092 q23x10f1_part_0093 q23x10f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0096 : Tree := (.split [o23x4082, o23x4768, o23x4184,
    o23x7499, o23x7501, o23x4548, o23x7508, o23x7350,
   o23x4155, o23x7242, o23x4679, o23x4188, o23x4422, o23x7502, o23x4472, o23x7428, o23x4324,
   o23x4026, o23x4328, o23x7492, o23x7455, o23x7520, o23x4536, o23x4916, o23x7475, o23x7372,
   o23x7643, o23x7322, o23x7558, o23x7514, o23x4728, o23x7778, o23x7521, o23x7684, o23x4660,
   o23x7522, o23x4487, o23x4934, o23x7582, o23x4738, o23x7505, o23x4177, o23x4779, o23x7362,
   o23x7448] q23x10f1_part_0080 q23x10f1_part_0085 q23x10f1_part_0090 q23x10f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0097 : Tree := (.leaf [o23x4056, o23x7527])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0098 : Tree := (.leaf [o23x7527,o23x4426,o23x4536,o23x4955])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0099 : Tree := (.leaf [o23x7527,o23x4536,o23x4762])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0100 : Tree := (.leaf [o23x4056,o23x4481])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0101 : Tree := (.split [o23x7423, o23x4082, o23x4548,
    o23x4679,
   o23x7427, o23x4726, o23x7495, o23x7497, o23x7768, o23x7446] q23x10f1_part_0097 q23x10f1_part_0098
    q23x10f1_part_0099 q23x10f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0102 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0103 : Tree := (.leaf [o23x7502, o23x4762, o23x7495])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0104 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0105 : Tree := (.leaf [o23x4184,o23x7502,o23x7684,o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0106 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0107 : Tree := (.split [o23x4082, o23x7499, o23x4548,
    o23x7508, o23x4679, o23x7425, o23x7527, o23x4506,
   o23x4536, o23x4916, o23x4955] q23x10f1_part_0103 q23x10f1_part_0104 q23x10f1_part_0105
    q23x10f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0108 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0109 : Tree := (.split [o23x7461, o23x4540, o23x7489,
    o23x7500, o23x4467, o23x4469, o23x4421, o23x7426,
   o23x4472, o23x4428, o23x7626, o23x7492, o23x7493, o23x4479, o23x7520, o23x7494, o23x7513,
   o23x7475, o23x7765, o23x7525, o23x4660, o23x4347, o23x7526, o23x7766, o23x4612, o23x7764,
   o23x4456, o23x7468, o23x7781, o23x7519] q23x10f1_part_0101 q23x10f1_part_0102 q23x10f1_part_0107
    q23x10f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0110 : Tree := (.split [o23x4416, o23x7481, o23x4580,
    o23x7473, o23x4503, o23x4504, o23x7482, o23x4419,
   o23x7463, o23x7464, o23x7483, o23x4581, o23x7453, o23x4924, o23x4903, o23x4477, o23x4436,
   o23x7484, o23x7431, o23x7432, o23x7466, o23x4489, o23x4449, o23x4744, o23x4587, o23x7485,
   o23x4857, o23x7471, o23x7563, o23x7584, o23x4588, o23x7486, o23x7467, o23x4457, o23x7476,
   o23x7701, o23x7710, o23x4906, o23x7771, o23x7772, o23x7773, o23x4592, o23x7774, o23x7488,
   o23x7462, o23x4595] q23x10f1_part_0070 q23x10f1_part_0075 q23x10f1_part_0096 q23x10f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0111 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0112 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0113 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0114 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0115 : Tree := (.split [o23x7469, o23x7423, o23x4467,
    o23x4469, o23x4429, o23x7452, o23x4394, o23x7412,
   o23x7529, o23x7530, o23x7531, o23x7532, o23x4867, o23x7413, o23x7533, o23x7534, o23x4808,
   o23x7535, o23x7525, o23x4510, o23x7536, o23x4571, o23x4602, o23x4604, o23x4608, o23x7537,
   o23x4611, o23x7538, o23x4539, o23x7445, o23x7539, o23x7540, o23x4544, o23x7541]
    q23x10f1_part_0111 q23x10f1_part_0112 q23x10f1_part_0113 q23x10f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x10f1_part_0116 : Tree := (.split [] q23x10f1_part_0056
    q23x10f1_part_0057 q23x10f1_part_0110 q23x10f1_part_0115)

/-- Generated certificate tree. -/
noncomputable def q23x10f1 : Tree := q23x10f1_part_0116
theorem okq23x10f1 : (covered 23 dirs23 (5, 2, 5) (-1, 0, 0) (0, 1, 1) q23x10f1 |||
  (sunMask% [
      "4z113/8102z247/4z40/7002z28/c008002z343/4z382/2z40/1z208/8z53/8z177/4z708/4z80",
      "/2z56/884000001084z10/2z578/2z255/11000004z88/4z32/14z55/201z967/8448000224000",
      "00000012z25/1z18/2110000000022z10/1z67/1z255/1z628/1004z42/1209400000000209000",
      "000001z16/1z484/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
