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


/-- Subdivision tree `q23x10f4` for the tripleq23x10face4 case. -/
noncomputable def q23x10f4_part_0000 : Tree := (.leaf [o23x7206, o23x7388])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0001 : Tree := (.leaf [o23x7206,o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0002 : Tree := (.leaf [o23x7388,o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0003 : Tree := (.leaf [o23x7206])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0007 : Tree := (.split [o23x4761] q23x10f4_part_0003
    q23x10f4_part_0004 q23x10f4_part_0005 q23x10f4_part_0006)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0008 : Tree := (.split [o23x4015,
    o23x7364, o23x4361, o23x4018, o23x4019, o23x7207, o23x7365, o23x3964, o23x4026, o23x4886,
    o23x4036, o23x7211, o23x7186, o23x4045, o23x7194, o23x7666, o23x4004, o23x7295, o23x4012,
    o23x7746] q23x10f4_part_0000 q23x10f4_part_0001 q23x10f4_part_0002 q23x10f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0009 : Tree := (.leaf [o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0010 : Tree := (.leaf [o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0012 : Tree := (.leaf [o23x7215])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0013 : Tree := (.split [o23x7214, o23x7175, o23x4087,
   o23x7180, o23x4886, o23x7194, o23x3993] q23x10f4_part_0009 q23x10f4_part_0010 q23x10f4_part_0011
    q23x10f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0014 : Tree := (.leaf [o23x4015,o23x7215,o23x7214,o23x7477])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0015 : Tree := (.leaf [o23x7364, o23x7180,
   o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0016 : Tree := (.leaf [o23x4087,o23x3993])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0017 : Tree := (.leaf [o23x7295,o23x7803,o23x7746,o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0019 : Tree := (.split [o23x4015, o23x4886, o23x7194,
    o23x3985, o23x7213, o23x4004] q23x10f4_part_0015 q23x10f4_part_0016 q23x10f4_part_0017
    q23x10f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0020 : Tree := (.leaf [o23x7215,o23x7477,o23x7194])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0021 : Tree := (.leaf [o23x7215,o23x7477,o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0022 : Tree := (.leaf [o23x4394,o23x4886,o23x7194,o23x7660])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0023 : Tree := (.leaf [o23x7215,o23x7477,o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0024 : Tree := (.split
    [o23x4015,o23x4004,o23x7804,o23x4889,o23x4646] q23x10f4_part_0020 q23x10f4_part_0021
    q23x10f4_part_0022 q23x10f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0025 : Tree := (.split [o23x4361, o23x4018, o23x7230,
    o23x7255, o23x7207, o23x7365, o23x3964, o23x7377,
   o23x7181, o23x4191, o23x7210, o23x7504, o23x3973, o23x7211, o23x7222, o23x3988, o23x4887,
   o23x4199, o23x4055, o23x4012, o23x7574, o23x4013] q23x10f4_part_0013 q23x10f4_part_0014
    q23x10f4_part_0019 q23x10f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0026 : Tree := (.leaf [o23x7364, o23x4361, o23x7508,
    o23x4019, o23x7450, o23x3964, o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0027 : Tree := (.leaf [o23x7364, o23x4361,
   o23x4026, o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0028 : Tree := (.leaf [o23x4361,o23x4026])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0029 : Tree := (.leaf [o23x7450,o23x4638,o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0030 : Tree := (.leaf [o23x4638,o23x4216])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0031 : Tree := (.split [o23x7255, o23x4019, o23x3964,
    o23x4625, o23x7235, o23x4602] q23x10f4_part_0027 q23x10f4_part_0028 q23x10f4_part_0029
    q23x10f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0032 : Tree := (.leaf [o23x7364,
   o23x7388, o23x7524, o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0033 : Tree := (.leaf [o23x4216,o23x7388,o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0034 : Tree := (.leaf [o23x4620,o23x7524,o23x4678])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0035 : Tree := (.leaf [o23x4620,o23x7524])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0036 : Tree := (.split [o23x7508, o23x4019, o23x7450,
    o23x4625, o23x4602, o23x4633, o23x7295] q23x10f4_part_0032 q23x10f4_part_0033 q23x10f4_part_0034
    q23x10f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0037 : Tree := (.leaf [o23x7508, o23x7255, o23x4019,
   o23x3964])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0038 : Tree := (.leaf [o23x7255,o23x3964,o23x7210])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0039 : Tree := (.leaf [o23x7508])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0040 : Tree := (.leaf [o23x4467,o23x4546])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0041 : Tree := (.split [o23x7450, o23x4638, o23x4625,
    o23x4216, o23x4602] q23x10f4_part_0037 q23x10f4_part_0038 q23x10f4_part_0039 q23x10f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0042 : Tree := (.split [o23x4015, o23x4018, o23x7176,
    o23x4056, o23x7207, o23x7365, o23x4542, o23x7504,
   o23x4698, o23x7592, o23x3974, o23x7566, o23x4886, o23x4036, o23x7211, o23x7186, o23x4045,
   o23x7194, o23x7213, o23x4046, o23x7478, o23x7803, o23x4055, o23x7367, o23x4012, o23x7746,
   o23x4761] q23x10f4_part_0026 q23x10f4_part_0031 q23x10f4_part_0036 q23x10f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0043 : Tree := (.leaf [o23x4361, o23x7746, o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0044 : Tree := (.leaf [o23x4361,o23x4191,o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0045 : Tree := (.leaf [o23x4394,o23x7746,o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0046 : Tree := (.leaf [o23x4361,o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0047 : Tree := (.split [o23x4691,
   o23x7207, o23x7365, o23x3964, o23x7210, o23x4625, o23x7235, o23x4036, o23x7211, o23x7194,
   o23x7213, o23x4046, o23x7803, o23x4012, o23x4013] q23x10f4_part_0043 q23x10f4_part_0044
    q23x10f4_part_0045 q23x10f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0048 : Tree := (.leaf [o23x7365, o23x3973, o23x4012])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0049 : Tree := (.leaf [o23x7477,o23x3973])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0050 : Tree := (.leaf [o23x7365])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0051 : Tree := (.leaf [o23x7477,o23x7611])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0052 : Tree := (.split [o23x4361, o23x7230, o23x7207,
    o23x3964, o23x4191, o23x4394, o23x7210, o23x7211,
   o23x7805, o23x7660, o23x4889, o23x4646, o23x4013] q23x10f4_part_0048 q23x10f4_part_0049
    q23x10f4_part_0050 q23x10f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0053 : Tree := (.leaf [o23x4056, o23x7207, o23x3964,
    o23x7235, o23x7803,
   o23x4012, o23x7746, o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0054 : Tree := (.leaf [o23x4361,o23x7207,o23x3964,o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0055 : Tree := (.leaf
    [o23x4056,o23x7450,o23x4620,o23x4546,o23x7538,o23x4637,o23x4761,o23x4323])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0056 : Tree := (.leaf [o23x4620,o23x4637,o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0057 : Tree := (.split [o23x4691, o23x7365, o23x4394,
    o23x7210, o23x4625, o23x4036, o23x7211, o23x7194,
   o23x7213, o23x4685, o23x4046] q23x10f4_part_0053 q23x10f4_part_0054 q23x10f4_part_0055
    q23x10f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0058 : Tree := (.leaf [o23x3964, o23x7213, o23x7660,
    o23x7197, o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0059 : Tree := (.leaf [o23x4518,o23x4823])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0060 : Tree := (.leaf [o23x7213,o23x4685])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0061 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0062 : Tree := (.split [o23x4361, o23x7611, o23x4394,
    o23x7210, o23x7596, o23x4036, o23x7805, o23x7357,
   o23x4885, o23x4646] q23x10f4_part_0058 q23x10f4_part_0059 q23x10f4_part_0060 q23x10f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0063 : Tree := (.split [o23x4015, o23x4018, o23x7255,
    o23x4638, o23x7668, o23x7504, o23x4216, o23x7236,
   o23x4886, o23x4602, o23x4887, o23x4888, o23x7478, o23x7804, o23x4401] q23x10f4_part_0047
    q23x10f4_part_0052 q23x10f4_part_0057 q23x10f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0064 : Tree := (.split [o23x7205, o23x4073, o23x7449,
    o23x4202, o23x7177, o23x4379, o23x4027,
    o23x7418, o23x4380, o23x4391, o23x3971, o23x7339, o23x7328, o23x7351, o23x7456, o23x7184,
    o23x7185, o23x4157, o23x4742, o23x7249, o23x4044, o23x4707, o23x7620, o23x4632, o23x7801,
    o23x4369, o23x4116, o23x7665, o23x7547, o23x7802, o23x4388, o23x7730] q23x10f4_part_0008
    q23x10f4_part_0025 q23x10f4_part_0042 q23x10f4_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0065 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0066 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0067 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0068 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0069 : Tree := (.split [o23x4073, o23x7215, o23x3953,
    o23x7216,
   o23x4018, o23x7230, o23x7177, o23x4057, o23x7225, o23x3964, o23x7377, o23x4191, o23x7280,
   o23x7399, o23x7673, o23x4043, o23x3982, o23x7249, o23x7728] q23x10f4_part_0065 q23x10f4_part_0066
    q23x10f4_part_0067 q23x10f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0070 : Tree := (.leaf [o23x4268,o23x4073,o23x4217,o23x3953])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0071 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0072 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0073 : Tree := (.leaf [o23x7422])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0074 : Tree := (.leaf [o23x7422])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0075 : Tree := (.split [o23x7205, o23x3964, o23x4191,
    o23x7210, o23x7249, o23x4044, o23x7410] q23x10f4_part_0071 q23x10f4_part_0072 q23x10f4_part_0073
    q23x10f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0076 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0077 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0078 : Tree := (.leaf [o23x7595])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0079 : Tree := (.leaf [o23x4268])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0080 : Tree := (.split [o23x4217, o23x3953, o23x7604,
    o23x4191, o23x7210, o23x7280, o23x7399, o23x7235,
   o23x7183, o23x4787, o23x7659] q23x10f4_part_0076 q23x10f4_part_0077 q23x10f4_part_0078
    q23x10f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0081 : Tree := (.leaf [o23x4191, o23x4294,
   o23x4867])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0082 : Tree := (.leaf [o23x4191,o23x4294,o23x4867])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0083 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0084 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0085 : Tree := (.split [o23x7205, o23x4691, o23x4638,
    o23x7422, o23x7210, o23x7249] q23x10f4_part_0081 q23x10f4_part_0082 q23x10f4_part_0083
    q23x10f4_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0086 : Tree := (.leaf [o23x3953, o23x4057, o23x7210])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0087 : Tree := (.leaf [o23x4217,o23x3953,o23x4286,o23x7280])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0088 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0089 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0090 : Tree := (.split [o23x7604, o23x7595, o23x7422,
    o23x4191, o23x4294, o23x7399, o23x7235, o23x7596,
   o23x4867, o23x7597, o23x4787, o23x4643, o23x7659, o23x7799, o23x4523, o23x7629, o23x4565]
    q23x10f4_part_0086 q23x10f4_part_0087 q23x10f4_part_0088 q23x10f4_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0091 : Tree := (.split [o23x4073, o23x7611, o23x4018,
    o23x7177, o23x7234, o23x7555, o23x7451, o23x4385,
   o23x4394, o23x7668, o23x7351, o23x7184, o23x7457, o23x7639, o23x7419, o23x7638, o23x3982,
   o23x7805, o23x4888, o23x7357, o23x4885, o23x4209, o23x7804, o23x4615, o23x7741, o23x7806,
   o23x4637] q23x10f4_part_0075 q23x10f4_part_0080 q23x10f4_part_0085 q23x10f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0092 : Tree := (.leaf [o23x4268, o23x4073, o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0093 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0094 : Tree := (.leaf [o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0095 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0096 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0097 : Tree := (.split [o23x4268,o23x4217,o23x7607,o23x7202]
    q23x10f4_part_0093 q23x10f4_part_0094 q23x10f4_part_0095 q23x10f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0098 : Tree := (.leaf [o23x4217, o23x7555])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0099 : Tree := (.leaf [o23x4217,o23x4291])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0100 : Tree := (.leaf [o23x7555,o23x7457])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0101 : Tree := (.leaf [o23x7461,o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0102 : Tree := (.split [o23x4073, o23x7611, o23x4018,
    o23x7451, o23x4294, o23x4205, o23x7596, o23x7639,
   o23x4799, o23x7677, o23x7804, o23x4565] q23x10f4_part_0098 q23x10f4_part_0099 q23x10f4_part_0100
    q23x10f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0103 : Tree := (.leaf [o23x7469,o23x7461,o23x7423,o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0104 : Tree := (.split [o23x3953, o23x4286, o23x4719,
    o23x4784, o23x7604, o23x7225, o23x4354, o23x4167,
   o23x7595, o23x7209, o23x3961, o23x7241, o23x7298, o23x7422, o23x4385, o23x4394, o23x7668,
   o23x7280, o23x7396, o23x7399, o23x4867, o23x7597, o23x7413, o23x4390, o23x4642, o23x7659,
   o23x7599, o23x7638, o23x7433, o23x7805, o23x4653, o23x7629, o23x4813, o23x7600, o23x7437,
   o23x7637, o23x4539, o23x7613, o23x7741, o23x4637] q23x10f4_part_0092 q23x10f4_part_0097
    q23x10f4_part_0102 q23x10f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0105 : Tree := (.split [o23x4015, o23x4361, o23x7477,
    o23x7255, o23x7402, o23x4715, o23x4379, o23x7181,
   o23x7669, o23x4380, o23x7300, o23x4823, o23x4216, o23x7565, o23x4157, o23x7393, o23x7303,
   o23x4816, o23x4682, o23x7283, o23x4364, o23x7405, o23x7628, o23x7222, o23x7670, o23x4887,
   o23x3990, o23x4870, o23x7420, o23x7660, o23x4790, o23x4890, o23x4384, o23x7294, o23x4210,
   o23x7331, o23x7606, o23x4646, o23x7800] q23x10f4_part_0069 q23x10f4_part_0070 q23x10f4_part_0091
    q23x10f4_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0106 : Tree := (.leaf [o23x7364, o23x4019, o23x7207,
    o23x4726])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0107 : Tree := (.leaf [o23x7207,o23x3971,o23x7328])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0108 : Tree := (.leaf [o23x7364,o23x4726,o23x4595])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0109 : Tree := (.leaf [o23x7364,o23x4726,o23x4595])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0110 : Tree := (.split [o23x7508, o23x4379, o23x7351,
    o23x7566, o23x7524, o23x4707,
   o23x7435, o23x4388, o23x7367] q23x10f4_part_0106 q23x10f4_part_0107 q23x10f4_part_0108
    q23x10f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0111 : Tree := (.leaf [o23x4018,
   o23x7508, o23x3971, o23x7435, o23x7367, o23x4323])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0112 : Tree := (.leaf [o23x4018,o23x3971,o23x4637])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0113 : Tree := (.leaf
    [o23x7364,o23x7508,o23x7435,o23x4637,o23x4595])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0114 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0115 : Tree := (.split [o23x4379, o23x7415, o23x7351,
    o23x7566, o23x4546, o23x7196, o23x4388] q23x10f4_part_0111 q23x10f4_part_0112 q23x10f4_part_0113
    q23x10f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0116 : Tree := (.leaf [o23x4707, o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0117 : Tree := (.leaf [o23x4707,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0118 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0119 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0120 : Tree := (.split [o23x7364, o23x7508, o23x7451,
    o23x4726, o23x7566, o23x7524, o23x7756, o23x7435,
   o23x7458, o23x4637, o23x4595] q23x10f4_part_0116 q23x10f4_part_0117 q23x10f4_part_0118
    q23x10f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0121 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0122 : Tree := (.split [o23x4015, o23x4202, o23x7177,
    o23x4056, o23x7450, o23x7365,
   o23x4542, o23x4380, o23x4262, o23x4698, o23x7456, o23x7185, o23x7559, o23x4036, o23x4602,
   o23x4181, o23x4045, o23x7194, o23x4685, o23x7246, o23x7538, o23x4369, o23x4116, o23x7784,
   o23x7448, o23x4761] q23x10f4_part_0110 q23x10f4_part_0115 q23x10f4_part_0120 q23x10f4_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0123 : Tree := (.leaf [o23x7194, o23x7246,
   o23x4761])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0124 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0125 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0126 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0127 : Tree := (.split [o23x4056, o23x7450, o23x7365,
    o23x4380, o23x3971, o23x7559,
   o23x4546, o23x7196, o23x4685, o23x7538, o23x4116, o23x4401] q23x10f4_part_0123 q23x10f4_part_0124
    q23x10f4_part_0125 q23x10f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0128 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0129 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0130 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0131 : Tree := (.split [o23x4015, o23x4202, o23x4018,
    o23x4467, o23x7177, o23x7451, o23x7668, o23x7456,
   o23x4036, o23x4602, o23x7805, o23x4888, o23x7677, o23x4632, o23x4885, o23x7804, o23x7806,
   o23x4637, o23x4388] q23x10f4_part_0127 q23x10f4_part_0128 q23x10f4_part_0129 q23x10f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0132 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0133 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0134 : Tree := (.split [o23x7205, o23x4073, o23x7449,
    o23x4691, o23x4638, o23x4620, o23x4668, o23x4621,
   o23x7542, o23x7454, o23x4625, o23x4216, o23x7592, o23x7184, o23x7457, o23x4382, o23x4718,
   o23x7567, o23x3988, o23x7213, o23x4046, o23x7478, o23x4608, o23x4746, o23x7472, o23x7783,
   o23x7548, o23x4663] q23x10f4_part_0122 q23x10f4_part_0131 q23x10f4_part_0132 q23x10f4_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0135 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x10f4_part_0136 : Tree := (.split [] q23x10f4_part_0064
    q23x10f4_part_0105 q23x10f4_part_0134 q23x10f4_part_0135)

/-- Generated certificate tree. -/
noncomputable def q23x10f4 : Tree := q23x10f4_part_0136
theorem okq23x10f4 : (covered 23 dirs23 (5, 2, 5) (0, 0, 1) (1, 1, 0) q23x10f4 |||
  (sunMask% [
      "8z65/1z690/108z12/1z911/4z2294/40108z12/1042z23/4z23/24801z13/20040000000008z3",
      "8/40188z14/2z25/4z23/50188z12/406200020c4z16/44z299/4002z16/8z32/44196z11/4196",
      "z14/458z15/2c2c000302z23/4516z13/14580000000001160002c00000302z23/4002z16/8z48",
      "/4z12/2z55/411ez14/478z15/3c000007728z1035/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
