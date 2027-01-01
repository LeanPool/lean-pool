/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x6f4` for the tripleq29x6face4 case. -/
noncomputable def q29x6f4_part_0000 : Tree := (.leaf [o29x5099, o29x5052, o29x4949])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0001 : Tree := (.leaf [o29x4949,o29x6966,o29x5018,o29x6901])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0002 : Tree := (.leaf [o29x7029,o29x5018])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0003 : Tree := (.leaf [o29x6966])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0004 : Tree := (.split [o29x6916, o29x6923, o29x5104,
    o29x4959, o29x6950, o29x6967,
    o29x6963, o29x5066, o29x6951, o29x5143] q29x6f4_part_0000 q29x6f4_part_0001 q29x6f4_part_0002
    q29x6f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0005 : Tree := (.leaf [o29x4949, o29x5018, o29x6963,
    o29x6901])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0006 : Tree := (.leaf [o29x4949,o29x6901,o29x7034])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0007 : Tree := (.leaf [o29x4949,o29x7251,o29x6950])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0008 : Tree := (.leaf [o29x4949,o29x5225,o29x7034])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0009 : Tree := (.split [o29x6916, o29x6966, o29x6970,
    o29x6923, o29x5104, o29x4959, o29x6968, o29x6969,
   o29x6951, o29x5143] q29x6f4_part_0005 q29x6f4_part_0006 q29x6f4_part_0007 q29x6f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0010 : Tree := (.leaf [o29x5136, o29x5366,
   o29x5104, o29x6110])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0011 : Tree := (.leaf [o29x5136,o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0012 : Tree := (.leaf [o29x5136,o29x5366,o29x5104,o29x5783])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0013 : Tree := (.leaf [o29x5136,o29x5810])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0014 : Tree := (.split [o29x7029, o29x7275, o29x6916,
    o29x6988, o29x4959, o29x6950] q29x6f4_part_0010 q29x6f4_part_0011 q29x6f4_part_0012
    q29x6f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0015 : Tree := (.leaf [o29x5104, o29x4959, o29x6950])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0016 : Tree := (.leaf [o29x5629,o29x5104,o29x4959])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0017 : Tree := (.leaf [o29x5629,o29x6988,o29x6950])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0018 : Tree := (.leaf [o29x5629,o29x6950])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0019 : Tree := (.split [o29x7029, o29x5136, o29x5073,
    o29x6966, o29x6970, o29x6968, o29x6969, o29x5143] q29x6f4_part_0015 q29x6f4_part_0016
    q29x6f4_part_0017 q29x6f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0020 : Tree := (.split [o29x6946, o29x5006, o29x6948,
    o29x4942, o29x5007,
    o29x5010, o29x6949, o29x7268, o29x5011, o29x6917, o29x6918, o29x4945, o29x5017, o29x5210,
    o29x5407, o29x7047, o29x6925, o29x6889, o29x4960, o29x7458, o29x4963, o29x5031, o29x7159,
    o29x5032, o29x7236, o29x4977, o29x5064, o29x6936, o29x6965, o29x6940, o29x6941, o29x7294,
    o29x6085, o29x7248] q29x6f4_part_0004 q29x6f4_part_0009 q29x6f4_part_0014 q29x6f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0021 : Tree := (.leaf [o29x6918, o29x5104, o29x4959,
    o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0022 : Tree := (.leaf [o29x7010,o29x4959,o29x6944])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0023 : Tree := (.leaf [o29x6918,o29x5104,o29x4959,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0024 : Tree := (.leaf [o29x7010,o29x4959])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0025 : Tree := (.split [o29x6946, o29x6885, o29x4949,
    o29x5032, o29x5139, o29x7236, o29x6936, o29x7034, o29x6941,
   o29x6085, o29x6951] q29x6f4_part_0021 q29x6f4_part_0022 q29x6f4_part_0023 q29x6f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0027 : Tree := (.leaf [o29x5705,o29x7266])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0028 : Tree := (.leaf [o29x5705,o29x7266])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0029 : Tree := (.leaf [o29x7159,o29x5705])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0030 : Tree := (.split
    [o29x7007,o29x7044,o29x7010,o29x4949,o29x7008] q29x6f4_part_0026 q29x6f4_part_0027
    q29x6f4_part_0028 q29x6f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0031 : Tree := (.leaf [o29x7159, o29x7236, o29x7034])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0032 : Tree := (.leaf [o29x4949,o29x7236,o29x7459,o29x5705])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0033 : Tree := (.leaf [o29x7159,o29x7236,o29x5705])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0034 : Tree := (.leaf [o29x7459,o29x5705,o29x7266])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0035 : Tree := (.split [o29x6946, o29x7029, o29x6918,
    o29x7150, o29x6889, o29x4963, o29x7316, o29x5139,
   o29x6936, o29x6941, o29x6085] q29x6f4_part_0031 q29x6f4_part_0032 q29x6f4_part_0033
    q29x6f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0036 : Tree := (.leaf [o29x7029])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0038 : Tree := (.leaf [o29x7029])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0039 : Tree := (.leaf [o29x7029])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0040 : Tree := (.split
    [o29x6946,o29x7007,o29x7150,o29x7159,o29x5705,o29x7266] q29x6f4_part_0036 q29x6f4_part_0037
    q29x6f4_part_0038 q29x6f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0041 : Tree := (.split [o29x5006, o29x5236, o29x6948,
    o29x4942, o29x5007, o29x5136, o29x6915, o29x6949,
   o29x7030, o29x5073, o29x4945, o29x6966, o29x7039, o29x6921, o29x6970, o29x5355, o29x5210,
   o29x5407, o29x5225, o29x7047, o29x6922, o29x6923, o29x7031, o29x6925, o29x5108, o29x5029,
   o29x5110, o29x5981, o29x5031, o29x5089, o29x6894, o29x5356, o29x6895, o29x7148, o29x5457,
   o29x5083, o29x7042, o29x4977, o29x6968, o29x6969, o29x6965, o29x7101, o29x6981] q29x6f4_part_0025
    q29x6f4_part_0030 q29x6f4_part_0035 q29x6f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0042 : Tree := (.leaf [o29x6948, o29x4945, o29x5783])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0043 : Tree := (.leaf [o29x6948,o29x5136,o29x5011,o29x4945])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0044 : Tree := (.leaf [o29x5783,o29x5743])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0045 : Tree := (.leaf [o29x6948,o29x5629,o29x5743])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0046 : Tree := (.split [o29x4942, o29x6916, o29x6918,
    o29x6988, o29x4977, o29x5739,
   o29x6965, o29x4991, o29x5143] q29x6f4_part_0042 q29x6f4_part_0043 q29x6f4_part_0044
    q29x6f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0047 : Tree := (.leaf [o29x5011, o29x6916, o29x4945,
    o29x6988, o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0048 : Tree := (.leaf
    [o29x7030,o29x5073,o29x4945,o29x6969,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0049 : Tree := (.leaf [o29x6916,o29x6988,o29x5743,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0050 : Tree := (.leaf
    [o29x5073,o29x4945,o29x6988,o29x5743,o29x7459])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0051 : Tree := (.split [o29x6948, o29x4942, o29x5136,
    o29x5629, o29x6918, o29x6966, o29x4977, o29x6968,
   o29x6965, o29x6941] q29x6f4_part_0047 q29x6f4_part_0048 q29x6f4_part_0049 q29x6f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0052 : Tree := (.leaf [o29x7022, o29x7277, o29x5783])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0053 : Tree := (.leaf [o29x6948,o29x4942,o29x5629,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0054 : Tree := (.leaf
    [o29x7022,o29x6966,o29x7278,o29x7277,o29x5783,o29x7226])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0055 : Tree := (.leaf
    [o29x6948,o29x5629,o29x6966,o29x7278,o29x7277])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0056 : Tree := (.split [o29x6918, o29x5592, o29x6988,
    o29x6110, o29x7262, o29x5739, o29x5743, o29x7462,
   o29x7063, o29x5912] q29x6f4_part_0052 q29x6f4_part_0053 q29x6f4_part_0054 q29x6f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0057 : Tree := (.leaf [o29x4942, o29x5136, o29x6918,
    o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0058 : Tree := (.leaf [o29x5479,o29x4942,o29x5136,o29x7150])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0059 : Tree := (.leaf [o29x5479,o29x5592,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0060 : Tree := (.leaf [o29x5479,o29x5136,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0061 : Tree := (.split [o29x6948, o29x5629, o29x6966,
    o29x7278, o29x6988, o29x6110, o29x7071, o29x4977,
   o29x5739, o29x5743, o29x6965, o29x6054] q29x6f4_part_0057 q29x6f4_part_0058 q29x6f4_part_0059
    q29x6f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0062 : Tree := (.split [o29x6946, o29x5006, o29x7029,
    o29x5007, o29x6915, o29x7275, o29x5010, o29x6949,
   o29x7268, o29x7272, o29x5017, o29x5810, o29x6921, o29x5407, o29x6925, o29x6889, o29x5268,
   o29x7251, o29x4963, o29x5981, o29x7159, o29x7316, o29x6894, o29x5925, o29x6950, o29x5061,
   o29x7254, o29x7460, o29x6940, o29x7461, o29x7294, o29x6089, o29x6085, o29x7243, o29x5795,
   o29x5801, o29x5922] q29x6f4_part_0046 q29x6f4_part_0051 q29x6f4_part_0056 q29x6f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0063 : Tree := (.leaf [o29x7030, o29x6918,
   o29x7272])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0064 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0065 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0066 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0067 : Tree := (.split [o29x5006,
   o29x4942, o29x5007, o29x5010, o29x5073, o29x4945, o29x6923, o29x6925, o29x6889, o29x4963,
   o29x6894, o29x6936, o29x6969, o29x5705, o29x6941, o29x6085] q29x6f4_part_0063 q29x6f4_part_0064
    q29x6f4_part_0065 q29x6f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0068 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0069 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0070 : Tree := (.leaf [o29x6085])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0071 : Tree := (.leaf [o29x7300])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0072 : Tree := (.split
    [o29x5479,o29x5006,o29x4942,o29x7030,o29x5073,o29x5756,o29x6899] q29x6f4_part_0068
    q29x6f4_part_0069 q29x6f4_part_0070 q29x6f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0073 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0074 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0075 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0076 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0077 : Tree := (.split [o29x5479, o29x4942, o29x5136,
    o29x5756, o29x6980, o29x5194, o29x7327, o29x6089,
   o29x7329, o29x6085, o29x7134] q29x6f4_part_0073 q29x6f4_part_0074 q29x6f4_part_0075
    q29x6f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0078 : Tree := (.leaf [o29x5006, o29x4942])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0079 : Tree := (.leaf [o29x7463,o29x5426])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0080 : Tree := (.leaf [o29x4942,o29x7327])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0081 : Tree := (.leaf [o29x7272,o29x7398])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0082 : Tree := (.split [o29x5479, o29x7170, o29x5414,
    o29x5743, o29x7368, o29x6089, o29x7329, o29x6085,
   o29x5765, o29x6094] q29x6f4_part_0078 q29x6f4_part_0079 q29x6f4_part_0080 q29x6f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0083 : Tree := (.split [o29x6946, o29x6948, o29x7029,
    o29x6949, o29x7268, o29x5629, o29x6966, o29x7150,
   o29x6970, o29x5355, o29x5210, o29x7047, o29x5662, o29x7314, o29x5279, o29x5347, o29x7071,
   o29x5981, o29x5031, o29x7159, o29x7316, o29x7323, o29x5089, o29x4977, o29x6968, o29x7355,
   o29x5758, o29x7459, o29x6965, o29x6981, o29x6940, o29x7386, o29x5922] q29x6f4_part_0067
    q29x6f4_part_0072 q29x6f4_part_0077 q29x6f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0084 : Tree := (.split [o29x5072, o29x6072, o29x5809,
    o29x7035, o29x6919, o29x7452, o29x4948,
    o29x5137, o29x5016, o29x7064, o29x5020, o29x5726, o29x7321, o29x5054, o29x6955, o29x5428,
    o29x7453, o29x6975, o29x5027, o29x5413, o29x6958, o29x4964, o29x5269, o29x6893, o29x6928,
    o29x5082, o29x7126, o29x5937, o29x7454, o29x6076, o29x7147, o29x7359, o29x7181, o29x7455,
    o29x7456, o29x5438, o29x5060, o29x5041, o29x5406, o29x5752, o29x5740, o29x6933, o29x7249,
    o29x6934, o29x6935, o29x5942, o29x5803, o29x7457, o29x6937, o29x7330, o29x5360, o29x5049,
    o29x7358, o29x7244, o29x5050, o29x5960, o29x7166, o29x7339, o29x5824, o29x6128, o29x6081,
    o29x5948, o29x5860, o29x7245] q29x6f4_part_0020 q29x6f4_part_0041 q29x6f4_part_0062
    q29x6f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0085 : Tree := (.leaf [o29x5734, o29x7454])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0087 : Tree := (.leaf [o29x5054,o29x5734])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0088 : Tree := (.leaf [o29x5734,o29x7454])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0089 : Tree := (.split [o29x5006, o29x5072, o29x4942,
    o29x6971, o29x5031] q29x6f4_part_0085 q29x6f4_part_0086 q29x6f4_part_0087 q29x6f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0090 : Tree := (.leaf [o29x4942, o29x7043, o29x5188])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0091 : Tree := (.leaf [o29x5170,o29x7001,o29x7043,o29x7162])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0092 : Tree := (.leaf [o29x4942,o29x7043])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0093 : Tree := (.leaf [o29x5170,o29x7001,o29x7043,o29x7162])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0094 : Tree := (.split [o29x5479, o29x5007, o29x6971,
    o29x7156, o29x5775, o29x7105, o29x7151, o29x5435,
   o29x7167, o29x4980, o29x6912] q29x6f4_part_0090 q29x6f4_part_0091 q29x6f4_part_0092
    q29x6f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0096 : Tree := (.leaf [o29x5329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0097 : Tree := (.leaf [o29x5329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0098 : Tree := (.leaf [o29x5329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0099 : Tree := (.split
    [o29x5479,o29x5006,o29x5137,o29x5054,o29x5734,o29x7454] q29x6f4_part_0095 q29x6f4_part_0096
    q29x6f4_part_0097 q29x6f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0100 : Tree := (.leaf [o29x6971, o29x5775, o29x7454,
    o29x5435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0101 : Tree := (.leaf [o29x5054,o29x5775,o29x5435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0102 : Tree := (.leaf [o29x5734,o29x7454,o29x5435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0103 : Tree := (.leaf [o29x5054,o29x5775,o29x7454])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0104 : Tree := (.split [o29x5479, o29x5329, o29x5170,
    o29x5137, o29x7077, o29x5749, o29x5172, o29x7105,
   o29x7151, o29x7167, o29x6912] q29x6f4_part_0100 q29x6f4_part_0101 q29x6f4_part_0102
    q29x6f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0105 : Tree := (.split [o29x7007, o29x5236, o29x7010,
    o29x6948, o29x6885, o29x5136,
   o29x6915, o29x7030, o29x5073, o29x5617, o29x6919, o29x4948, o29x5232, o29x6995, o29x7446,
   o29x6966, o29x7039, o29x5210, o29x5225, o29x6922, o29x7008, o29x6923, o29x6955, o29x5428,
   o29x6975, o29x7468, o29x5347, o29x5110, o29x5981, o29x5429, o29x5415, o29x5338, o29x5441,
   o29x5082, o29x5937, o29x7108, o29x5189, o29x7154, o29x7240, o29x4995, o29x7160, o29x5220,
   o29x7358, o29x5947] q29x6f4_part_0089 q29x6f4_part_0094 q29x6f4_part_0099 q29x6f4_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0106 : Tree := (.leaf [o29x6971, o29x5435, o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0107 : Tree := (.leaf [o29x6994,o29x6971,o29x5754,o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0108 : Tree := (.leaf [o29x7039,o29x6971,o29x5435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0109 : Tree := (.leaf [o29x6971,o29x5557,o29x5719])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0110 : Tree := (.split [o29x5011, o29x4948, o29x5210,
    o29x7001, o29x7043, o29x5110, o29x4980, o29x7162, o29x5220,
   o29x5947] q29x6f4_part_0106 q29x6f4_part_0107 q29x6f4_part_0108 q29x6f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0111 : Tree := (.leaf [o29x6994, o29x6971, o29x5210,
    o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0112 : Tree := (.leaf [o29x6992,o29x6971,o29x7000])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0113 : Tree := (.leaf [o29x5210])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0114 : Tree := (.leaf [o29x5329,o29x6994])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0115 : Tree := (.split [o29x5011, o29x7001, o29x5110,
    o29x7090, o29x4980, o29x7162, o29x5188, o29x7182,
   o29x5754, o29x5719] q29x6f4_part_0111 q29x6f4_part_0112 q29x6f4_part_0113 q29x6f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0116 : Tree := (.leaf [o29x7268, o29x7001, o29x7043])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0117 : Tree := (.leaf [o29x7001,o29x7043,o29x5719])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0118 : Tree := (.leaf [o29x7268,o29x5719])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0119 : Tree := (.leaf [o29x7268,o29x7043,o29x5719])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0120 : Tree := (.split [o29x5329, o29x6915, o29x7030,
    o29x4948, o29x5210, o29x7162, o29x5220, o29x5947] q29x6f4_part_0116 q29x6f4_part_0117
    q29x6f4_part_0118 q29x6f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0121 : Tree := (.leaf [o29x6915,o29x7001])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0122 : Tree := (.leaf [o29x6915,o29x7361,o29x7379,o29x7001])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0123 : Tree := (.leaf [o29x6915,o29x7361])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0124 : Tree := (.leaf [o29x6915,o29x7361,o29x7001,o29x7346])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0125 : Tree := (.split
    [o29x5329,o29x5600,o29x5011,o29x7043,o29x5242,o29x5719] q29x6f4_part_0121 q29x6f4_part_0122
    q29x6f4_part_0123 q29x6f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0126 : Tree := (.split [o29x5479, o29x7007, o29x5236,
    o29x7010, o29x6885, o29x7088, o29x5161, o29x5170,
   o29x5629, o29x6916, o29x5617, o29x6919, o29x7169, o29x6995, o29x6966, o29x7077, o29x7008,
   o29x7156, o29x5054, o29x5428, o29x5172, o29x7116, o29x6102, o29x5347, o29x5775, o29x5441,
   o29x5937, o29x7151, o29x5612, o29x7167, o29x5620, o29x5382, o29x7358, o29x6912] q29x6f4_part_0110
    q29x6f4_part_0115 q29x6f4_part_0120 q29x6f4_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0127 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0128 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0129 : Tree := (.leaf [o29x6060])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0130 : Tree := (.leaf [o29x7167])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0131 : Tree := (.split [o29x6946,
   o29x7007, o29x7010, o29x7030, o29x5073, o29x7469, o29x5426] q29x6f4_part_0127 q29x6f4_part_0128
    q29x6f4_part_0129 q29x6f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0132 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0133 : Tree := (.leaf [o29x5170,o29x5073,o29x5549])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0134 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0135 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0136 : Tree := (.split [o29x7007, o29x7010, o29x6885,
    o29x7088, o29x7030, o29x6919, o29x7077, o29x5428,
   o29x5172, o29x5110, o29x5415, o29x7454, o29x7151, o29x7167, o29x6912, o29x5947] q29x6f4_part_0132
    q29x6f4_part_0133 q29x6f4_part_0134 q29x6f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0137 : Tree := (.leaf [o29x6899, o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0138 : Tree := (.leaf [o29x7007,o29x7010])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0139 : Tree := (.leaf [o29x5549,o29x6089])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0140 : Tree := (.leaf [o29x7010,o29x5741])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0141 : Tree := (.split [o29x6946, o29x5020, o29x6893,
    o29x7167, o29x5743, o29x7398, o29x7463, o29x7470,
   o29x7329, o29x5824] q29x6f4_part_0137 q29x6f4_part_0138 q29x6f4_part_0139 q29x6f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0142 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0143 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0144 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0145 : Tree := (.leaf [o29x7007])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0146 : Tree := (.split [o29x6946, o29x7010, o29x6915,
    o29x7167, o29x5741, o29x5743, o29x7398, o29x6104,
   o29x7463, o29x7469, o29x5992] q29x6f4_part_0142 q29x6f4_part_0143 q29x6f4_part_0144
    q29x6f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0147 : Tree := (.split [o29x5479, o29x5236, o29x5329,
    o29x7268, o29x5629, o29x5617, o29x4948, o29x5137,
   o29x7446, o29x6966, o29x5210, o29x7047, o29x6922, o29x7008, o29x4957, o29x5749, o29x5054,
   o29x6955, o29x5662, o29x7453, o29x5347, o29x7323, o29x6057, o29x5441, o29x5082, o29x5937,
   o29x5752, o29x7417, o29x5220, o29x7358, o29x6128, o29x5948, o29x6945] q29x6f4_part_0131
    q29x6f4_part_0136 q29x6f4_part_0141 q29x6f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0148 : Tree := (.leaf [o29x7030, o29x5073, o29x6919,
    o29x7162,
   o29x5947])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0149 : Tree := (.leaf
    [o29x5011,o29x6916,o29x6919,o29x5242,o29x7162])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0150 : Tree := (.leaf
    [o29x7030,o29x6919,o29x5242,o29x7329,o29x6128])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0151 : Tree := (.leaf [o29x5011,o29x5242,o29x7162,o29x7329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0152 : Tree := (.split [o29x5236, o29x7010, o29x6915,
    o29x5170, o29x7268, o29x5210,
   o29x5937, o29x7151, o29x5220, o29x7358] q29x6f4_part_0148 q29x6f4_part_0149 q29x6f4_part_0150
    q29x6f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0153 : Tree := (.leaf [o29x5236, o29x6915, o29x6916,
    o29x6919])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0154 : Tree := (.leaf [o29x5236,o29x6919,o29x7346])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0155 : Tree := (.leaf [o29x5236,o29x7268,o29x7329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0156 : Tree := (.leaf [o29x7346,o29x7329])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0157 : Tree := (.split [o29x7010, o29x5170, o29x5011,
    o29x5242, o29x5937, o29x7473, o29x7147, o29x7162,
   o29x7358] q29x6f4_part_0153 q29x6f4_part_0154 q29x6f4_part_0155 q29x6f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0158 : Tree := (.leaf [o29x6946, o29x7010, o29x6915,
    o29x5137])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0159 : Tree := (.leaf [o29x7010,o29x6915,o29x5170,o29x7162])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0160 : Tree := (.leaf [o29x6946,o29x6915,o29x7388])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0161 : Tree := (.leaf [o29x6946,o29x7387,o29x7388])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0162 : Tree := (.split [o29x5236, o29x7268, o29x5589,
    o29x5210, o29x7379, o29x4957, o29x5242, o29x6930,
   o29x7474, o29x7329, o29x7358, o29x7442] q29x6f4_part_0158 q29x6f4_part_0159 q29x6f4_part_0160
    q29x6f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0163 : Tree := (.leaf [o29x5236, o29x7010, o29x7268,
    o29x7162])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0164 : Tree := (.leaf [o29x5606,o29x5750,o29x7346])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0165 : Tree := (.leaf
    [o29x5236,o29x7268,o29x5589,o29x5210,o29x5750])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0166 : Tree := (.leaf
    [o29x5606,o29x5589,o29x5210,o29x5750,o29x7346,o29x5514])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0167 : Tree := (.split [o29x5170, o29x7387, o29x7379,
    o29x5242, o29x6020, o29x7474, o29x7473, o29x5283,
   o29x7388, o29x7329] q29x6f4_part_0163 q29x6f4_part_0164 q29x6f4_part_0165 q29x6f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0168 : Tree := (.split [o29x5479, o29x7007, o29x5329,
    o29x6885, o29x5600, o29x5136, o29x7088, o29x5629,
   o29x5617, o29x7169, o29x7361, o29x5232, o29x6995, o29x5549, o29x7077, o29x6922, o29x5749,
   o29x5054, o29x5428, o29x5172, o29x7032, o29x5557, o29x5415, o29x7471, o29x5441, o29x6024,
   o29x5612, o29x7472, o29x7167, o29x5741, o29x7398, o29x7356, o29x7417, o29x5866, o29x7352,
   o29x5719, o29x7443] q29x6f4_part_0152 q29x6f4_part_0157 q29x6f4_part_0162 q29x6f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0169 : Tree := (.split [o29x7044, o29x7342, o29x6914,
    o29x5628, o29x4945, o29x5162, o29x7183, o29x7170,
   o29x6100, o29x7150, o29x6970, o29x7036, o29x5024, o29x7019, o29x6888, o29x6925, o29x5279,
   o29x5108, o29x7353, o29x6891, o29x7159, o29x5952, o29x5089, o29x5430, o29x5414, o29x7464,
   o29x7384, o29x7385, o29x7359, o29x5060, o29x5234, o29x4977, o29x5230, o29x7112, o29x7465,
   o29x5064, o29x7348, o29x6934, o29x7355, o29x7152, o29x6097, o29x7459, o29x7368, o29x7466,
   o29x7467, o29x7113, o29x5705, o29x6965, o29x7164, o29x4991, o29x5803, o29x5045, o29x5625,
   o29x6981, o29x7157, o29x5049, o29x7445, o29x7386, o29x7382, o29x5444, o29x5745, o29x7166,
   o29x7383, o29x6080] q29x6f4_part_0105 q29x6f4_part_0126 q29x6f4_part_0147 q29x6f4_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0170 : Tree := (.leaf [o29x7022, o29x6918, o29x6925])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0171 : Tree := (.leaf [o29x6918,o29x6925])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0172 : Tree := (.leaf [o29x7022,o29x6918,o29x6925])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0173 : Tree := (.leaf [o29x7022,o29x5783,o29x5752])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0174 : Tree := (.split [o29x5006, o29x6919, o29x5016,
   o29x7125, o29x5576, o29x7330] q29x6f4_part_0170 q29x6f4_part_0171 q29x6f4_part_0172
    q29x6f4_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0175 : Tree := (.leaf [o29x5006,
   o29x4948, o29x6925, o29x5576])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0176 : Tree := (.leaf [o29x5006,o29x4948,o29x7150])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0177 : Tree := (.leaf [o29x5779,o29x6980,o29x5576])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0178 : Tree := (.leaf [o29x4948,o29x5649,o29x5779,o29x5576])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0179 : Tree := (.split [o29x5016, o29x6972, o29x5752,
    o29x7355, o29x7330, o29x7331, o29x7134] q29x6f4_part_0175 q29x6f4_part_0176 q29x6f4_part_0177
    q29x6f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0180 : Tree := (.leaf [o29x7125,
   o29x6980])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0181 : Tree := (.leaf [o29x5703,o29x6980,o29x7330])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0182 : Tree := (.leaf [o29x5797,o29x5703,o29x7440])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0183 : Tree := (.leaf [o29x5797,o29x5703,o29x7440])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0184 : Tree := (.split [o29x7022, o29x5779, o29x6887,
    o29x5783, o29x5752, o29x5576, o29x7331] q29x6f4_part_0180 q29x6f4_part_0181 q29x6f4_part_0182
    q29x6f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0185 : Tree := (.leaf [o29x6887,o29x7330,o29x7331])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0186 : Tree := (.leaf [o29x5648,o29x6887,o29x6972])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0187 : Tree := (.leaf [o29x5648,o29x6887])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0188 : Tree := (.leaf [o29x5648])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0189 : Tree := (.split
    [o29x5649,o29x5779,o29x5752,o29x5703,o29x5576] q29x6f4_part_0185 q29x6f4_part_0186
    q29x6f4_part_0187 q29x6f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0190 : Tree := (.split [o29x6946, o29x7029, o29x6914,
    o29x7035, o29x6915,
   o29x7275, o29x5010, o29x6949, o29x5629, o29x7272, o29x5726, o29x7269, o29x7321, o29x6955,
   o29x4963, o29x7232, o29x6110, o29x7159, o29x7262, o29x5421, o29x5041, o29x6950, o29x5740,
   o29x6115, o29x6089, o29x7063, o29x6095, o29x5922] q29x6f4_part_0174 q29x6f4_part_0179
    q29x6f4_part_0184 q29x6f4_part_0189)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0191 : Tree := (.leaf [o29x4963, o29x7331])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0192 : Tree := (.leaf [o29x5648,o29x4977])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0193 : Tree := (.leaf [o29x5648,o29x4963])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0194 : Tree := (.leaf [o29x5648,o29x7170,o29x7445])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0195 : Tree := (.split [o29x5010, o29x4948, o29x5016,
   o29x7269, o29x6972, o29x6922, o29x7321, o29x6955, o29x5279, o29x7262, o29x6950, o29x5740,
   o29x7481, o29x7134, o29x5922] q29x6f4_part_0191 q29x6f4_part_0192 q29x6f4_part_0193
    q29x6f4_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0196 : Tree := (.leaf [o29x5740, o29x5922])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0197 : Tree := (.leaf [o29x7398,o29x7388,o29x6935])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0198 : Tree := (.leaf [o29x5740,o29x7382])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0199 : Tree := (.leaf [o29x7398,o29x7382])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0200 : Tree := (.split [o29x5010, o29x5617, o29x5648,
    o29x4948, o29x7170, o29x6972, o29x6955, o29x5279,
   o29x5269, o29x5414, o29x7368, o29x7445, o29x7244, o29x5948] q29x6f4_part_0196 q29x6f4_part_0197
    q29x6f4_part_0198 q29x6f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0201 : Tree := (.leaf [o29x4948, o29x6972, o29x5576])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0202 : Tree := (.leaf
    [o29x5617,o29x4948,o29x7170,o29x6972,o29x5279,o29x7481,o29x7445])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0203 : Tree := (.leaf [o29x5576,o29x5904,o29x7445])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0204 : Tree := (.leaf [o29x7170,o29x5549,o29x5576,o29x7445])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0205 : Tree := (.split [o29x5010, o29x5648, o29x5779,
    o29x7269, o29x7321, o29x6955, o29x7262, o29x6950,
   o29x5740, o29x7482, o29x6119] q29x6f4_part_0201 q29x6f4_part_0202 q29x6f4_part_0203
    q29x6f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0206 : Tree := (.leaf [o29x5617, o29x7269])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0207 : Tree := (.leaf [o29x5617,o29x5741,o29x7398,o29x7483])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0208 : Tree := (.leaf [o29x7269,o29x5576])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0209 : Tree := (.leaf [o29x5617,o29x7345,o29x5741,o29x7483])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0210 : Tree := (.split [o29x5600, o29x5648, o29x7183,
    o29x7170, o29x5549, o29x5279, o29x5414, o29x7262,
   o29x5740, o29x7388, o29x7482, o29x7445, o29x7382, o29x5829] q29x6f4_part_0206 q29x6f4_part_0207
    q29x6f4_part_0208 q29x6f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0211 : Tree := (.split [o29x6946, o29x7029, o29x6914,
    o29x7035, o29x7275, o29x6949, o29x5629, o29x7272,
   o29x5649, o29x5210, o29x5726, o29x7314, o29x7453, o29x7071, o29x6893, o29x5752, o29x6115,
   o29x7355, o29x7480, o29x6089, o29x5765, o29x5755] q29x6f4_part_0195 q29x6f4_part_0200
    q29x6f4_part_0205 q29x6f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0212 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0213 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0214 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0215 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0216 : Tree := (.split [o29x6946, o29x6914, o29x7022,
    o29x5629, o29x7321, o29x6095] q29x6f4_part_0212 q29x6f4_part_0213 q29x6f4_part_0214
    q29x6f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0217 : Tree := (.leaf [o29x6914,o29x7022])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0218 : Tree := (.leaf [o29x6914])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0219 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0220 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0221 : Tree := (.split
    [o29x6946,o29x5629,o29x5648,o29x5649,o29x7321,o29x7378] q29x6f4_part_0217 q29x6f4_part_0218
    q29x6f4_part_0219 q29x6f4_part_0220)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0222 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0223 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0224 : Tree := (.split [o29x7029, o29x7035, o29x6915,
    o29x7275, o29x5010, o29x7268, o29x5544, o29x7484,
   o29x7272, o29x5725, o29x5210, o29x5726, o29x5779, o29x7269, o29x5797, o29x5495, o29x7314,
   o29x7251, o29x5030, o29x6110, o29x7235, o29x5732, o29x7262, o29x5672, o29x5398, o29x7024,
   o29x6113, o29x7310, o29x7485, o29x5736, o29x6950, o29x7486, o29x5739, o29x5752, o29x5740,
   o29x6115, o29x5703, o29x7327, o29x6900, o29x5904, o29x7440, o29x7441, o29x7487, o29x6119]
    q29x6f4_part_0216 q29x6f4_part_0221 q29x6f4_part_0222 q29x6f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0225 : Tree := (.leaf [o29x6914, o29x6949, o29x5904])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0226 : Tree := (.leaf [o29x6914,o29x6949,o29x5775,o29x5741])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0227 : Tree := (.leaf [o29x7486,o29x5741,o29x5904,o29x7487])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0228 : Tree := (.leaf [o29x6111,o29x5741,o29x5904])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0229 : Tree := (.split [o29x7029, o29x5629, o29x7170,
    o29x7269,
   o29x6893, o29x7327, o29x6900, o29x7445, o29x7491] q29x6f4_part_0225 q29x6f4_part_0226
    q29x6f4_part_0227 q29x6f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0231 : Tree := (.leaf [o29x7345,o29x7466])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0232 : Tree := (.leaf [o29x7466])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0233 : Tree := (.leaf [o29x7345,o29x5480])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0234 : Tree := (.split [o29x7029, o29x5600, o29x5629,
    o29x7170, o29x5549, o29x6111, o29x6893, o29x5741,
   o29x6900, o29x7445] q29x6f4_part_0230 q29x6f4_part_0231 q29x6f4_part_0232 q29x6f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0235 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0236 : Tree := (.leaf [o29x7029, o29x6900])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0237 : Tree := (.leaf [o29x7345,o29x5549,o29x7040])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0238 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0239 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0240 : Tree := (.split [o29x5600, o29x7170, o29x5602,
    o29x5225, o29x6111, o29x5775, o29x7492, o29x7493,
   o29x7466] q29x6f4_part_0236 q29x6f4_part_0237 q29x6f4_part_0238 q29x6f4_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0241 : Tree := (.split [o29x6946, o29x7035, o29x7275,
    o29x5648, o29x7484, o29x7183, o29x7272, o29x5649,
   o29x5210, o29x5726, o29x5779, o29x5024, o29x7177, o29x7353, o29x6020, o29x7235, o29x5732,
   o29x7378, o29x7262, o29x5603, o29x6950, o29x7488, o29x7489, o29x5752, o29x5740, o29x5044,
   o29x7490, o29x5745, o29x6119, o29x5755] q29x6f4_part_0229 q29x6f4_part_0234 q29x6f4_part_0235
    q29x6f4_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0242 : Tree := (.split [o29x5479, o29x7044, o29x7342,
    o29x5589, o29x5590, o29x7452, o29x7361, o29x7475,
   o29x6966, o29x7039, o29x7476, o29x5020, o29x7246, o29x7379, o29x4957, o29x5662, o29x6974,
   o29x7277, o29x5750, o29x6086, o29x5870, o29x5027, o29x6960, o29x7322, o29x6976, o29x5031,
   o29x7316, o29x7323, o29x6057, o29x7477, o29x5768, o29x7478, o29x5883, o29x6076, o29x7479,
   o29x7247, o29x7455, o29x5925, o29x7449, o29x5406, o29x5756, o29x6933, o29x7249, o29x5043,
   o29x5743, o29x5120, o29x5758, o29x7335, o29x7329, o29x6085, o29x7243, o29x5068, o29x5959,
   o29x5801, o29x5860, o29x5912] q29x6f4_part_0190 q29x6f4_part_0211 q29x6f4_part_0224
    q29x6f4_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0243 : Tree := (.leaf [o29x6089, o29x6080, o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0244 : Tree := (.leaf [o29x7417,o29x7382])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0245 : Tree := (.leaf [o29x5740,o29x6089])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0246 : Tree := (.leaf [o29x5740,o29x7382])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0247 : Tree := (.split [o29x7088, o29x6949, o29x7059,
    o29x7476, o29x6970, o29x5020, o29x6888, o29x7453, o29x5089,
   o29x6893, o29x5406, o29x5230, o29x7355, o29x5824] q29x6f4_part_0243 q29x6f4_part_0244
    q29x6f4_part_0245 q29x6f4_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0248 : Tree := (.leaf [o29x7476,
   o29x5406])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0249 : Tree := (.leaf [o29x7077,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0250 : Tree := (.leaf [o29x7476,o29x5020,o29x5406])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0251 : Tree := (.leaf [o29x7476,o29x7077])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0252 : Tree := (.split [o29x7088, o29x7059, o29x5286,
    o29x6970, o29x7036, o29x7453, o29x5981, o29x5952,
   o29x5089, o29x6020, o29x6104, o29x7417, o29x7382, o29x5719, o29x7499] q29x6f4_part_0248
    q29x6f4_part_0249 q29x6f4_part_0250 q29x6f4_part_0251)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0253 : Tree := (.leaf [o29x6949, o29x5043, o29x6089,
   o29x7500])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0254 : Tree := (.leaf [o29x6949,o29x5286])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0255 : Tree := (.leaf [o29x6949,o29x5779,o29x5043,o29x7243])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0256 : Tree := (.leaf [o29x5286,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0257 : Tree := (.split [o29x7275, o29x7272, o29x7476,
    o29x5020, o29x5726, o29x7453, o29x6020, o29x6893,
   o29x5406, o29x5740, o29x7482, o29x7382, o29x5829] q29x6f4_part_0253 q29x6f4_part_0254
    q29x6f4_part_0255 q29x6f4_part_0256)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0258 : Tree := (.leaf [o29x6949, o29x6970, o29x5020,
    o29x7453, o29x5406,
   o29x7499])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0259 : Tree := (.leaf [o29x7059,o29x6970,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0260 : Tree := (.leaf [o29x7272,o29x5020,o29x5406,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0261 : Tree := (.leaf [o29x5406,o29x7415,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0262 : Tree := (.split [o29x7088, o29x7345, o29x5286,
    o29x7476, o29x5952, o29x5089, o29x6020, o29x7501,
   o29x7382, o29x5719, o29x5829] q29x6f4_part_0258 q29x6f4_part_0259 q29x6f4_part_0260
    q29x6f4_part_0261)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0263 : Tree := (.split [o29x5479, o29x5329, o29x5809,
    o29x5628, o29x5600,
   o29x7268, o29x5617, o29x7475, o29x7183, o29x6966, o29x5549, o29x4957, o29x5279, o29x6057,
   o29x5414, o29x7398, o29x7470, o29x7335, o29x7386, o29x7038, o29x5948, o29x6103] q29x6f4_part_0247
    q29x6f4_part_0252 q29x6f4_part_0257 q29x6f4_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0264 : Tree := (.leaf [o29x7007, o29x5137, o29x6970])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0265 : Tree := (.leaf [o29x7007,o29x6970,o29x5428,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0266 : Tree := (.leaf [o29x7475,o29x7345,o29x6970,o29x7435])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0267 : Tree := (.leaf [o29x7345,o29x7435,o29x5992])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0268 : Tree := (.split [o29x5098, o29x7059, o29x5064,
    o29x6104, o29x5364, o29x7386,
   o29x5948] q29x6f4_part_0264 q29x6f4_part_0265 q29x6f4_part_0266 q29x6f4_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0269 : Tree := (.leaf [o29x5170,o29x5428])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0270 : Tree := (.leaf [o29x5606,o29x5170,o29x5428])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0271 : Tree := (.leaf [o29x5606,o29x7346,o29x7386])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0272 : Tree := (.leaf [o29x5606,o29x5170,o29x5428])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0273 : Tree := (.split
    [o29x7007,o29x4945,o29x5098,o29x6023,o29x5064,o29x7435] q29x6f4_part_0269 q29x6f4_part_0270
    q29x6f4_part_0271 q29x6f4_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0274 : Tree := (.leaf [o29x5098,o29x7059,o29x7476])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0275 : Tree := (.leaf [o29x5098,o29x5064,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0276 : Tree := (.leaf [o29x7476])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0277 : Tree := (.leaf [o29x5098,o29x7476])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0278 : Tree := (.split
    [o29x7475,o29x7345,o29x7386,o29x7435,o29x7271] q29x6f4_part_0274 q29x6f4_part_0275
    q29x6f4_part_0276 q29x6f4_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0279 : Tree := (.leaf [o29x5064,
   o29x7271, o29x5992])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0280 : Tree := (.leaf [o29x6023,o29x5064,o29x5992])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0281 : Tree := (.leaf [o29x7114,o29x7326,o29x7271])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0282 : Tree := (.leaf [o29x7114,o29x7326,o29x7271])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0283 : Tree := (.split [o29x5606, o29x5098, o29x7345,
    o29x7346, o29x5364, o29x7386, o29x7435] q29x6f4_part_0279 q29x6f4_part_0280 q29x6f4_part_0281
    q29x6f4_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0284 : Tree := (.split [o29x5479, o29x5329, o29x5809,
    o29x5628, o29x5600, o29x5136, o29x7088, o29x7268,
   o29x5617, o29x7183, o29x6995, o29x5286, o29x7077, o29x7379, o29x5977, o29x5054, o29x5952,
   o29x5089, o29x6020, o29x5283, o29x7415, o29x7398, o29x7417, o29x7439, o29x7038, o29x7382,
   o29x5719, o29x7383] q29x6f4_part_0268 q29x6f4_part_0273 q29x6f4_part_0278 q29x6f4_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0285 : Tree := (.leaf [o29x5779, o29x6081])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0286 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0287 : Tree := (.leaf [o29x5779,o29x7235])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0288 : Tree := (.leaf [o29x6081])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0289 : Tree := (.split [o29x5329, o29x7275, o29x7268,
    o29x7272,
   o29x5020, o29x6976, o29x5414, o29x5406, o29x5120, o29x7243] q29x6f4_part_0285 q29x6f4_part_0286
    q29x6f4_part_0287 q29x6f4_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0290 : Tree := (.leaf [o29x5809, o29x5617, o29x7236,
    o29x7243])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0291 : Tree := (.leaf [o29x5809,o29x5617,o29x7415])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0292 : Tree := (.leaf [o29x6976,o29x7415,o29x7243])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0293 : Tree := (.leaf [o29x7505,o29x7415,o29x7243,o29x7506])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0294 : Tree := (.split [o29x5329, o29x7268, o29x5286,
    o29x5020, o29x5414, o29x5406, o29x7504, o29x5190,
   o29x5478] q29x6f4_part_0290 q29x6f4_part_0291 q29x6f4_part_0292 q29x6f4_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0295 : Tree := (.leaf [o29x7272, o29x5779, o29x5120])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0296 : Tree := (.leaf [o29x5329,o29x5120])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0297 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0298 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0299 : Tree := (.split [o29x7275, o29x7484, o29x7039,
    o29x5020, o29x6976, o29x7236, o29x5406, o29x7507,
   o29x7508] q29x6f4_part_0295 q29x6f4_part_0296 q29x6f4_part_0297 q29x6f4_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0300 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0301 : Tree := (.split [o29x5479, o29x5628, o29x5600,
    o29x7475, o29x7183, o29x6966, o29x7345, o29x5602,
   o29x7476, o29x5549, o29x5726, o29x6086, o29x5027, o29x6958, o29x6020, o29x7378, o29x7262,
   o29x6929, o29x5480, o29x5603, o29x7501, o29x7502, o29x7249, o29x7503, o29x7335, o29x6983,
   o29x7386, o29x7382, o29x5719, o29x6090] q29x6f4_part_0289 q29x6f4_part_0294 q29x6f4_part_0299
    q29x6f4_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0302 : Tree := (.leaf [o29x5809])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0303 : Tree := (.leaf [o29x5809,o29x5606])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0304 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0305 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0306 : Tree := (.split [o29x5479, o29x7268, o29x7475,
    o29x7476, o29x5952, o29x5603] q29x6f4_part_0302 q29x6f4_part_0303 q29x6f4_part_0304
    q29x6f4_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0307 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0308 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0309 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0310 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0311 : Tree := (.split
    [o29x5479,o29x5809,o29x5606,o29x7268,o29x5952,o29x7439] q29x6f4_part_0307 q29x6f4_part_0308
    q29x6f4_part_0309 q29x6f4_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0312 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0313 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0314 : Tree := (.split [o29x5329, o29x5628, o29x5600,
    o29x5136, o29x5333, o29x5629, o29x7412, o29x7183,
   o29x6966, o29x7345, o29x5286, o29x7187, o29x5602, o29x5549, o29x7379, o29x5557, o29x7405,
   o29x7114, o29x7189, o29x6057, o29x6020, o29x6929, o29x5480, o29x7505, o29x7501, o29x7324,
   o29x5739, o29x7326, o29x7415, o29x7509, o29x6025, o29x7510, o29x5631, o29x7419, o29x5710,
   o29x7511, o29x7442, o29x7386, o29x7038, o29x7382, o29x5719, o29x7506, o29x5190, o29x7271,
   o29x5478] q29x6f4_part_0306 q29x6f4_part_0311 q29x6f4_part_0312 q29x6f4_part_0313)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0315 : Tree := (.split [o29x6946, o29x5072, o29x6072,
    o29x5648, o29x7170, o29x7494, o29x7278, o29x5810,
   o29x6100, o29x5649, o29x5210, o29x5225, o29x6111, o29x5551, o29x7008, o29x5749, o29x5662,
   o29x7314, o29x6121, o29x7277, o29x5750, o29x7177, o29x7353, o29x6959, o29x5475, o29x5993,
   o29x6110, o29x7071, o29x7323, o29x7495, o29x7167, o29x5741, o29x7496, o29x5743, o29x7356,
   o29x7388, o29x7152, o29x7497, o29x6051, o29x6124, o29x7164, o29x7357, o29x5625, o29x7498,
   o29x6939, o29x7483, o29x7329, o29x7445, o29x7469, o29x5444, o29x5745, o29x7352, o29x6125,
   o29x5755, o29x7040, o29x6945] q29x6f4_part_0263 q29x6f4_part_0284 q29x6f4_part_0301
    q29x6f4_part_0314)
/-- Generated certificate helper. -/
noncomputable def q29x6f4_part_0316 : Tree := (.split [] q29x6f4_part_0084 q29x6f4_part_0169
    q29x6f4_part_0242 q29x6f4_part_0315)

/-- Generated certificate tree. -/
noncomputable def q29x6f4 : Tree := q29x6f4_part_0316
theorem okq29x6f4 : (covered 29 dirs29 (3, 0, 1) (0, 0, 1) (1, 1, 0) q29x6f4 |||
  (sunMask% [
      "8z413/308z13/40001z2503/20200001z281/8c01z15/3014z13/5z157/2z251/2828z30/a0004",
      "z286/1804z17/804002z1027/1z154/1040000002z162/10106z42/102z22/4z254/482z46/104",
      "0000000008z167/324z35/250080000000014z128/2z28/200000c00001200004z148/8z115/1z",
      "11/cz31/1000002z21/242z11/8z10/300040000004z10/22804090000001z25/400103z18/81z",
      "23/8z49/9z33/2z44/1z26/102z22/80001200010000000008z59/a000200000003000002z11/4",
      "01000010000000208z30/1400000000028002z27/400802000004000012800008z46/1008z85/4",
      "z85/14z12/8z63/5z58/4z26/80004000000000148210004008z19/818z12/2z12/1z49/600000",
      "008404z17/400001z23/818008z21/20000000008228z15/201200101200002400000000230000",
      "00004600018z11/4002z931/2401z40/802z542/2z136/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
