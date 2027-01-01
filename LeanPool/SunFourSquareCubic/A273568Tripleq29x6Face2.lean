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


/-- Subdivision tree `q29x6f2` for the tripleq29x6face2 case. -/
noncomputable def q29x6f2Part0000 : Tree := (.leaf [o29x6948, o29x4949])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0001 : Tree := (.leaf [o29x4949,o29x7250])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0002 : Tree := (.leaf [o29x5366,o29x7251])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0003 : Tree := (.leaf [o29x6948,o29x5366])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0004 : Tree := (.split [o29x6946,
    o29x6947, o29x5099, o29x5052, o29x5726, o29x6890, o29x7249, o29x5803, o29x6908, o29x6910]
    q29x6f2Part0000 q29x6f2Part0001 q29x6f2Part0002 q29x6f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0005 : Tree := (.leaf [o29x6947])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0008 : Tree := (.leaf [o29x6947])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0009 : Tree := (.split
    [o29x6946,o29x6964,o29x5099,o29x5053,o29x5726,o29x7250] q29x6f2Part0005 q29x6f2Part0006
    q29x6f2Part0007 q29x6f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0010 : Tree := (.leaf [o29x7251])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0011 : Tree := (.leaf [o29x7250])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0012 : Tree := (.leaf [o29x7251,o29x7252])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0013 : Tree := (.leaf [o29x7029])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0014 : Tree := (.split
    [o29x6946,o29x6964,o29x6947,o29x5099,o29x5726] q29x6f2Part0010 q29x6f2Part0011
    q29x6f2Part0012 q29x6f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0015 : Tree := (.leaf [o29x7029, o29x5053, o29x6890,
    o29x7254])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0016 : Tree := (.leaf [o29x5099,o29x5052,o29x5163])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0017 : Tree := (.leaf [o29x7029,o29x5052,o29x5053,o29x7254])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0018 : Tree := (.leaf [o29x7029,o29x5053,o29x7254])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0019 : Tree := (.split [o29x6946, o29x6947, o29x5366,
    o29x5210, o29x5726, o29x7251, o29x7253, o29x5803,
   o29x6910] q29x6f2Part0015 q29x6f2Part0016 q29x6f2Part0017 q29x6f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0020 : Tree := (.split [o29x5006, o29x4942,
    o29x5007, o29x6949, o29x5011, o29x6916, o29x4945, o29x6919, o29x7109, o29x4947, o29x4948,
    o29x5137, o29x6921, o29x5407, o29x7246, o29x5798, o29x6924, o29x5024, o29x5104, o29x6925,
    o29x4959, o29x6889, o29x6959, o29x5027, o29x6926, o29x4963, o29x5031, o29x7159, o29x4964,
    o29x6928, o29x6929, o29x5937, o29x5356, o29x7147, o29x7247, o29x4977, o29x6933, o29x6963,
    o29x6898, o29x6934, o29x6936, o29x4991, o29x6937, o29x6907, o29x6941, o29x6942, o29x5048,
    o29x5049, o29x7248, o29x5050, o29x5948, o29x5801, o29x6944, o29x6945] q29x6f2Part0004
    q29x6f2Part0009 q29x6f2Part0014 q29x6f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0021 : Tree := (.leaf [o29x6920,
   o29x7246, o29x5024, o29x5937, o29x5199, o29x6937, o29x6954])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0022 : Tree := (.leaf
    [o29x6948,o29x5150,o29x5199,o29x6937,o29x6954,o29x6984])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0023 : Tree := (.leaf [o29x5586,o29x5937,o29x7252,o29x6954])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0024 : Tree := (.leaf
    [o29x5586,o29x6949,o29x5210,o29x7252,o29x6937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0025 : Tree := (.split [o29x6885, o29x6956,
   o29x4956, o29x6890, o29x7147, o29x6942, o29x5048, o29x7248, o29x6911] q29x6f2Part0021
    q29x6f2Part0022 q29x6f2Part0023 q29x6f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0026 : Tree := (.leaf [o29x6993, o29x6942])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0027 : Tree := (.leaf [o29x6993,o29x6996])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0028 : Tree := (.leaf [o29x6993])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0029 : Tree := (.leaf [o29x5586])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0030 : Tree := (.split [o29x6948, o29x7029, o29x6885,
    o29x7013, o29x5150, o29x6925, o29x7015, o29x5199,
   o29x5048] q29x6f2Part0026 q29x6f2Part0027 q29x6f2Part0028 q29x6f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0031 : Tree := (.leaf [o29x7109,
   o29x6890, o29x5948])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0032 : Tree := (.leaf [o29x6948,o29x6885,o29x7127])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0033 : Tree := (.leaf [o29x7256,o29x7015,o29x5948])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0034 : Tree := (.leaf [o29x5937,o29x5948])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0035 : Tree := (.split [o29x5586, o29x7029, o29x5150,
    o29x7255, o29x7252, o29x5857, o29x5048] q29x6f2Part0031 q29x6f2Part0032 q29x6f2Part0033
    q29x6f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0036 : Tree := (.leaf [o29x6946, o29x5726])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0037 : Tree := (.leaf [o29x7029,o29x7109,o29x7255])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0038 : Tree := (.leaf [o29x7029,o29x7109,o29x7255])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0039 : Tree := (.leaf [o29x6946,o29x5726])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0040 : Tree := (.split [o29x5586, o29x6949, o29x6890,
    o29x7256, o29x5937, o29x7252, o29x5048, o29x5948,
   o29x6945] q29x6f2Part0036 q29x6f2Part0037 q29x6f2Part0038 q29x6f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0041 : Tree := (.split [o29x6964, o29x5006, o29x5099,
    o29x4942, o29x5007, o29x7022, o29x5204, o29x5011,
   o29x6916, o29x4945, o29x6919, o29x6921, o29x6924, o29x4959, o29x6086, o29x5163, o29x5031,
   o29x7159, o29x6929, o29x7250, o29x5356, o29x7023, o29x5821, o29x5176, o29x6907, o29x5807,
   o29x6941, o29x7025, o29x7027, o29x6909, o29x5050, o29x6944] q29x6f2Part0025 q29x6f2Part0030
    q29x6f2Part0035 q29x6f2Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0042 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0043 : Tree := (.leaf [o29x4945,o29x7255])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0044 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0045 : Tree := (.leaf [o29x6946])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0046 : Tree := (.split [o29x5006, o29x6916, o29x7250,
    o29x5937, o29x6907, o29x5807] q29x6f2Part0042 q29x6f2Part0043 q29x6f2Part0044
    q29x6f2Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0047 : Tree := (.leaf [o29x4945, o29x4959])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0048 : Tree := (.leaf [o29x4945,o29x7261,o29x5449])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0049 : Tree := (.leaf [o29x5830,o29x7262,o29x7261,o29x5937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0050 : Tree := (.leaf [o29x7262,o29x7261,o29x5937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0051 : Tree := (.split [o29x5006, o29x6916, o29x7250,
    o29x7255, o29x7260, o29x7098, o29x6907, o29x5807] q29x6f2Part0047 q29x6f2Part0048
    q29x6f2Part0049 q29x6f2Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0052 : Tree := (.leaf [o29x5006, o29x7267,
   o29x7098])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0053 : Tree := (.leaf [o29x5006,o29x7098,o29x5906,o29x5841])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0054 : Tree := (.leaf
    [o29x5541,o29x5587,o29x7143,o29x5370,o29x5603,o29x5772])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0055 : Tree := (.leaf [o29x6946,o29x5370])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0056 : Tree := (.split [o29x7013, o29x7263, o29x7262,
    o29x7261, o29x7250, o29x5937, o29x7260, o29x5940,
   o29x7264, o29x5832, o29x7265, o29x7266, o29x5877, o29x5807] q29x6f2Part0052 q29x6f2Part0053
    q29x6f2Part0054 q29x6f2Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0057 : Tree := (.leaf [o29x6946,o29x5006,o29x6947])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0058 : Tree := (.split [o29x6964, o29x5586, o29x5099,
    o29x7029, o29x4942, o29x5007, o29x7022, o29x5204,
   o29x6949, o29x7246, o29x6924, o29x6959, o29x7257, o29x7159, o29x7258, o29x7256, o29x6929,
   o29x5821, o29x5176, o29x5199, o29x7252, o29x6941, o29x5048, o29x5824, o29x7259, o29x6095,
   o29x5948] q29x6f2Part0046 q29x6f2Part0051 q29x6f2Part0056 q29x6f2Part0057)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0059 : Tree := (.leaf [o29x4945,
   o29x4959, o29x6975, o29x5064])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0060 : Tree := (.leaf
    [o29x4945,o29x5053,o29x5104,o29x4959,o29x6910])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0061 : Tree := (.leaf [o29x7059,o29x5592,o29x4959,o29x5743])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0062 : Tree := (.leaf [o29x5592,o29x6975,o29x5064,o29x5743])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0063 : Tree := (.split [o29x4942, o29x7035, o29x6916,
    o29x6919, o29x7272,
   o29x5269, o29x4977, o29x5752, o29x7254, o29x6934, o29x5942, o29x6937] q29x6f2Part0059
    q29x6f2Part0060 q29x6f2Part0061 q29x6f2Part0062)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0064 : Tree := (.leaf [o29x5099, o29x5052, o29x7254,
    o29x6937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0065 : Tree := (.leaf [o29x6964,o29x5099])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0066 : Tree := (.leaf [o29x6964,o29x5099])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0067 : Tree := (.leaf [o29x5592,o29x5104,o29x7254,o29x6937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0068 : Tree := (.split [o29x4942, o29x6916, o29x6919,
    o29x7059, o29x5053, o29x4959, o29x4977, o29x7273,
   o29x6934, o29x5942] q29x6f2Part0064 q29x6f2Part0065 q29x6f2Part0066 q29x6f2Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0069 : Tree := (.leaf [o29x7275, o29x6916, o29x7059,
   o29x5942, o29x6937])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0070 : Tree := (.leaf [o29x6964,o29x7276])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0071 : Tree := (.leaf [o29x6964,o29x7276,o29x5865])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0072 : Tree := (.leaf
    [o29x7275,o29x7277,o29x5942,o29x5865,o29x5972])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0073 : Tree := (.split [o29x7035, o29x6919, o29x7272,
    o29x5592, o29x7274, o29x5269, o29x7262, o29x7261,
   o29x7254, o29x5743, o29x6934, o29x7226, o29x5912] q29x6f2Part0069 q29x6f2Part0070
    q29x6f2Part0071 q29x6f2Part0072)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0074 : Tree := (.leaf [o29x6975,
   o29x5752, o29x7063])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0075 : Tree := (.leaf [o29x6916,o29x7274,o29x5752])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0076 : Tree := (.leaf [o29x7277,o29x7274,o29x7063])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0077 : Tree := (.leaf
    [o29x7278,o29x7277,o29x6975,o29x7274,o29x7063])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0078 : Tree := (.split [o29x7035, o29x7275, o29x6919,
    o29x7272, o29x5592, o29x5269, o29x7262, o29x7261,
   o29x7254, o29x5743, o29x6934, o29x5942, o29x6937, o29x7226, o29x5912] q29x6f2Part0074
    q29x6f2Part0075 q29x6f2Part0076 q29x6f2Part0077)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0079 : Tree := (.split [o29x6946, o29x5006, o29x6947,
    o29x7029, o29x5007, o29x7022, o29x6949, o29x7268,
   o29x5366, o29x6921, o29x5407, o29x5726, o29x7269, o29x7246, o29x6925, o29x6889, o29x6959,
   o29x5027, o29x7251, o29x4963, o29x6110, o29x7159, o29x6928, o29x7256, o29x5060, o29x5041,
   o29x5740, o29x6933, o29x7253, o29x5803, o29x7267, o29x5855, o29x5856, o29x6907, o29x5048,
   o29x7270, o29x7271, o29x5801] q29x6f2Part0063 q29x6f2Part0068 q29x6f2Part0073
    q29x6f2Part0078)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0080 : Tree := (.split [o29x6914, o29x6915, o29x5010,
    o29x6917, o29x6918, o29x5014, o29x5017,
    o29x7229, o29x7230, o29x5020, o29x5779, o29x6922, o29x6955, o29x6988, o29x7231, o29x5268,
    o29x6960, o29x7232, o29x5032, o29x7233, o29x7234, o29x5111, o29x7235, o29x7110, o29x7125,
    o29x5783, o29x6961, o29x7236, o29x7237, o29x6962, o29x6076, o29x5146, o29x5434, o29x6989,
    o29x6932, o29x5473, o29x6895, o29x5925, o29x6950, o29x4980, o29x5788, o29x5789, o29x5791,
    o29x6980, o29x5793, o29x7238, o29x7239, o29x5045, o29x7101, o29x6940, o29x7240, o29x5200,
    o29x5066, o29x7241, o29x5360, o29x5971, o29x6085, o29x7242, o29x7243, o29x7244, o29x7028,
    o29x5794, o29x5426, o29x5134, o29x5143, o29x7006, o29x7245] q29x6f2Part0020 q29x6f2Part0041
    q29x6f2Part0058 q29x6f2Part0079)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0081 : Tree := (.leaf [o29x6885, o29x4956])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0082 : Tree := (.leaf [o29x6885])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0083 : Tree := (.leaf [o29x6885,o29x6955])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0084 : Tree := (.leaf [o29x6885,o29x6955,o29x6925])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0085 : Tree := (.split [o29x6914, o29x5011, o29x5014,
   o29x6927, o29x7236, o29x6962, o29x6996, o29x6907] q29x6f2Part0081 q29x6f2Part0082
    q29x6f2Part0083 q29x6f2Part0084)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0086 : Tree := (.leaf [o29x6914,o29x6885,o29x5014])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0087 : Tree := (.leaf [o29x6975])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0088 : Tree := (.leaf [o29x5014,o29x6955,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0089 : Tree := (.leaf [o29x6914,o29x5014,o29x6955])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0090 : Tree := (.split [o29x5345,o29x5011,o29x5967]
    q29x6f2Part0086 q29x6f2Part0087 q29x6f2Part0088 q29x6f2Part0089)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0091 : Tree := (.leaf [o29x6914,o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0092 : Tree := (.leaf [o29x7284])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0093 : Tree := (.leaf [o29x7284])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0094 : Tree := (.leaf [o29x7284])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0095 : Tree := (.split
    [o29x5345,o29x5014,o29x6955,o29x5967,o29x5388] q29x6f2Part0091 q29x6f2Part0092
    q29x6f2Part0093 q29x6f2Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0096 : Tree := (.leaf [o29x5857])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0097 : Tree := (.leaf [o29x5388,o29x5882,o29x6996])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0098 : Tree := (.leaf [o29x7143,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0099 : Tree := (.leaf [o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0100 : Tree := (.split [o29x6914, o29x5011, o29x5014,
    o29x6955, o29x6927, o29x7236, o29x5885, o29x6962,
   o29x6907] q29x6f2Part0096 q29x6f2Part0097 q29x6f2Part0098 q29x6f2Part0099)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0101 : Tree := (.split [o29x5006, o29x6948, o29x6916,
    o29x6993, o29x7141,
   o29x5830, o29x5779, o29x5797, o29x6924, o29x5201, o29x5104, o29x6889, o29x4964, o29x6893,
   o29x7250, o29x5339, o29x7127, o29x5326, o29x5434, o29x7124, o29x7015, o29x6932, o29x5141,
   o29x7011, o29x6940, o29x5066, o29x7025, o29x5360] q29x6f2Part0085 q29x6f2Part0090
    q29x6f2Part0095 q29x6f2Part0100)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0102 : Tree := (.leaf [o29x5011, o29x7130, o29x4963])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0103 : Tree := (.leaf
    [o29x5011,o29x7130,o29x7144,o29x4963,o29x5387,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0104 : Tree := (.leaf
    [o29x7130,o29x7144,o29x7284,o29x5893,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0105 : Tree := (.leaf [o29x5014,o29x7284,o29x4963,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0106 : Tree := (.split [o29x6948, o29x6893, o29x5141,
    o29x6940] q29x6f2Part0102 q29x6f2Part0103 q29x6f2Part0104 q29x6f2Part0105)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0107 : Tree := (.leaf [o29x5141, o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0108 : Tree := (.leaf [o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0109 : Tree := (.leaf [o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0110 : Tree := (.leaf [o29x5141,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0111 : Tree := (.split [o29x6948, o29x7130, o29x7144,
    o29x7284, o29x7069, o29x5893, o29x5388, o29x6940] q29x6f2Part0107 q29x6f2Part0108
    q29x6f2Part0109 q29x6f2Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0112 : Tree := (.leaf [o29x6948])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0113 : Tree := (.leaf [o29x6948])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0115 : Tree := (.leaf [o29x5014])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0116 : Tree := (.split [o29x7130, o29x5924, o29x7144,
    o29x7284, o29x7069, o29x5893, o29x7285, o29x7286,
   o29x5388, o29x5897, o29x7287] q29x6f2Part0112 q29x6f2Part0113 q29x6f2Part0114
    q29x6f2Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0117 : Tree := (.leaf [o29x6955])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0118 : Tree := (.leaf [o29x7130,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0119 : Tree := (.leaf [o29x7130,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0120 : Tree := (.leaf [o29x6955])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0121 : Tree := (.split [o29x6948, o29x5014, o29x5924,
    o29x7284, o29x6893, o29x5893, o29x5388, o29x7287] q29x6f2Part0117 q29x6f2Part0118
    q29x6f2Part0119 q29x6f2Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0122 : Tree := (.split [o29x5006, o29x5345, o29x5073,
    o29x6993, o29x7141, o29x5018, o29x5830, o29x7014,
   o29x5201, o29x6890, o29x4964, o29x7250, o29x5339, o29x4971, o29x7127, o29x7137, o29x5326,
   o29x5967, o29x7124, o29x5250, o29x7135, o29x7011, o29x5881, o29x5087, o29x5066, o29x4998,
   o29x7025, o29x5360, o29x7139] q29x6f2Part0106 q29x6f2Part0111 q29x6f2Part0116
    q29x6f2Part0121)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0123 : Tree := (.leaf [o29x5006, o29x6948, o29x7014,
    o29x7135])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0124 : Tree := (.leaf
    [o29x5006,o29x7130,o29x7014,o29x6890,o29x7135,o29x5087])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0125 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5542,o29x7066,o29x7130,o29x6890,o29x5834,o29x7135,o29x6905])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0126 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5542,o29x7064,o29x5834,o29x5426])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0127 : Tree := (.split [o29x5073, o29x5797, o29x4964,
    o29x7235, o29x4971, o29x7265,
   o29x5424, o29x7290, o29x5066, o29x5360] q29x6f2Part0123 q29x6f2Part0124 q29x6f2Part0125
    q29x6f2Part0126)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0128 : Tree := (.leaf [o29x5006, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0129 : Tree := (.leaf [o29x5400,o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0130 : Tree := (.leaf [o29x5834])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0131 : Tree := (.leaf [o29x5834,o29x5424,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0132 : Tree := (.split [o29x5482, o29x5541, o29x4941,
    o29x5073, o29x7130, o29x6890, o29x7135, o29x6905,
   o29x7145] q29x6f2Part0128 q29x6f2Part0129 q29x6f2Part0130 q29x6f2Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0133 : Tree := (.leaf [o29x6920, o29x7135])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0134 : Tree := (.leaf [o29x7135])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0136 : Tree := (.leaf [o29x7275,o29x6920])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0137 : Tree := (.split [o29x5482, o29x5541, o29x5542,
    o29x7066, o29x7130, o29x6890, o29x5834, o29x5772,
   o29x7291, o29x7292, o29x7293, o29x7294, o29x7145] q29x6f2Part0133 q29x6f2Part0134
    q29x6f2Part0135 q29x6f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0138 : Tree := (.leaf [o29x7293, o29x5424, o29x5360])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0139 : Tree := (.leaf [o29x7130,o29x6890,o29x5424,o29x7294])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0140 : Tree := (.leaf [o29x7130,o29x6890,o29x7293,o29x7294])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0141 : Tree := (.leaf [o29x7293,o29x5424,o29x7294])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0142 : Tree := (.split [o29x5482, o29x5541, o29x7275,
    o29x5542, o29x6920, o29x5797, o29x5834, o29x7291,
   o29x7292, o29x7145] q29x6f2Part0138 q29x6f2Part0139 q29x6f2Part0140 q29x6f2Part0141)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0143 : Tree := (.split [o29x5345, o29x6993, o29x5014,
    o29x6150, o29x7141, o29x7143, o29x5018, o29x5924,
   o29x5830, o29x7144, o29x7284, o29x5553, o29x7288, o29x7263, o29x7289, o29x7016, o29x5370,
   o29x7261, o29x5893, o29x5885, o29x7127, o29x7285, o29x5326, o29x5967, o29x7124, o29x5250,
   o29x5388, o29x6191, o29x7058, o29x5897, o29x5881, o29x6906, o29x7122, o29x7025, o29x7287,
   o29x6089, o29x5905] q29x6f2Part0127 q29x6f2Part0132 q29x6f2Part0137 q29x6f2Part0142)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0144 : Tree := (.leaf [o29x5586, o29x7015, o29x7011,
    o29x6907])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0145 : Tree := (.leaf
    [o29x6948,o29x6993,o29x7143,o29x7284,o29x7124,o29x7015,o29x7011])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0146 : Tree := (.leaf
    [o29x5586,o29x7143,o29x5924,o29x5553,o29x5834,o29x7015,o29x7265,o29x5906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0147 : Tree := (.leaf
    [o29x5586,o29x7143,o29x5834,o29x7265,o29x5906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0148 : Tree := (.split [o29x5006,
   o29x6914, o29x6916, o29x7064, o29x6924, o29x6955, o29x5104, o29x7257, o29x4964, o29x7236,
   o29x5449, o29x5434, o29x6932, o29x7293, o29x5045, o29x6940, o29x7297, o29x7298, o29x7242]
    q29x6f2Part0144 q29x6f2Part0145 q29x6f2Part0146 q29x6f2Part0147)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0149 : Tree := (.leaf [o29x6948, o29x6924, o29x5434])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0150 : Tree := (.leaf [o29x6948,o29x7014,o29x5893])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0151 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5542,o29x5834,o29x5893,o29x7285,o29x7293])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0152 : Tree := (.leaf [o29x6948,o29x5834,o29x5434])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0153 : Tree := (.split [o29x5006, o29x5345, o29x5073,
    o29x6993, o29x5924, o29x7064, o29x7284, o29x5553,
   o29x6955, o29x4964, o29x7124, o29x7015, o29x5881, o29x7265, o29x5066, o29x5360, o29x7298]
    q29x6f2Part0149 q29x6f2Part0150 q29x6f2Part0151 q29x6f2Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0154 : Tree := (.leaf [o29x5586, o29x7122, o29x5360,
    o29x5426])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0155 : Tree := (.leaf
    [o29x7275,o29x5542,o29x5609,o29x5889,o29x7145,o29x5360])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0156 : Tree := (.leaf [o29x5586,o29x7275,o29x5889,o29x7299])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0157 : Tree := (.leaf
    [o29x5586,o29x7275,o29x5889,o29x7299,o29x5360])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0158 : Tree := (.split [o29x5482, o29x5541, o29x5345,
    o29x6993, o29x5924, o29x5830, o29x7064, o29x5553,
   o29x6955, o29x7257, o29x7288, o29x5834, o29x5893, o29x7285, o29x6191, o29x5640, o29x7293,
   o29x6906, o29x7297] q29x6f2Part0154 q29x6f2Part0155 q29x6f2Part0156 q29x6f2Part0157)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0159 : Tree := (.leaf [o29x5006, o29x6914, o29x6916,
    o29x5473, o29x6940, o29x7242])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0160 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5007,o29x6914,o29x5924,o29x7288,o29x5908,o29x6906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0161 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5924,o29x7288,o29x7256,o29x5908,o29x6906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0162 : Tree := (.leaf
    [o29x5482,o29x5541,o29x5007,o29x6914,o29x5924,o29x7256,o29x5908])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0163 : Tree := (.split [o29x5586, o29x6915, o29x7143,
    o29x5553, o29x7257, o29x5111, o29x7110, o29x5834,
   o29x7236, o29x5434, o29x6932, o29x5772, o29x5940, o29x5832, o29x7265, o29x7297, o29x5906,
   o29x7300, o29x5426] q29x6f2Part0159 q29x6f2Part0160 q29x6f2Part0161 q29x6f2Part0162)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0164 : Tree := (.split [o29x6917, o29x5014, o29x7229,
    o29x5779, o29x5797, o29x7100, o29x6960, o29x5030,
   o29x7263, o29x7235, o29x7261, o29x7250, o29x5885, o29x7295, o29x7127, o29x6962, o29x5326,
   o29x5967, o29x5388, o29x7296, o29x7264, o29x7098, o29x5127, o29x7240, o29x5841, o29x7025,
   o29x7287, o29x5971, o29x5824, o29x5905, o29x5134, o29x7259, o29x5802] q29x6f2Part0148
    q29x6f2Part0153 q29x6f2Part0158 q29x6f2Part0163)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0165 : Tree := (.split [o29x6964, o29x5099, o29x7029,
    o29x4942, o29x7022, o29x7026, o29x5204, o29x5010,
   o29x7013, o29x6918, o29x7279, o29x5305, o29x6921, o29x5150, o29x7031, o29x5368, o29x7123,
   o29x7233, o29x7258, o29x5783, o29x5362, o29x6894, o29x5356, o29x5146, o29x7023, o29x7280,
   o29x7020, o29x7255, o29x7260, o29x5176, o29x5038, o29x7281, o29x7282, o29x7131, o29x5199,
   o29x7252, o29x5410, o29x5877, o29x7283, o29x5200, o29x5807, o29x7133, o29x7241, o29x7027,
   o29x5048, o29x7134, o29x6944] q29x6f2Part0101 q29x6f2Part0122 q29x6f2Part0143
    q29x6f2Part0164)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0166 : Tree := (.leaf [o29x6914, o29x5877, o29x7240])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0167 : Tree := (.leaf [o29x7288,o29x5889,o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0168 : Tree := (.leaf
    [o29x5489,o29x7309,o29x5498,o29x6178,o29x5889,o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0169 : Tree := (.leaf
    [o29x6998,o29x5489,o29x7309,o29x7310,o29x5889,o29x5877])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0170 : Tree := (.split [o29x6964,
   o29x7022, o29x6915, o29x5587, o29x5554, o29x5362, o29x7023, o29x5821, o29x7025] q29x6f2Part0166
    q29x6f2Part0167 q29x6f2Part0168 q29x6f2Part0169)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0171 : Tree := (.leaf [o29x6964, o29x5587, o29x7064])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0172 : Tree := (.leaf [o29x5542,o29x7058,o29x6906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0173 : Tree := (.leaf
    [o29x5542,o29x5587,o29x5554,o29x5498,o29x5500,o29x7058])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0174 : Tree := (.leaf [o29x6964,o29x5587,o29x5554,o29x5498])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0175 : Tree := (.split [o29x5345, o29x5052, o29x5489,
    o29x5609, o29x5362, o29x6191, o29x6178, o29x5889,
   o29x5877] q29x6f2Part0171 q29x6f2Part0172 q29x6f2Part0173 q29x6f2Part0174)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0176 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0177 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0178 : Tree := (.split [o29x5586, o29x7029, o29x7026,
    o29x5204, o29x6949,
   o29x6917, o29x5305, o29x5371, o29x5366, o29x7012, o29x5924, o29x7229, o29x7144, o29x7251,
   o29x5783, o29x7261, o29x5603, o29x7255, o29x5940, o29x5925, o29x7308, o29x5061, o29x7120,
   o29x7299, o29x5199, o29x6902, o29x5914, o29x7241, o29x7287, o29x6095] q29x6f2Part0170
    q29x6f2Part0175 q29x6f2Part0176 q29x6f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0179 : Tree := (.leaf [o29x6964, o29x7016, o29x6906])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0180 : Tree := (.leaf
    [o29x6964,o29x7095,o29x6890,o29x5500,o29x7016])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0181 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0182 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0183 : Tree := (.split [o29x7026, o29x4947, o29x5052,
    o29x7069,
   o29x7308, o29x5199] q29x6f2Part0179 q29x6f2Part0180 q29x6f2Part0181 q29x6f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0184 : Tree := (.leaf [o29x7130,o29x7016])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0185 : Tree := (.leaf [o29x7130,o29x7016])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0186 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0187 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0188 : Tree := (.split
    [o29x6964,o29x7095,o29x7069,o29x6890,o29x5500] q29x6f2Part0184 q29x6f2Part0185
    q29x6f2Part0186 q29x6f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0189 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0190 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0191 : Tree := (.split [o29x5345, o29x7029, o29x5542,
    o29x7279, o29x5305, o29x6993, o29x6150, o29x7094,
   o29x7311, o29x5366, o29x5489, o29x7012, o29x5053, o29x5924, o29x6920, o29x5491, o29x5830,
   o29x5493, o29x5150, o29x7144, o29x5277, o29x5609, o29x6973, o29x5368, o29x7288, o29x7258,
   o29x6961, o29x5362, o29x5893, o29x5885, o29x7020, o29x6191, o29x7312, o29x5873, o29x6963,
   o29x5889, o29x7145, o29x7027, o29x7287] q29x6f2Part0183 q29x6f2Part0188 q29x6f2Part0189
    q29x6f2Part0190)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0192 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0193 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0194 : Tree := (.split [o29x5482, o29x5541, o29x7301,
    o29x7302, o29x7275, o29x7303, o29x7013, o29x7009,
   o29x7304, o29x5014, o29x5901, o29x7143, o29x7230, o29x5725, o29x7284, o29x5553, o29x6926,
   o29x7234, o29x7263, o29x7289, o29x5892, o29x7125, o29x5834, o29x5370, o29x7295, o29x5844,
   o29x7280, o29x7024, o29x7260, o29x6113, o29x5772, o29x7305, o29x7264, o29x7291, o29x7282,
   o29x7306, o29x5910, o29x7307, o29x7292, o29x7293, o29x7294, o29x5904, o29x6089, o29x7248,
   o29x6167, o29x5921, o29x5922] q29x6f2Part0178 q29x6f2Part0191 q29x6f2Part0192
    q29x6f2Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0195 : Tree := (.leaf [o29x5006, o29x6919, o29x5017,
    o29x5750, o29x5269])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0196 : Tree := (.leaf
    [o29x5006,o29x6919,o29x5017,o29x5750,o29x5269])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0197 : Tree := (.leaf
    [o29x5017,o29x5750,o29x7233,o29x5671,o29x5603])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0198 : Tree := (.leaf [o29x5479,o29x5006,o29x5750,o29x5671])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0199 : Tree := (.split [o29x6072, o29x5007, o29x6918,
    o29x6925, o29x6975, o29x6057,
   o29x5925, o29x5041, o29x6934, o29x6980, o29x6940, o29x7330, o29x7226, o29x7331, o29x7259]
    q29x6f2Part0195 q29x6f2Part0196 q29x6f2Part0197 q29x6f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0200 : Tree := (.leaf [o29x5006, o29x5007, o29x5269,
    o29x6934])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0201 : Tree := (.leaf
    [o29x5006,o29x7276,o29x5007,o29x5603,o29x5802])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0202 : Tree := (.leaf [o29x5585,o29x7276])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0203 : Tree := (.leaf
    [o29x5007,o29x5750,o29x5603,o29x6934,o29x5822,o29x7240])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0204 : Tree := (.split [o29x7026, o29x6918, o29x5797,
    o29x6925, o29x7233, o29x5111, o29x5925, o29x5041,
   o29x6980, o29x6940, o29x7332, o29x7333, o29x5972, o29x7226, o29x7331, o29x7259] q29x6f2Part0200
    q29x6f2Part0201 q29x6f2Part0202 q29x6f2Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0205 : Tree := (.leaf [o29x7331])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0206 : Tree := (.leaf [o29x7276])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0207 : Tree := (.leaf [o29x7331,o29x7334])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0208 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0209 : Tree := (.split [o29x5585, o29x7026, o29x6987,
    o29x5671, o29x7332, o29x5972, o29x7226, o29x7259] q29x6f2Part0205 q29x6f2Part0206
    q29x6f2Part0207 q29x6f2Part0208)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0210 : Tree := (.leaf [o29x6918, o29x6975, o29x5041,
    o29x6934, o29x7335, o29x7330, o29x7063])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0211 : Tree := (.leaf [o29x6918,o29x6975,o29x5041,o29x6934])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0212 : Tree := (.leaf [o29x5585])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0213 : Tree := (.leaf [o29x5585])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0214 : Tree := (.split [o29x5479, o29x5750, o29x6057,
    o29x5671, o29x5925, o29x5406, o29x6980, o29x5822,
   o29x7331] q29x6f2Part0210 q29x6f2Part0211 q29x6f2Part0212 q29x6f2Part0213)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0215 : Tree := (.split [o29x6946, o29x6947, o29x6914,
    o29x7035,
   o29x6915, o29x7275, o29x5010, o29x6917, o29x7278, o29x5810, o29x7229, o29x5020, o29x5726,
   o29x7269, o29x7321, o29x6955, o29x7277, o29x6988, o29x7251, o29x7322, o29x4963, o29x6110,
   o29x7159, o29x5952, o29x7323, o29x5892, o29x7125, o29x5783, o29x6928, o29x5114, o29x6950,
   o29x5061, o29x7324, o29x5739, o29x5740, o29x7325, o29x4980, o29x6933, o29x4981, o29x7254,
   o29x7326, o29x5743, o29x7327, o29x5875, o29x5865, o29x7328, o29x5048, o29x7329, o29x7243,
   o29x6095, o29x5801] q29x6f2Part0199 q29x6f2Part0204 q29x6f2Part0209 q29x6f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0216 : Tree := (.leaf [o29x5007, o29x7035, o29x6940,
    o29x7240, o29x5801])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0217 : Tree := (.leaf [o29x5541,o29x7240,o29x5801])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0218 : Tree := (.leaf [o29x5541,o29x7035,o29x7334])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0219 : Tree := (.leaf
    [o29x7035,o29x5810,o29x7322,o29x6940,o29x5801])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0220 : Tree := (.split [o29x6946, o29x6964, o29x6947,
   o29x7269, o29x5952, o29x6125] q29x6f2Part0216 q29x6f2Part0217 q29x6f2Part0218
    q29x6f2Part0219)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0221 : Tree := (.leaf [o29x6946, o29x6947, o29x7240])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0222 : Tree := (.leaf [o29x5821,o29x7260,o29x5877,o29x7240])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0223 : Tree := (.leaf [o29x6947,o29x5924,o29x7309,o29x7260])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0224 : Tree := (.leaf [o29x6946,o29x6947])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0225 : Tree := (.split [o29x6964, o29x5482, o29x5541,
    o29x5204, o29x5587, o29x7143, o29x7144, o29x5553,
   o29x7233, o29x7263, o29x7334] q29x6f2Part0221 q29x6f2Part0222 q29x6f2Part0223
    q29x6f2Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0226 : Tree := (.leaf [o29x7342, o29x5680])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0227 : Tree := (.leaf [o29x7260,o29x5680])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0228 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0229 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0230 : Tree := (.split [o29x5585, o29x5482, o29x5541,
    o29x6947, o29x5204, o29x5587, o29x5544, o29x7143,
   o29x7278, o29x5493, o29x7341, o29x7309, o29x7220] q29x6f2Part0226 q29x6f2Part0227
    q29x6f2Part0228 q29x6f2Part0229)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0231 : Tree := (.leaf [o29x6946, o29x5810, o29x5801])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0232 : Tree := (.leaf [o29x5541,o29x4941])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0233 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0234 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0235 : Tree := (.split [o29x5585, o29x7342, o29x6947,
    o29x7035, o29x5587, o29x5544, o29x7278, o29x5493,
   o29x7269, o29x7341, o29x7322, o29x7159, o29x5952, o29x5671, o29x5953, o29x7343, o29x5849,
   o29x7344, o29x7334] q29x6f2Part0231 q29x6f2Part0232 q29x6f2Part0233 q29x6f2Part0234)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0236 : Tree := (.split [o29x7276, o29x7026, o29x6915,
    o29x6917, o29x5014, o29x5901, o29x5371, o29x5366,
   o29x6998, o29x7336, o29x7229, o29x6987, o29x5355, o29x7246, o29x5797, o29x7284, o29x5847,
   o29x6955, o29x5368, o29x7103, o29x7277, o29x6988, o29x7231, o29x6959, o29x7337, o29x7251,
   o29x4963, o29x6110, o29x7125, o29x5783, o29x5370, o29x5603, o29x5967, o29x7305, o29x7264,
   o29x6950, o29x7338, o29x5910, o29x6991, o29x5822, o29x5793, o29x7299, o29x7293, o29x7266,
   o29x7332, o29x5200, o29x7241, o29x5048, o29x5971, o29x7243, o29x5972, o29x7244, o29x7339,
   o29x5794, o29x7226, o29x7340, o29x7259, o29x6095] q29x6f2Part0220 q29x6f2Part0225
    q29x6f2Part0230 q29x6f2Part0235)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0237 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0238 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0239 : Tree := (.split [o29x5586, o29x7029, o29x7022,
    o29x6949, o29x7268, o29x5913, o29x7009, o29x7186,
   o29x7272, o29x7313, o29x7230, o29x5592, o29x5407, o29x5779, o29x5138, o29x7314, o29x7274,
   o29x7257, o29x7315, o29x5030, o29x7316, o29x7258, o29x7262, o29x7256, o29x7317, o29x7236,
   o29x7261, o29x5937, o29x5938, o29x7217, o29x5939, o29x5141, o29x5850, o29x7310, o29x5940,
   o29x5832, o29x5233, o29x7318, o29x5788, o29x5790, o29x5576, o29x5853, o29x5199, o29x5942,
   o29x7267, o29x7265, o29x5944, o29x7319, o29x5220, o29x7027, o29x7300, o29x5945, o29x5682,
   o29x5947, o29x7320, o29x7006, o29x5912] q29x6f2Part0215 q29x6f2Part0236 q29x6f2Part0237
    q29x6f2Part0238)
/-- Generated certificate helper. -/
noncomputable def q29x6f2Part0240 : Tree := (.split [] q29x6f2Part0080 q29x6f2Part0165
    q29x6f2Part0194 q29x6f2Part0239)

/-- Generated certificate tree. -/
noncomputable def q29x6f2 : Tree := q29x6f2Part0240
theorem okq29x6f2 : (covered 29 dirs29 (3, 0, 1) (0, 1, 0) (1, 0, 1) q29x6f2 |||
  (sunMask% [
      "4082z40/824z11/14z15/4000008z35/21bz63/1z13/1004z16/12008z38/2008z13/4z54/8010",
      "8000042z54/b000000000600001z473/801z56/5000000000840000200000200000000010802cz",
      "11/128z27/4z38/80000004z18/808z11/3500003az44/a0004000000006805425080084z134/4",
      "z11/1az65/802z20/40000808z56/1z40/40805z30/28z23/200000001z25/8z232/1z121/1z66",
      "/1z411/4z289/1cz43/1cz12/3002z243/2020000404z46/101000000008z603/102z143/4z65/",
      "8z114/11422z41/1422z10/108800044000000008z64/8z15/101z166/4a2z46/1040000000088",
      "z205/218z11/4z163/400001200084z13/8z180/8z20/1z60/cz37/2z100/108z71/2z65/2z93/",
      "4z48/4z50/200800002z150/84200021z259/5z58/4z65/2004z30/1z57/8401z46/802z14/2z9",
      "0/4z161/102z64/4z126/80200000020048z55/4z46/415411z12/8z30/10000000002z22/2z24",
      "0/8z193/4200001z260/28z57/6004z154/4z85/1050444100888002002000011z24/104440000",
      "002200000011z13/4000000000100000000"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
