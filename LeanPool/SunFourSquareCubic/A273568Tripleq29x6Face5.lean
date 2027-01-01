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


/-- Subdivision tree `q29x6f5` for the tripleq29x6face5 case. -/
noncomputable def q29x6f5_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0001 : Tree := (.leaf [o29x7145,o29x7517])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0003 : Tree := (.leaf [o29x7517])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0004 : Tree := (.split [o29x6948, o29x7029, o29x4942,
    o29x5388, o29x5897, o29x5066] q29x6f5_part_0000 q29x6f5_part_0001 q29x6f5_part_0002
    q29x6f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0005 : Tree := (.leaf [o29x4942, o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0006 : Tree := (.leaf [o29x6917,o29x5388])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0007 : Tree := (.leaf [o29x4942,o29x5388,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0008 : Tree := (.leaf [o29x5388,o29x5897,o29x7287])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0009 : Tree := (.split [o29x6948, o29x5266, o29x7074,
    o29x6041, o29x4961, o29x5347, o29x5173, o29x7138,
   o29x7145, o29x7005, o29x7517] q29x6f5_part_0005 q29x6f5_part_0006 q29x6f5_part_0007
    q29x6f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0010 : Tree := (.leaf [o29x6948])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0011 : Tree := (.leaf [o29x6948,o29x7517])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0012 : Tree := (.leaf [o29x5924,o29x7145])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0013 : Tree := (.leaf [o29x7060,o29x7145,o29x7517])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0014 : Tree := (.split
    [o29x7029,o29x4942,o29x7285,o29x5388,o29x5897,o29x5066] q29x6f5_part_0010 q29x6f5_part_0011
    q29x6f5_part_0012 q29x6f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0015 : Tree := (.leaf [o29x6948, o29x4942])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0016 : Tree := (.leaf [o29x6948,o29x7138,o29x7145,o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0017 : Tree := (.leaf [o29x4942,o29x7145])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0018 : Tree := (.leaf [o29x7279,o29x5545,o29x7138,o29x7145])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0019 : Tree := (.split [o29x5266, o29x7074, o29x6041,
    o29x7048, o29x5212, o29x7060, o29x7117, o29x5173,
   o29x5938, o29x7285, o29x5388, o29x5897, o29x7287, o29x5086] q29x6f5_part_0015 q29x6f5_part_0016
    q29x6f5_part_0017 q29x6f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0020 : Tree := (.split [o29x5006, o29x7276, o29x7022,
    o29x7026, o29x5204, o29x7013, o29x5073, o29x6918,
    o29x5305, o29x7066, o29x6993, o29x7141, o29x5601, o29x5830, o29x6971, o29x7014, o29x5150,
    o29x7144, o29x7284, o29x5368, o29x5104, o29x6988, o29x5362, o29x6894, o29x5893, o29x5339,
    o29x5356, o29x7023, o29x7137, o29x7260, o29x5967, o29x7135, o29x5400, o29x5199, o29x5087,
    o29x6957, o29x7142, o29x5410, o29x5200, o29x7423, o29x4998, o29x7027, o29x5048, o29x5443,
    o29x5177] q29x6f5_part_0004 q29x6f5_part_0009 q29x6f5_part_0014 q29x6f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0021 : Tree := (.leaf [o29x6917, o29x5410, o29x7005,
    o29x7027])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0022 : Tree := (.leaf [o29x6917,o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0023 : Tree := (.leaf [o29x7144,o29x5410,o29x7005,o29x7027])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0024 : Tree := (.leaf [o29x6917,o29x7060,o29x7051,o29x7027])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0025 : Tree := (.split [o29x6992, o29x7276, o29x6948,
    o29x5073, o29x5601, o29x5150, o29x5368, o29x5347,
   o29x5967, o29x5199, o29x6957] q29x6f5_part_0021 q29x6f5_part_0022 q29x6f5_part_0023
    q29x6f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0026 : Tree := (.leaf [o29x5099, o29x7030, o29x5601,
    o29x5347, o29x5199,
   o29x6957])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0027 : Tree := (.leaf
    [o29x5099,o29x7030,o29x5347,o29x5199,o29x6957])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0028 : Tree := (.leaf
    [o29x5601,o29x5368,o29x5347,o29x5199,o29x6957,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0029 : Tree := (.leaf [o29x5295,o29x7030,o29x5601,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0030 : Tree := (.split [o29x6992, o29x6948, o29x5284,
    o29x5073, o29x6917, o29x5238, o29x5150, o29x5343,
   o29x7060, o29x7051, o29x5344] q29x6f5_part_0026 q29x6f5_part_0027 q29x6f5_part_0028
    q29x6f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0031 : Tree := (.leaf [o29x7276, o29x6948, o29x6988,
    o29x7285, o29x7005])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0032 : Tree := (.leaf [o29x5170,o29x6994,o29x6988])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0033 : Tree := (.leaf
    [o29x7095,o29x5545,o29x5938,o29x5897,o29x7142,o29x7054])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0034 : Tree := (.leaf
    [o29x7095,o29x6994,o29x5545,o29x6008,o29x6031,o29x6911])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0035 : Tree := (.split [o29x5073, o29x5342, o29x5601,
    o29x5830, o29x5150, o29x7144, o29x7284, o29x5368,
   o29x7048, o29x7060, o29x5967, o29x5199, o29x6144, o29x7369, o29x6957, o29x5410, o29x7027,
   o29x5048] q29x6f5_part_0031 q29x6f5_part_0032 q29x6f5_part_0033 q29x6f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0036 : Tree := (.leaf [o29x5284, o29x5073, o29x5150,
    o29x5368, o29x5199, o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0037 : Tree := (.leaf [o29x5295,o29x5284,o29x5073])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0038 : Tree := (.leaf [o29x5073,o29x5545,o29x5368,o29x7027])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0039 : Tree := (.leaf [o29x5295,o29x6150])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0040 : Tree := (.split [o29x5170, o29x5342, o29x7095,
    o29x6994, o29x5601, o29x7284, o29x7048, o29x5343,
   o29x7043, o29x7100, o29x7060, o29x5979, o29x5967, o29x7519, o29x6031, o29x5344] q29x6f5_part_0036
    q29x6f5_part_0037 q29x6f5_part_0038 q29x6f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0041 : Tree := (.split [o29x5006, o29x5266, o29x7074,
    o29x7026, o29x5204, o29x7013, o29x6918, o29x5305,
   o29x7066, o29x6993, o29x7141, o29x5282, o29x6041, o29x7046, o29x6971, o29x7014, o29x4954,
   o29x6889, o29x7123, o29x5212, o29x7518, o29x5109, o29x5151, o29x6102, o29x7458, o29x5173,
   o29x5408, o29x5249, o29x5339, o29x7023, o29x7137, o29x5176, o29x5388, o29x7138, o29x5377,
   o29x5400, o29x7052, o29x6147, o29x5258, o29x5087, o29x7098, o29x7145, o29x7287, o29x7517]
    q29x6f5_part_0025 q29x6f5_part_0030 q29x6f5_part_0035 q29x6f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0042 : Tree := (.leaf [o29x5073, o29x5400, o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0043 : Tree := (.leaf [o29x5073,o29x5400,o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0044 : Tree := (.leaf [o29x5541,o29x5073,o29x5834])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0045 : Tree := (.leaf
    [o29x5073,o29x7095,o29x7230,o29x5834,o29x5400])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0046 : Tree := (.split [o29x5482, o29x4941, o29x7029,
    o29x4942, o29x5924, o29x7023, o29x7137, o29x5199, o29x6905] q29x6f5_part_0042 q29x6f5_part_0043
    q29x6f5_part_0044 q29x6f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0047 : Tree := (.leaf [o29x5099, o29x5073,
   o29x6988, o29x5066, o29x7241])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0048 : Tree := (.leaf
    [o29x5266,o29x7074,o29x5073,o29x6041,o29x5109,o29x5173,o29x7369])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0049 : Tree := (.leaf
    [o29x5482,o29x7029,o29x5073,o29x7230,o29x6169,o29x7241])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0050 : Tree := (.leaf
    [o29x5073,o29x7075,o29x7230,o29x6041,o29x5109,o29x5496,o29x6169,o29x7369,o29x7241])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0051 : Tree := (.split [o29x4941, o29x7022, o29x5204,
    o29x7013, o29x6918, o29x7095, o29x5104, o29x6889,
   o29x7123, o29x7060, o29x5339, o29x5356, o29x6155, o29x7023, o29x7137, o29x5400, o29x7052,
   o29x7524, o29x6905, o29x5443, o29x5086, o29x6160, o29x7056] q29x6f5_part_0047 q29x6f5_part_0048
    q29x6f5_part_0049 q29x6f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0052 : Tree := (.leaf [o29x4941, o29x6905])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0053 : Tree := (.leaf [o29x4941,o29x6905])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0054 : Tree := (.leaf [o29x6921,o29x5500,o29x7294])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0055 : Tree := (.leaf [o29x6921,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0056 : Tree := (.split [o29x5482, o29x5541, o29x7029,
    o29x7095, o29x5014, o29x5489, o29x5924, o29x5834,
   o29x7197, o29x5772, o29x7291, o29x7292] q29x6f5_part_0052 q29x6f5_part_0053 q29x6f5_part_0054
    q29x6f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0057 : Tree := (.leaf [o29x5482, o29x4941,
   o29x7029, o29x7013, o29x7292])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0058 : Tree := (.leaf [o29x4941, o29x7188, o29x6041,
    o29x5847, o29x5104, o29x5109, o29x5500, o29x6155,
   o29x5400, o29x5086, o29x5471])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0059 : Tree := (.leaf
    [o29x5482,o29x5541,o29x4941,o29x7029,o29x5847,o29x5500])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0060 : Tree := (.leaf [o29x7188, o29x6041, o29x5847,
    o29x5104, o29x7527, o29x5109, o29x7060, o29x5500,
   o29x6155, o29x5772, o29x7291, o29x5678, o29x5086, o29x5471])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0061 : Tree := (.split [o29x5204, o29x7095, o29x7075,
    o29x5489, o29x5924, o29x7230, o29x6889, o29x7123,
   o29x5307, o29x5029, o29x6169, o29x7410, o29x5834, o29x7525, o29x7197, o29x5339, o29x6153,
   o29x5771, o29x7526, o29x7524, o29x6905, o29x7241, o29x6160] q29x6f5_part_0057 q29x6f5_part_0058
    q29x6f5_part_0059 q29x6f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0062 : Tree := (.split [o29x7026, o29x7303, o29x7279,
    o29x5305, o29x7066, o29x7395, o29x6956, o29x6993,
   o29x5545, o29x6150, o29x7141, o29x5830, o29x5150, o29x7144, o29x5798, o29x7284, o29x5277,
   o29x5609, o29x6973, o29x5368, o29x7231, o29x6926, o29x7288, o29x7289, o29x7258, o29x6892,
   o29x5783, o29x5671, o29x5362, o29x7261, o29x5893, o29x7520, o29x5938, o29x7521, o29x7260,
   o29x5673, o29x5967, o29x5388, o29x6191, o29x7135, o29x6144, o29x6175, o29x7522, o29x7293,
   o29x6938, o29x6957, o29x7142, o29x5410, o29x5898, o29x7283, o29x5200, o29x6941, o29x7523,
   o29x7145, o29x7027, o29x5048, o29x7287, o29x7517, o29x5177, o29x5905, o29x5802] q29x6f5_part_0046
    q29x6f5_part_0051 q29x6f5_part_0056 q29x6f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0063 : Tree := (.leaf [o29x5006, o29x5266, o29x7022,
    o29x7013, o29x5073, o29x5408, o29x7260,
   o29x7138, o29x6144, o29x7522, o29x5087, o29x7142])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0064 : Tree := (.leaf [o29x5006, o29x5266, o29x7013,
    o29x5073, o29x6994, o29x7075, o29x7046, o29x5212,
   o29x6102, o29x6008, o29x5087, o29x6911])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0065 : Tree := (.leaf [o29x7022, o29x7013, o29x7279,
    o29x7075, o29x5496, o29x6169, o29x7410, o29x5783,
   o29x7260, o29x6144, o29x7522, o29x7142, o29x7523, o29x5471, o29x5802])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0066 : Tree := (.leaf [o29x7075, o29x7188, o29x5847,
    o29x5343, o29x5496, o29x6008, o29x7410, o29x5676,
   o29x5678, o29x7523, o29x5471, o29x7532, o29x5802])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0067 : Tree := (.split [o29x4941, o29x7074,
   o29x6918, o29x5305, o29x6956, o29x6971, o29x5150, o29x7144, o29x5368, o29x5173, o29x5938,
   o29x7023, o29x7369, o29x5410, o29x6905, o29x6906, o29x5200, o29x6941, o29x7027, o29x5048,
   o29x7056] q29x6f5_part_0063 q29x6f5_part_0064 q29x6f5_part_0065 q29x6f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0068 : Tree := (.leaf [o29x5006, o29x7013, o29x6102])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0069 : Tree := (.leaf [o29x7073,o29x7188])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0070 : Tree := (.leaf [o29x7188])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0071 : Tree := (.leaf [o29x7073,o29x7188])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0072 : Tree := (.split [o29x5295, o29x5305, o29x6994,
    o29x7075, o29x5178, o29x7043, o29x6006, o29x7023,
   o29x7519, o29x5678] q29x6f5_part_0068 q29x6f5_part_0069 q29x6f5_part_0070 q29x6f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0073 : Tree := (.leaf [o29x4941, o29x7279, o29x5305,
   o29x7230, o29x7023, o29x7369, o29x7522, o29x6905, o29x6941, o29x7241, o29x5048, o29x7056])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0074 : Tree := (.leaf
    [o29x5305,o29x7258,o29x5998,o29x5408,o29x7533,o29x7374,o29x7369,o29x6905])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0075 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0076 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0077 : Tree := (.split [o29x7074, o29x6956, o29x7075,
    o29x7188, o29x6987, o29x5150, o29x7144, o29x5847,
   o29x5368, o29x5496, o29x6008, o29x6169, o29x7410, o29x7288, o29x7289, o29x5500, o29x7197,
   o29x6153, o29x5673, o29x5676, o29x5410, o29x5678, o29x5200, o29x7523, o29x7027, o29x5659,
   o29x5471, o29x7532, o29x5905, o29x6167, o29x5802] q29x6f5_part_0073 q29x6f5_part_0074
    q29x6f5_part_0075 q29x6f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0078 : Tree := (.leaf [o29x5305])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0079 : Tree := (.leaf [o29x5297])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0080 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0081 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0082 : Tree := (.split [o29x5295, o29x7075, o29x5924,
    o29x7188, o29x5178, o29x5847, o29x7289, o29x7197,
   o29x5678, o29x7534] q29x6f5_part_0078 q29x6f5_part_0079 q29x6f5_part_0080 q29x6f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0083 : Tree := (.split [o29x7026, o29x5204, o29x5342,
    o29x7066, o29x7395, o29x6993, o29x7095, o29x5545,
   o29x6150, o29x7141, o29x5282, o29x5601, o29x5830, o29x6041, o29x7284, o29x5609, o29x7048,
   o29x5104, o29x7231, o29x7123, o29x5109, o29x5307, o29x7060, o29x5902, o29x5339, o29x7528,
   o29x6155, o29x7393, o29x5967, o29x5388, o29x7375, o29x5377, o29x5400, o29x7052, o29x6179,
   o29x7524, o29x6957, o29x5598, o29x7423, o29x7145, o29x7529, o29x7287, o29x6031, o29x7517,
   o29x5086, o29x6160, o29x6163, o29x7530, o29x5973, o29x7531] q29x6f5_part_0067 q29x6f5_part_0072
    q29x6f5_part_0077 q29x6f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0084 : Tree := (.split [o29x6964, o29x5345, o29x7130,
    o29x7512, o29x7143, o29x5053, o29x5018,
    o29x7069, o29x5201, o29x7103, o29x4959, o29x7513, o29x5372, o29x5163, o29x6890, o29x7337,
    o29x5311, o29x7263, o29x7016, o29x5370, o29x7136, o29x5387, o29x6131, o29x7127, o29x7514,
    o29x5821, o29x7061, o29x7286, o29x7124, o29x5250, o29x7281, o29x5256, o29x7093, o29x5914,
    o29x5881, o29x5677, o29x7062, o29x7515, o29x6137, o29x6139, o29x6140, o29x5841, o29x7122,
    o29x7025, o29x7139, o29x5074, o29x5260, o29x5067, o29x7340, o29x7180, o29x7516, o29x6944]
    q29x6f5_part_0020 q29x6f5_part_0041 q29x6f5_part_0062 q29x6f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0085 : Tree := (.leaf [o29x6992, o29x5073, o29x7047,
    o29x6006, o29x7057])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0086 : Tree := (.leaf
    [o29x5296,o29x5073,o29x7095,o29x7047,o29x6006,o29x7057])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0087 : Tree := (.leaf [o29x6964,o29x5073,o29x7095,o29x7057])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0088 : Tree := (.leaf
    [o29x7095,o29x7047,o29x7079,o29x6006,o29x7057,o29x7086])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0089 : Tree := (.split [o29x5236, o29x5099, o29x7013,
    o29x5161, o29x7030, o29x6993, o29x7045, o29x7103, o29x5163,
   o29x5176, o29x7104] q29x6f5_part_0085 q29x6f5_part_0086 q29x6f5_part_0087 q29x6f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0090 : Tree := (.leaf [o29x5161, o29x5338, o29x7099])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0091 : Tree := (.leaf [o29x5161,o29x7067,o29x5272,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0092 : Tree := (.leaf [o29x5161,o29x5163,o29x5176,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0093 : Tree := (.leaf [o29x5608,o29x7067,o29x5272,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0094 : Tree := (.split [o29x5296, o29x5236, o29x5099,
    o29x7030, o29x7095, o29x7045, o29x7047, o29x7079,
   o29x6006, o29x7057, o29x7089] q29x6f5_part_0090 q29x6f5_part_0091 q29x6f5_part_0092
    q29x6f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0095 : Tree := (.leaf [o29x6964, o29x7013, o29x7030])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0096 : Tree := (.leaf
    [o29x7013,o29x7030,o29x7045,o29x7079,o29x7057,o29x7086])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0097 : Tree := (.leaf [o29x6964,o29x7396])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0098 : Tree := (.leaf [o29x7030,o29x7188,o29x7079,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0099 : Tree := (.split [o29x6918, o29x7095, o29x7512,
    o29x5601, o29x5018, o29x5201, o29x7103, o29x4959,
   o29x5372, o29x5163, o29x7337, o29x6008, o29x7540, o29x7104, o29x7541, o29x7089] q29x6f5_part_0095
    q29x6f5_part_0096 q29x6f5_part_0097 q29x6f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0100 : Tree := (.leaf [o29x6918, o29x5018, o29x5242])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0101 : Tree := (.leaf
    [o29x5296,o29x5236,o29x5242,o29x5272,o29x5527])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0102 : Tree := (.leaf
    [o29x5601,o29x5018,o29x7188,o29x7284,o29x7541,o29x4982])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0103 : Tree := (.leaf
    [o29x5601,o29x7188,o29x5325,o29x7092,o29x4985,o29x7433])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0104 : Tree := (.split [o29x7030, o29x7095, o29x7075,
    o29x5608, o29x7045, o29x7512, o29x5201, o29x5163,
   o29x6008, o29x7079, o29x6006, o29x7067, o29x7146, o29x5449, o29x7057, o29x5327, o29x7086,
   o29x7089] q29x6f5_part_0100 q29x6f5_part_0101 q29x6f5_part_0102 q29x6f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0105 : Tree := (.split [o29x7007, o29x7301, o29x7074,
    o29x5297, o29x5204, o29x5284, o29x5170, o29x7066, o29x7094,
   o29x5171, o29x4949, o29x5093, o29x6886, o29x5282, o29x7076, o29x5238, o29x5321, o29x6924,
   o29x5172, o29x7513, o29x5212, o29x7518, o29x5307, o29x6890, o29x6102, o29x7458, o29x5249,
   o29x5339, o29x7514, o29x7023, o29x7137, o29x7061, o29x7281, o29x5314, o29x6143, o29x5385,
   o29x7051, o29x7093, o29x5914, o29x7052, o29x5258, o29x5087, o29x7539, o29x7098] q29x6f5_part_0089
    q29x6f5_part_0094 q29x6f5_part_0099 q29x6f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0106 : Tree := (.leaf [o29x5161, o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0107 : Tree := (.leaf [o29x7010,o29x7092])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0108 : Tree := (.leaf [o29x7092,o29x5385,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0109 : Tree := (.leaf [o29x7010,o29x7092,o29x7093])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0110 : Tree := (.split [o29x5236, o29x7301, o29x5204,
    o29x7094, o29x6924, o29x4960, o29x7078,
   o29x5314, o29x6143, o29x5272, o29x5914] q29x6f5_part_0106 q29x6f5_part_0107 q29x6f5_part_0108
    q29x6f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0111 : Tree := (.leaf [o29x5314,o29x6143])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0113 : Tree := (.leaf [o29x5314])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0115 : Tree := (.split
    [o29x5236,o29x7010,o29x5329,o29x7092,o29x7090,o29x7093] q29x6f5_part_0111 q29x6f5_part_0112
    q29x6f5_part_0113 q29x6f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0116 : Tree := (.leaf [o29x5236, o29x6143,
   o29x5272, o29x5914])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0117 : Tree := (.leaf [o29x5236,o29x7010])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0118 : Tree := (.leaf [o29x5547,o29x7188,o29x6143,o29x5914])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0119 : Tree := (.leaf [o29x7010,o29x6143])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0120 : Tree := (.split [o29x7301, o29x5204, o29x7094,
    o29x6924, o29x5201, o29x7518, o29x5163, o29x4962,
   o29x7092, o29x5314, o29x7161, o29x5385, o29x7093, o29x5527] q29x6f5_part_0116 q29x6f5_part_0117
    q29x6f5_part_0118 q29x6f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0121 : Tree := (.leaf [o29x5236,o29x5314])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0122 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0123 : Tree := (.leaf [o29x5163,o29x5314,o29x6143])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0124 : Tree := (.leaf [o29x7395,o29x6143])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0125 : Tree := (.split
    [o29x7010,o29x5329,o29x7092,o29x7090,o29x7093,o29x5527] q29x6f5_part_0121 q29x6f5_part_0122
    q29x6f5_part_0123 q29x6f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0126 : Tree := (.split [o29x7007, o29x5296, o29x7074,
    o29x5297, o29x5606, o29x5284, o29x5170, o29x7030,
   o29x7095, o29x7075, o29x4949, o29x5093, o29x5608, o29x7045, o29x5282, o29x7076, o29x5238,
   o29x5321, o29x7001, o29x5242, o29x6008, o29x7079, o29x5415, o29x7081, o29x5325, o29x6006,
   o29x7067, o29x7137, o29x5326, o29x7057, o29x7281, o29x7083, o29x6178, o29x7085, o29x6953,
   o29x7121, o29x5327, o29x7086, o29x4985, o29x7089, o29x7052, o29x5258, o29x5614, o29x5087,
   o29x7394] q29x6f5_part_0110 q29x6f5_part_0115 q29x6f5_part_0120 q29x6f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0127 : Tree := (.leaf [o29x5345, o29x5545])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0128 : Tree := (.leaf [o29x7007,o29x5284,o29x7458])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0129 : Tree := (.leaf [o29x5345,o29x5545])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0130 : Tree := (.leaf [o29x5545])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0131 : Tree := (.split [o29x6964, o29x7130,
   o29x7076, o29x5018, o29x5830, o29x4959, o29x7197, o29x7540, o29x5258, o29x6957] q29x6f5_part_0127
    q29x6f5_part_0128 q29x6f5_part_0129 q29x6f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0132 : Tree := (.leaf [o29x7007, o29x7301, o29x5284,
    o29x7030,
   o29x5171, o29x5018, o29x5830, o29x7284, o29x7518, o29x7458, o29x7137, o29x4982])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0133 : Tree := (.leaf [o29x7007, o29x7301, o29x5606,
    o29x5284, o29x7030, o29x5325, o29x7146, o29x6198,
   o29x7137, o29x5914, o29x5614, o29x5087])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0134 : Tree := (.leaf [o29x5545, o29x5830, o29x7284,
    o29x5609, o29x7103, o29x7309, o29x7447, o29x7194,
   o29x7197, o29x5567, o29x5573, o29x7548, o29x7107])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0135 : Tree := (.leaf [o29x5606, o29x5284, o29x5547,
    o29x5830, o29x7549, o29x5609, o29x7309, o29x7346,
   o29x5325, o29x7146, o29x6198, o29x5567, o29x7548, o29x7107, o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0136 : Tree := (.split [o29x6999, o29x5204, o29x5170,
    o29x4949, o29x5608, o29x7045, o29x7076, o29x6074,
   o29x6924, o29x7079, o29x7067, o29x5449, o29x7083, o29x7151, o29x5039, o29x4974, o29x5327,
   o29x7086, o29x5254, o29x7433, o29x5258] q29x6f5_part_0132 q29x6f5_part_0133 q29x6f5_part_0134
    q29x6f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0137 : Tree := (.leaf [o29x7026])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0138 : Tree := (.leaf [o29x7076])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0139 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0140 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0141 : Tree := (.split [o29x6964, o29x7395, o29x7130,
    o29x5545, o29x5830, o29x7447, o29x5332, o29x7197,
   o29x5831, o29x5678] q29x6f5_part_0137 q29x6f5_part_0138 q29x6f5_part_0139 q29x6f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0142 : Tree := (.leaf [o29x7076, o29x7263,
   o29x5323, o29x5449, o29x5039, o29x7086, o29x5674, o29x5906])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0143 : Tree := (.leaf [o29x6999, o29x5616, o29x5547,
    o29x7076, o29x5449, o29x6198, o29x7151, o29x5039,
   o29x7086, o29x5987, o29x5254, o29x7552])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0144 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0145 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0146 : Tree := (.split [o29x5204, o29x5447, o29x5545,
    o29x5608, o29x7045, o29x6074, o29x5830, o29x7284,
   o29x7549, o29x5609, o29x7309, o29x7447, o29x7079, o29x5375, o29x5332, o29x7216, o29x7194,
   o29x7067, o29x7197, o29x7083, o29x5567, o29x5573, o29x7548, o29x5327, o29x7550, o29x7115,
   o29x7107, o29x6193, o29x7433, o29x7551, o29x7206, o29x5678] q29x6f5_part_0142 q29x6f5_part_0143
    q29x6f5_part_0144 q29x6f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0147 : Tree := (.split [o29x7074, o29x5297, o29x7066,
    o29x7095, o29x7075, o29x7094, o29x7512, o29x5282,
   o29x5601, o29x5238, o29x5924, o29x7396, o29x7188, o29x5321, o29x5201, o29x7001, o29x5978,
   o29x7513, o29x7123, o29x5307, o29x5163, o29x6008, o29x7410, o29x7542, o29x6006, o29x5339,
   o29x7528, o29x6155, o29x7061, o29x7281, o29x6178, o29x7543, o29x7541, o29x5314, o29x7544,
   o29x7161, o29x7545, o29x6143, o29x6133, o29x5385, o29x7546, o29x5657, o29x7547, o29x5255,
   o29x7089, o29x7093, o29x7052, o29x6179, o29x7524, o29x5841] q29x6f5_part_0131 q29x6f5_part_0136
    q29x6f5_part_0141 q29x6f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0148 : Tree := (.leaf [o29x7301, o29x5204, o29x7030,
   o29x7094, o29x6924, o29x7513, o29x5449])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0149 : Tree := (.leaf
    [o29x5296,o29x7030,o29x5242,o29x7090,o29x5987])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0150 : Tree := (.leaf
    [o29x7030,o29x5616,o29x7094,o29x5830,o29x7549,o29x7513,o29x7309,o29x5449,o29x5987])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0151 : Tree := (.leaf
    [o29x7401,o29x5329,o29x7030,o29x5616,o29x7549,o29x5987])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0152 : Tree := (.split [o29x6999, o29x7074, o29x5606,
    o29x5284, o29x5170, o29x5601, o29x7001, o29x5172, o29x5307,
   o29x5163, o29x5339, o29x6155, o29x7281, o29x5039, o29x6953, o29x7161, o29x7545, o29x5254,
   o29x7052, o29x7108, o29x7524, o29x5258, o29x5087] q29x6f5_part_0148 q29x6f5_part_0149
    q29x6f5_part_0150 q29x6f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0153 : Tree := (.leaf [o29x7030, o29x7281, o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0154 : Tree := (.leaf [o29x7030,o29x7281,o29x6896])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0155 : Tree := (.leaf
    [o29x7030,o29x5616,o29x5601,o29x7402,o29x7281])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0156 : Tree := (.leaf [o29x7376,o29x7030,o29x7402])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0157 : Tree := (.split [o29x7401, o29x7010, o29x5329,
    o29x6999, o29x7395, o29x7057, o29x5039, o29x7178] q29x6f5_part_0153 q29x6f5_part_0154
    q29x6f5_part_0155 q29x6f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0158 : Tree := (.leaf [o29x6999, o29x5545,
   o29x7094, o29x7001, o29x7513, o29x7447, o29x7216, o29x7281, o29x7161, o29x7548, o29x7524])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0159 : Tree := (.leaf
    [o29x7401,o29x5329,o29x6999,o29x5284,o29x7403])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0160 : Tree := (.leaf [o29x5545, o29x7094, o29x7001,
    o29x7557, o29x7513, o29x5163, o29x7447, o29x7216,
   o29x7197, o29x5573, o29x7161, o29x7548, o29x7524, o29x7404, o29x5711])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0161 : Tree := (.leaf
    [o29x7376,o29x7401,o29x5329,o29x6999,o29x7447,o29x7216])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0162 : Tree := (.split [o29x7074, o29x7211, o29x7395,
    o29x5616, o29x5601, o29x5830, o29x7549, o29x5609,
   o29x5172, o29x7123, o29x5307, o29x7468, o29x7402, o29x6155, o29x5039, o29x7545, o29x5987,
   o29x7552, o29x7052, o29x7551, o29x7556, o29x6048, o29x5678] q29x6f5_part_0158 q29x6f5_part_0159
    q29x6f5_part_0160 q29x6f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0163 : Tree := (.leaf [o29x6999, o29x5039])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0164 : Tree := (.leaf [o29x6999,o29x5039])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0165 : Tree := (.leaf [o29x5232,o29x7216])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0166 : Tree := (.leaf [o29x5232,o29x7216,o29x5612])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0167 : Tree := (.split [o29x7376, o29x7401, o29x5329,
    o29x7211, o29x7395, o29x5601, o29x7168, o29x7402,
   o29x7403, o29x7404, o29x5711] q29x6f5_part_0163 q29x6f5_part_0164 q29x6f5_part_0165
    q29x6f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0168 : Tree := (.split [o29x5297, o29x5333, o29x7075,
    o29x5093, o29x5608, o29x7045, o29x5547, o29x5282,
   o29x7076, o29x6074, o29x5238, o29x7396, o29x7188, o29x5321, o29x5978, o29x6022, o29x7171,
   o29x6008, o29x7354, o29x5152, o29x7410, o29x7079, o29x7346, o29x7191, o29x7081, o29x5638,
   o29x5375, o29x5323, o29x5332, o29x5181, o29x5325, o29x6006, o29x5476, o29x7067, o29x7146,
   o29x7127, o29x6198, o29x5639, o29x5326, o29x7083, o29x7151, o29x5567, o29x7553, o29x7390,
   o29x5314, o29x7121, o29x6143, o29x5327, o29x7086, o29x5385, o29x7107, o29x7399, o29x7089,
   o29x7093, o29x7554, o29x7433, o29x7555, o29x7206, o29x5614, o29x7394, o29x7400] q29x6f5_part_0152
    q29x6f5_part_0157 q29x6f5_part_0162 q29x6f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0169 : Tree := (.split [o29x5295, o29x7073, o29x5342,
    o29x7129, o29x5330, o29x6994, o29x5178, o29x7069,
   o29x7048, o29x5343, o29x7043, o29x5109, o29x7100, o29x7060, o29x5979, o29x5151, o29x5311,
   o29x7080, o29x5998, o29x5077, o29x7196, o29x5175, o29x7393, o29x7015, o29x5388, o29x7138,
   o29x7535, o29x7375, o29x6045, o29x7536, o29x6996, o29x7119, o29x7174, o29x5304, o29x5252,
   o29x7537, o29x5090, o29x5119, o29x5188, o29x6172, o29x5205, o29x5889, o29x5377, o29x6174,
   o29x5400, o29x7011, o29x6175, o29x7538, o29x7091, o29x6147, o29x7364, o29x5378] q29x6f5_part_0105
    q29x6f5_part_0126 q29x6f5_part_0147 q29x6f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0170 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0171 : Tree := (.leaf [o29x7209])
/-- Generated certificate helper. -/
noncomputable def q29x6f5_part_0172 : Tree := (.split [] q29x6f5_part_0084 q29x6f5_part_0169
    q29x6f5_part_0170 q29x6f5_part_0171)

/-- Generated certificate tree. -/
noncomputable def q29x6f5 : Tree := q29x6f5_part_0172
theorem okq29x6f5 : (covered 29 dirs29 (3, 0, 1) (0, 0, -1) (1, 1, 0) q29x6f5 |||
  (sunMask% [
      "2000480000000002z59/61080a1a0080818210103z25/10041z21/286z24/6000400004z33/101",
      "411cz47/44z13/280000190050049005004200a008z14/1401z43/2008000004z16/2100842c10",
      "08428z27/4216z38/858z12/b0000000c2z47/904z25/2z69/41z104/1004z10/2z110/4z135/a",
      "00000000018z13/4100000c20002242000020400044z28/44z57/104002460400204z34/48cz46",
      "/11800004z10/8z29/82z52/8z55/4000008z64/82020220a02022z20/80808000000004044z33",
      "/44z18/4z132/4z51/141z23/410002z21/1552cz58/4080000004z249/14z88/2z351/1z74/a4",
      "0000000001204z12/92z84/4800004z15/10cz84/300000004z340/4z65/1z122/1z86/4000000",
      "0088z11/2z377/4z44/2z247/208a8z85/1500480001400802z256/88z64/4z288/4z19/2z44/8",
      "2a8z45/5400404z18/144008z77/808z12/82z197/22z30/1z129/2z72/1z313/4z2276/401z12",
      "0/9z14/a000003z57/1z14/1464200000000044z16/200000004z57/8z13/4z64/8z40/2008z14",
      "/2z80/1084z19/4z84/1000800000000cz98/2z105/44000000002z48/18001213040242410092",
      "9z30/1042z31/4a400000480002040000000104004200000000200232z31/464z39/8000024800",
      "0000060800804100110040044z32/88z55/420114800000001008a48z24/1149z33/1490000000",
      "12401200200000001808a20101144000451z41/51z14/44000002z25/10504440000000020222z",
      "29/10444000000202z20/4400000000100000000"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
