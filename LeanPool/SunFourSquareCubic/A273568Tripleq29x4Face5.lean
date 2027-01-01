/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x4f5` for the tripleq29x4face5 case. -/
noncomputable def q29x4f5_part_0000 : Tree := (.leaf [o29x5398])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0002 : Tree := (.leaf [o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0003 : Tree := (.leaf [o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0004 : Tree := (.split [o29x5092, o29x5099, o29x5010,
    o29x4947, o29x5403, o29x4950, o29x5282,
    o29x5405, o29x5041, o29x5066] q29x4f5_part_0000 q29x4f5_part_0001 q29x4f5_part_0002
    q29x4f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0005 : Tree := (.leaf [o29x5099,
   o29x4942, o29x5100, o29x4955, o29x5109, o29x5402])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0006 : Tree := (.leaf
    [o29x5099,o29x5237,o29x5310,o29x5109,o29x4963,o29x5088,o29x5313,o29x5385])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0007 : Tree := (.leaf
    [o29x4942,o29x4947,o29x5403,o29x5405,o29x5402,o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0008 : Tree := (.leaf
    [o29x5237,o29x5310,o29x5109,o29x5088,o29x5402,o29x5888,o29x5385,o29x5889,o29x5231])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0009 : Tree := (.split [o29x5365, o29x5266, o29x4950,
    o29x5282, o29x5107, o29x5212, o29x5174] q29x4f5_part_0005 q29x4f5_part_0006 q29x4f5_part_0007
    q29x4f5_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0010 : Tree := (.leaf [o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0012 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0013 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0014 : Tree := (.split [o29x5092, o29x5099, o29x5010,
    o29x5397, o29x5403, o29x5405, o29x5888, o29x5886,
   o29x5358, o29x5889, o29x5066] q29x4f5_part_0010 q29x4f5_part_0011 q29x4f5_part_0012
    q29x4f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0015 : Tree := (.leaf [o29x5092, o29x4947, o29x5403])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0016 : Tree := (.leaf
    [o29x5365,o29x5237,o29x5310,o29x5109,o29x5385])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0017 : Tree := (.leaf [o29x5092,o29x4947,o29x5403,o29x5198])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0018 : Tree := (.leaf
    [o29x5545,o29x5310,o29x5798,o29x5109,o29x5385,o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0019 : Tree := (.split [o29x5266, o29x5010, o29x5282,
    o29x6041, o29x5405, o29x5212, o29x5088, o29x6146,
   o29x5388, o29x5402, o29x5888, o29x5889, o29x5897] q29x4f5_part_0015 q29x4f5_part_0016
    q29x4f5_part_0017 q29x4f5_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0020 : Tree := (.split [o29x5203, o29x5006, o29x5204,
    o29x5073, o29x5336, o29x4946,
    o29x5371, o29x5171, o29x5267, o29x5891, o29x5093, o29x5208, o29x5366, o29x5601, o29x5363,
    o29x5178, o29x5150, o29x5103, o29x5025, o29x5368, o29x5104, o29x5384, o29x5404, o29x5112,
    o29x5362, o29x5595, o29x5880, o29x5293, o29x5893, o29x5033, o29x5155, o29x5339, o29x5356,
    o29x6141, o29x5326, o29x5036, o29x6142, o29x5391, o29x4976, o29x5314, o29x6143, o29x5393,
    o29x5376, o29x5255, o29x5123, o29x5874, o29x5400, o29x5199, o29x5156, o29x6144, o29x6145,
    o29x5308, o29x5167, o29x5410, o29x5378, o29x5200, o29x5389, o29x5048, o29x5159, o29x5143,
    o29x5135] q29x4f5_part_0004 q29x4f5_part_0009 q29x4f5_part_0014 q29x4f5_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0021 : Tree := (.leaf [o29x5099, o29x5365, o29x4949,
    o29x4950, o29x4963, o29x5313, o29x5033])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0022 : Tree := (.leaf
    [o29x5099,o29x5342,o29x4949,o29x5346,o29x5246,o29x5313])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0023 : Tree := (.leaf [o29x5342,o29x5033,o29x5889,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0024 : Tree := (.leaf [o29x5342,o29x4949,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0025 : Tree := (.split [o29x5237,
   o29x5073, o29x5371, o29x5891, o29x5208, o29x5101, o29x5601, o29x5149, o29x5187, o29x5150,
   o29x5025, o29x5368, o29x5347, o29x5362, o29x5174, o29x5252, o29x5199, o29x5156, o29x5389,
   o29x5159] q29x4f5_part_0021 q29x4f5_part_0022 q29x4f5_part_0023 q29x4f5_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0026 : Tree := (.leaf [o29x5099, o29x5297, o29x5601,
   o29x5347, o29x4967, o29x5313, o29x5381, o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0027 : Tree := (.leaf
    [o29x5297,o29x5161,o29x5147,o29x5242,o29x5347,o29x5110,o29x4967,o29x5304,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0028 : Tree := (.leaf
    [o29x5208,o29x5601,o29x5368,o29x5347,o29x5404,o29x5889,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0029 : Tree := (.leaf
    [o29x5295,o29x5099,o29x5186,o29x5147,o29x5601,o29x4967,o29x5304,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0030 : Tree := (.split [o29x5237, o29x5284, o29x5170,
    o29x5073, o29x5342, o29x4949, o29x5319, o29x5346,
   o29x5101, o29x5149, o29x5187, o29x5150, o29x5246, o29x5174, o29x5155, o29x5252, o29x4983,
   o29x5156, o29x5257, o29x5389, o29x5159, o29x5344] q29x4f5_part_0026 q29x4f5_part_0027
    q29x4f5_part_0028 q29x4f5_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0031 : Tree := (.leaf [o29x5405, o29x5174, o29x5033,
    o29x5402])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0032 : Tree := (.leaf [o29x5174,o29x6148])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0033 : Tree := (.leaf
    [o29x5545,o29x5798,o29x5405,o29x5033,o29x5402,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0034 : Tree := (.leaf [o29x5545,o29x6008,o29x6148])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0035 : Tree := (.split [o29x5237, o29x5073, o29x5342,
    o29x5371, o29x5891, o29x5208, o29x5319, o29x5601,
   o29x5149, o29x5150, o29x5025, o29x5368, o29x5362, o29x5155, o29x6141, o29x5889, o29x5199,
   o29x5156, o29x5410, o29x5389, o29x5159] q29x4f5_part_0031 q29x4f5_part_0032 q29x4f5_part_0033
    q29x4f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0036 : Tree := (.leaf [o29x5284, o29x5186, o29x5073,
    o29x5891, o29x4949, o29x5149, o29x5150,
   o29x5368, o29x5252, o29x5199, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0037 : Tree := (.leaf [o29x5295, o29x5284, o29x5186,
    o29x5073, o29x4949, o29x5149, o29x5155, o29x5304,
   o29x5156, o29x5257, o29x6149])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0038 : Tree := (.leaf
    [o29x5073,o29x5545,o29x5891,o29x5368,o29x5304,o29x5156,o29x6145])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0039 : Tree := (.leaf
    [o29x5295,o29x5186,o29x5891,o29x6021,o29x5304,o29x5156,o29x6149])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0040 : Tree := (.split [o29x5237, o29x5170, o29x5342,
    o29x5208, o29x5319, o29x5346, o29x5601, o29x5843,
   o29x5187, o29x6068, o29x5404, o29x5174, o29x6148, o29x4983, o29x5889, o29x5389, o29x5159,
   o29x5344] q29x4f5_part_0036 q29x4f5_part_0037 q29x4f5_part_0038 q29x4f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0041 : Tree := (.split [o29x5203, o29x5006, o29x5266,
    o29x5204, o29x4946, o29x5310, o29x5318, o29x5171,
   o29x5267, o29x5366, o29x5282, o29x5363, o29x5178, o29x6041, o29x4954, o29x5104, o29x5369,
   o29x5212, o29x5109, o29x5384, o29x5088, o29x5173, o29x5112, o29x5324, o29x5293, o29x5408,
   o29x5248, o29x5249, o29x5339, o29x5326, o29x5036, o29x6142, o29x5388, o29x4976, o29x5340,
   o29x5314, o29x5376, o29x5385, o29x5205, o29x5255, o29x5621, o29x5123, o29x5400, o29x5231,
   o29x6147, o29x5328, o29x5308, o29x5218, o29x5167, o29x5378, o29x5200] q29x4f5_part_0025
    q29x4f5_part_0030 q29x4f5_part_0035 q29x4f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0042 : Tree := (.leaf [o29x5336, o29x5900, o29x5436,
    o29x5424,
   o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0043 : Tree := (.leaf
    [o29x5585,o29x5319,o29x5436,o29x5424,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0044 : Tree := (.leaf [o29x5585,o29x5489,o29x5319,o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0045 : Tree := (.leaf [o29x5585,o29x5489,o29x5319])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0046 : Tree := (.split [o29x5482, o29x5542, o29x5397,
    o29x5198, o29x5819, o29x5892,
   o29x5112, o29x5324, o29x5293, o29x5199] q29x4f5_part_0042 q29x4f5_part_0043 q29x4f5_part_0044
    q29x4f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0047 : Tree := (.leaf [o29x5099, o29x5010, o29x5336,
   o29x4947, o29x5103, o29x5819, o29x5792, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0048 : Tree := (.leaf
    [o29x5266,o29x5010,o29x5073,o29x5310,o29x5109,o29x6151,o29x6145])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0049 : Tree := (.leaf [o29x5585,o29x5482,o29x5819])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0050 : Tree := (.leaf [o29x5585,o29x5310,o29x5819,o29x5523])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0051 : Tree := (.split [o29x5267, o29x5319, o29x5104,
    o29x5112, o29x5324, o29x5293, o29x5339, o29x6146,
   o29x5314, o29x5123, o29x5874, o29x5199, o29x6049] q29x4f5_part_0047 q29x4f5_part_0048
    q29x4f5_part_0049 q29x4f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0052 : Tree := (.leaf [o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0053 : Tree := (.leaf [o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0055 : Tree := (.leaf [o29x5580,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0056 : Tree := (.split
    [o29x5585,o29x5482,o29x5489,o29x5319,o29x5819] q29x4f5_part_0052 q29x4f5_part_0053
    q29x4f5_part_0054 q29x4f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0057 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0058 : Tree := (.leaf [o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0059 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0060 : Tree := (.leaf [o29x5635,o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0061 : Tree := (.split [o29x5585, o29x5489, o29x5319,
    o29x5819, o29x6153, o29x6146, o29x5523, o29x6049,
   o29x6152] q29x4f5_part_0057 q29x4f5_part_0058 q29x4f5_part_0059 q29x4f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0062 : Tree := (.split [o29x5203, o29x5092, o29x5817,
    o29x5842, o29x5545, o29x6150, o29x5371, o29x5171,
   o29x5891, o29x5208, o29x5366, o29x5601, o29x5363, o29x5150, o29x5798, o29x5405, o29x5277,
   o29x5552, o29x5609, o29x5815, o29x5368, o29x5781, o29x5404, o29x5783, o29x5081, o29x5362,
   o29x5595, o29x5880, o29x5033, o29x5938, o29x5888, o29x4976, o29x5835, o29x4987, o29x5358,
   o29x5518, o29x5255, o29x5889, o29x5156, o29x6144, o29x4993, o29x5898, o29x5878, o29x5200,
   o29x5143, o29x5802] q29x4f5_part_0046 q29x4f5_part_0051 q29x4f5_part_0056 q29x4f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0063 : Tree := (.leaf [o29x5006, o29x5266, o29x5371,
   o29x5405, o29x5025, o29x5362, o29x5033, o29x5326, o29x5199, o29x6145, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0064 : Tree := (.leaf
    [o29x5006,o29x5266,o29x5237,o29x5371,o29x5843,o29x5025,o29x5212,o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0065 : Tree := (.leaf
    [o29x5585,o29x5783,o29x5033,o29x6144,o29x4993,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0066 : Tree := (.leaf [o29x5843, o29x5847, o29x6008,
    o29x5326, o29x5304, o29x5218, o29x5678, o29x6165,
   o29x6166, o29x6167])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0067 : Tree := (.split [o29x5203, o29x5817, o29x5842,
    o29x4946, o29x5171,
   o29x5267, o29x5366, o29x5178, o29x5150, o29x5103, o29x5815, o29x5368, o29x5173, o29x5112,
   o29x5324, o29x5938, o29x5036, o29x5402, o29x4976, o29x5340, o29x5376, o29x4987, o29x6151,
   o29x5167, o29x5410, o29x5459, o29x5200, o29x5905] q29x4f5_part_0063 q29x4f5_part_0064
    q29x4f5_part_0065 q29x4f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0068 : Tree := (.leaf [o29x5235, o29x5847, o29x5025,
    o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0069 : Tree := (.leaf [o29x5235,o29x5170,o29x6021,o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0070 : Tree := (.leaf [o29x5847,o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0071 : Tree := (.leaf [o29x5464,o29x5847])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0072 : Tree := (.split [o29x5295, o29x5203, o29x5817,
    o29x5317, o29x5237, o29x5452, o29x4946, o29x5267,
   o29x5366, o29x5843, o29x5178, o29x5368, o29x6008, o29x5173, o29x5289, o29x5324, o29x5408,
   o29x5326, o29x5036, o29x5340, o29x5304, o29x6151, o29x6168, o29x5218, o29x5678, o29x6149]
    q29x4f5_part_0068 q29x4f5_part_0069 q29x4f5_part_0070 q29x4f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0073 : Tree := (.leaf [o29x5092, o29x5033, o29x5523,
    o29x4993])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0074 : Tree := (.leaf [o29x5317,o29x5178])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0075 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0076 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0077 : Tree := (.split [o29x5585, o29x5203, o29x5817,
    o29x5842, o29x5150, o29x5847, o29x5368, o29x5961,
   o29x6008, o29x6169, o29x5500, o29x6153, o29x5410, o29x5678, o29x5531, o29x6165] q29x4f5_part_0073
    q29x4f5_part_0074 q29x4f5_part_0075 q29x4f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0078 : Tree := (.leaf [o29x5585, o29x5817, o29x5237])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0079 : Tree := (.leaf [o29x5464, o29x5237, o29x5336,
    o29x5238, o29x5368, o29x5326, o29x5036, o29x6171,
   o29x5340, o29x6172, o29x6048, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0080 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0081 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0082 : Tree := (.split [o29x5295, o29x5203, o29x5317,
    o29x5452, o29x5267, o29x5843, o29x5178, o29x5847,
   o29x6050, o29x5369, o29x5961, o29x6008, o29x5324, o29x5408, o29x6148, o29x6170, o29x6151,
   o29x6168, o29x5678, o29x6149] q29x4f5_part_0078 q29x4f5_part_0079 q29x4f5_part_0080
    q29x4f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0083 : Tree := (.split [o29x5204, o29x5342, o29x5545,
    o29x5310, o29x6150, o29x5318, o29x5891, o29x5208,
   o29x5319, o29x5282, o29x5601, o29x5363, o29x5830, o29x6041, o29x5609, o29x5104, o29x6154,
   o29x5109, o29x5384, o29x5088, o29x5902, o29x5404, o29x5595, o29x5880, o29x5293, o29x5339,
   o29x6146, o29x6155, o29x5915, o29x6142, o29x5967, o29x5388, o29x6156, o29x5314, o29x5385,
   o29x5835, o29x5119, o29x6157, o29x5518, o29x5255, o29x5889, o29x5621, o29x5123, o29x5400,
   o29x5156, o29x6158, o29x5094, o29x5931, o29x5328, o29x5378, o29x6049, o29x6159, o29x5389,
   o29x5263, o29x5086, o29x6043, o29x6160, o29x6161, o29x6162, o29x6163, o29x5143, o29x5135,
   o29x5973, o29x6152, o29x6164] q29x4f5_part_0067 q29x4f5_part_0072 q29x4f5_part_0077
    q29x4f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0084 : Tree := (.split [o29x5345, o29x5207, o29x5309,
    o29x5367, o29x5320, o29x5018, o29x5241,
    o29x5201, o29x5278, o29x4959, o29x5106, o29x5337, o29x5244, o29x5372, o29x5814, o29x5163,
    o29x5311, o29x6018, o29x5654, o29x5370, o29x5348, o29x5387, o29x6131, o29x5894, o29x5821,
    o29x5250, o29x6132, o29x5251, o29x6133, o29x5392, o29x6134, o29x5253, o29x5896, o29x5394,
    o29x5359, o29x5078, o29x5933, o29x5256, o29x5386, o29x6135, o29x5881, o29x5184, o29x6136,
    o29x5677, o29x6137, o29x5934, o29x6138, o29x6139, o29x5935, o29x6140, o29x5841, o29x5074,
    o29x5067, o29x5265] q29x4f5_part_0020 q29x4f5_part_0041 q29x4f5_part_0062 q29x4f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0085 : Tree := (.leaf [o29x5976, o29x5242])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0086 : Tree := (.leaf [o29x5464,o29x5976])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0088 : Tree := (.leaf [o29x5464,o29x5976])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0089 : Tree := (.split [o29x5203, o29x5099, o29x5161,
    o29x5147,
   o29x5101, o29x5240, o29x5278, o29x5105, o29x4959, o29x5155, o29x6142, o29x5933, o29x5156]
    q29x4f5_part_0085 q29x4f5_part_0086 q29x4f5_part_0087 q29x4f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0090 : Tree := (.leaf [o29x5203, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0091 : Tree := (.leaf [o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0092 : Tree := (.leaf [o29x5207,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0093 : Tree := (.leaf [o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0094 : Tree := (.split [o29x5464, o29x5296, o29x5236,
    o29x5316, o29x5302, o29x5276, o29x5101, o29x5018,
   o29x5976, o29x5245, o29x4962, o29x5429, o29x5097] q29x4f5_part_0090 q29x4f5_part_0091
    q29x4f5_part_0092 q29x4f5_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0095 : Tree := (.leaf [o29x5101, o29x5149, o29x5404,
    o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0096 : Tree := (.leaf [o29x5101,o29x5149,o29x5429,o29x6176])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0097 : Tree := (.leaf [o29x5404,o29x5573])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0098 : Tree := (.leaf [o29x5429])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0099 : Tree := (.split [o29x5464, o29x5207, o29x5601,
    o29x5018, o29x4959, o29x5340, o29x5933, o29x6135] q29x4f5_part_0095 q29x4f5_part_0096
    q29x4f5_part_0097 q29x4f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0100 : Tree := (.leaf [o29x5316, o29x5207,
   o29x5302, o29x5276])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0101 : Tree := (.leaf
    [o29x5236,o29x5316,o29x5302,o29x5276,o29x5097])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0102 : Tree := (.leaf
    [o29x5207,o29x5601,o29x5404,o29x5340,o29x5933,o29x6011])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0103 : Tree := (.leaf
    [o29x5316,o29x5302,o29x5276,o29x5601,o29x6177])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0104 : Tree := (.split [o29x5464, o29x5147, o29x5101,
    o29x6021, o29x5372, o29x5322, o29x5163, o29x4962,
   o29x5429, o29x6002, o29x5327, o29x5331, o29x6135, o29x5525] q29x4f5_part_0100 q29x4f5_part_0101
    q29x4f5_part_0102 q29x4f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0105 : Tree := (.split [o29x5235, o29x5929, o29x5297,
    o29x5237, o29x5284, o29x5298, o29x5170, o29x5186,
   o29x5336, o29x4946, o29x4949, o29x5282, o29x5321, o29x5172, o29x5106, o29x5212, o29x6042,
   o29x6102, o29x5088, o29x5174, o29x5248, o29x5249, o29x5339, o29x6003, o29x5326, o29x5036,
   o29x5314, o29x5385, o29x4988, o29x5255, o29x5123, o29x5256, o29x5257, o29x5258, o29x4992,
   o29x5087, o29x5218, o29x5167, o29x5807] q29x4f5_part_0089 q29x4f5_part_0094 q29x4f5_part_0099
    q29x4f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0107 : Tree := (.leaf [o29x5332])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0108 : Tree := (.leaf [o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0109 : Tree := (.leaf [o29x5332])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0110 : Tree := (.split [o29x5464, o29x5236, o29x5097]
    q29x4f5_part_0106 q29x4f5_part_0107 q29x4f5_part_0108 q29x4f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0111 : Tree := (.leaf [o29x5333,o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0112 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0113 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0114 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0115 : Tree := (.split [o29x5236,o29x5329,o29x5332,o29x5272]
    q29x4f5_part_0111 q29x4f5_part_0112 q29x4f5_part_0113 q29x4f5_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0116 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0117 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0118 : Tree := (.leaf [o29x5632,o29x5929,o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0119 : Tree := (.leaf [o29x5632,o29x5929,o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0120 : Tree := (.split [o29x5464,o29x5332,o29x5097,o29x5385]
    q29x4f5_part_0116 q29x4f5_part_0117 q29x4f5_part_0118 q29x4f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0121 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0122 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0125 : Tree := (.split [o29x5632,o29x5329,o29x5333,o29x5512]
    q29x4f5_part_0121 q29x4f5_part_0122 q29x4f5_part_0123 q29x4f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0126 : Tree := (.split [o29x5235, o29x5296, o29x5316,
    o29x5302, o29x5297, o29x5237, o29x5284, o29x5298,
   o29x5170, o29x5186, o29x5336, o29x5147, o29x4949, o29x5276, o29x5282, o29x5101, o29x5321,
   o29x5240, o29x5303, o29x5245, o29x5322, o29x6102, o29x5299, o29x6008, o29x5088, o29x5429,
   o29x6002, o29x5289, o29x5323, o29x5325, o29x6006, o29x5174, o29x5248, o29x5249, o29x5564,
   o29x6003, o29x5326, o29x4974, o29x5290, o29x5327, o29x4985, o29x5331, o29x5462, o29x5258,
   o29x5292, o29x6005, o29x5614] q29x4f5_part_0110 q29x4f5_part_0115 q29x4f5_part_0120
    q29x4f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0127 : Tree := (.leaf [o29x5235, o29x5891, o29x5208,
    o29x5212, o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0128 : Tree := (.leaf
    [o29x5235,o29x4949,o29x5212,o29x6042,o29x5340,o29x4988,o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0129 : Tree := (.leaf [o29x5647, o29x5891, o29x5208,
    o29x5609, o29x6050, o29x6142, o29x6180, o29x5340,
   o29x5327, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0130 : Tree := (.leaf
    [o29x5632,o29x5647,o29x5172,o29x5610,o29x6180,o29x6181,o29x5327,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0131 : Tree := (.split [o29x5207,
   o29x5237, o29x5186, o29x5336, o29x4946, o29x5447, o29x5018, o29x5278, o29x6021, o29x4959,
   o29x5106, o29x5595, o29x5036, o29x5573, o29x5423, o29x6135, o29x5258, o29x5218, o29x6137,
   o29x5644, o29x6012] q29x4f5_part_0127 q29x4f5_part_0128 q29x4f5_part_0129 q29x4f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0132 : Tree := (.leaf [o29x5235, o29x5207, o29x5212,
   o29x5429])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0133 : Tree := (.leaf
    [o29x5235,o29x5316,o29x5302,o29x5147,o29x6102])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0134 : Tree := (.leaf [o29x5207,o29x4946,o29x5638,o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0135 : Tree := (.leaf
    [o29x5316,o29x5207,o29x5302,o29x5638,o29x5656])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0136 : Tree := (.split [o29x5632, o29x5170, o29x5186,
    o29x5336, o29x5647, o29x4949, o29x5148, o29x6021,
   o29x5172, o29x6042, o29x5322, o29x5180, o29x6013, o29x5323, o29x5449, o29x5036, o29x6181,
   o29x5327, o29x6182, o29x6135, o29x5258, o29x5525, o29x6005, o29x5527, o29x6048, o29x5218,
   o29x6137, o29x5644, o29x5877, o29x6183, o29x6012] q29x4f5_part_0132 q29x4f5_part_0133
    q29x4f5_part_0134 q29x4f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0137 : Tree := (.leaf [o29x5237, o29x5336, o29x4946,
    o29x5447,
   o29x5891, o29x5208, o29x5018, o29x6021, o29x5106, o29x5961, o29x5036, o29x6142, o29x5327,
   o29x5218, o29x6137, o29x5644])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0138 : Tree := (.leaf [o29x5336, o29x4946, o29x5447,
    o29x5018, o29x6021, o29x5106, o29x5610, o29x5036,
   o29x4973, o29x5327, o29x5218, o29x6137, o29x5644, o29x6012])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0139 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0140 : Tree := (.leaf [o29x5336, o29x6185, o29x5447,
    o29x5634, o29x5635, o29x6021, o29x5610, o29x5327,
   o29x6182, o29x6186, o29x5218, o29x5644, o29x6012])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0141 : Tree := (.split [o29x5632, o29x5203, o29x5647,
    o29x5545, o29x6050, o29x5278, o29x5638, o29x5595,
   o29x5449, o29x6180, o29x6184, o29x6048] q29x4f5_part_0137 q29x4f5_part_0138 q29x4f5_part_0139
    q29x4f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0142 : Tree := (.leaf [o29x5449,
   o29x5036, o29x4973, o29x6135])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0143 : Tree := (.leaf
    [o29x5316,o29x5299,o29x5449,o29x4973,o29x5656,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0144 : Tree := (.leaf [o29x5203,o29x5635])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0145 : Tree := (.leaf [o29x5203,o29x5635,o29x5983,o29x5706])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0146 : Tree := (.split [o29x5632, o29x5207, o29x5186,
    o29x5336, o29x6185, o29x5647, o29x5447, o29x5634,
   o29x6050, o29x6021, o29x5638, o29x5610, o29x5595, o29x5907, o29x5327, o29x6182, o29x6184,
   o29x6187, o29x5458, o29x6048, o29x5218, o29x5644, o29x6183, o29x6012] q29x4f5_part_0142
    q29x4f5_part_0143 q29x4f5_part_0144 q29x4f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0147 : Tree := (.split [o29x5464, o29x5929, o29x5297,
    o29x5452, o29x5298, o29x5282, o29x5601, o29x5238,
   o29x5321, o29x5303, o29x5372, o29x5163, o29x6008, o29x5088, o29x5902, o29x5404, o29x5154,
   o29x5339, o29x6155, o29x5597, o29x5909, o29x6003, o29x5326, o29x6178, o29x5314, o29x6133,
   o29x6134, o29x5385, o29x6151, o29x5255, o29x6179, o29x5881, o29x6011] q29x4f5_part_0131
    q29x4f5_part_0136 q29x4f5_part_0141 q29x4f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0148 : Tree := (.leaf [o29x5235, o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0149 : Tree := (.leaf [o29x5235,o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0150 : Tree := (.leaf [o29x5147,o29x5449])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0151 : Tree := (.leaf [o29x5329,o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0152 : Tree := (.split [o29x5929, o29x5606, o29x5170,
    o29x5601, o29x5163, o29x5429,
   o29x6002, o29x5339, o29x5656, o29x5258, o29x5087, o29x5128] q29x4f5_part_0148 q29x4f5_part_0149
    q29x4f5_part_0150 q29x4f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0153 : Tree := (.leaf [o29x5235, o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0154 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0155 : Tree := (.leaf [o29x5929,o29x5510])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0156 : Tree := (.leaf [o29x5404,o29x5420,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0157 : Tree := (.split [o29x5296, o29x5329, o29x5606,
    o29x5170, o29x5147, o29x6002, o29x4974, o29x5656,
   o29x5258] q29x4f5_part_0153 q29x4f5_part_0154 q29x4f5_part_0155 q29x4f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0158 : Tree := (.leaf [o29x5447,
   o29x5148, o29x5163, o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0159 : Tree := (.leaf [o29x5329,o29x5606,o29x5170,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0160 : Tree := (.leaf [o29x5447,o29x5163])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0161 : Tree := (.leaf [o29x5329,o29x5148,o29x5510,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0162 : Tree := (.split [o29x5929, o29x5601, o29x6002,
    o29x5902, o29x5339, o29x5656, o29x6048] q29x4f5_part_0158 q29x4f5_part_0159 q29x4f5_part_0160
    q29x4f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0163 : Tree := (.leaf [o29x5170, o29x5147, o29x5339])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0164 : Tree := (.leaf [o29x5296,o29x5170,o29x5147,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0165 : Tree := (.leaf [o29x5232,o29x6050,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0166 : Tree := (.leaf [o29x5232,o29x6050,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0167 : Tree := (.split [o29x5929, o29x5329, o29x5148,
    o29x5601, o29x5226, o29x6002, o29x5510, o29x5656,
   o29x5258] q29x4f5_part_0163 q29x4f5_part_0164 q29x4f5_part_0165 q29x4f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0168 : Tree := (.split [o29x5632, o29x5316, o29x5302,
    o29x5297, o29x5452, o29x5333, o29x5298, o29x5186,
   o29x5336, o29x5647, o29x5974, o29x5282, o29x5238, o29x5636, o29x6021, o29x6042, o29x5322,
   o29x5180, o29x5299, o29x6008, o29x5152, o29x6013, o29x5638, o29x5289, o29x5154, o29x5323,
   o29x5332, o29x5610, o29x5639, o29x5597, o29x5909, o29x6003, o29x5326, o29x6178, o29x5327,
   o29x6182, o29x6188, o29x5458, o29x5525, o29x6005, o29x5527, o29x5218, o29x6011, o29x5644,
   o29x6183, o29x6012] q29x4f5_part_0152 q29x4f5_part_0157 q29x4f5_part_0162 q29x4f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0169 : Tree := (.split [o29x5295, o29x5317, o29x5342,
    o29x5330, o29x5310, o29x5318, o29x5267, o29x5319,
   o29x5320, o29x5843, o29x5178, o29x5239, o29x5343, o29x6068, o29x5369, o29x5109, o29x5337,
   o29x5979, o29x5151, o29x5311, o29x5384, o29x5998, o29x5077, o29x5324, o29x5408, o29x5456,
   o29x5915, o29x5999, o29x5391, o29x5388, o29x5641, o29x6045, o29x6171, o29x6173, o29x5304,
   o29x5090, o29x5119, o29x5188, o29x6168, o29x6172, o29x5205, o29x5889, o29x5621, o29x6174,
   o29x5400, o29x6175, o29x6147, o29x5328, o29x5459, o29x5580, o29x6014, o29x6159, o29x6052]
    q29x4f5_part_0105 q29x4f5_part_0126 q29x4f5_part_0147 q29x4f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0170 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0171 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0172 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0173 : Tree := (.leaf
    [o29x5298,o29x5607,o29x5616,o29x5287,o29x5983,o29x5907,o29x6182,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0174 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0175 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0176 : Tree := (.split [o29x6185, o29x5267, o29x6021,
    o29x5109, o29x6058, o29x5154, o29x5332, o29x5610,
   o29x5326, o29x6173, o29x6133, o29x5327, o29x5090, o29x5119, o29x5706, o29x5328, o29x5528,
   o29x6012] q29x4f5_part_0172 q29x4f5_part_0173 q29x4f5_part_0174 q29x4f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0177 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0178 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0179 : Tree := (.split [o29x5203, o29x5929, o29x5317,
    o29x5452,
   o29x5342, o29x5545, o29x5901, o29x5318, o29x5319, o29x5843, o29x5178, o29x5830, o29x6154,
   o29x5306, o29x5369, o29x5372, o29x6008, o29x5088, o29x6196, o29x5902, o29x5595, o29x5456,
   o29x6155, o29x6180, o29x5304, o29x5613, o29x5259, o29x5531, o29x6197] q29x4f5_part_0171
    q29x4f5_part_0176 q29x4f5_part_0177 q29x4f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0180 : Tree := (.leaf [o29x5316, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0181 : Tree := (.leaf [o29x5316,o29x5445,o29x6002,o29x5510])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0182 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0183 : Tree := (.leaf [o29x5296,o29x5445,o29x5653,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0184 : Tree := (.split [o29x5203, o29x5929, o29x5302,
    o29x5267, o29x5974, o29x5287, o29x5178, o29x5239,
   o29x5343, o29x5109, o29x5088, o29x6155, o29x5090, o29x5119, o29x5188, o29x5328, o29x5898,
   o29x6012] q29x4f5_part_0180 q29x4f5_part_0181 q29x4f5_part_0182 q29x4f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0185 : Tree := (.leaf [o29x5329, o29x5915, o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0186 : Tree := (.leaf [o29x5296,o29x5329,o29x5446,o29x5915])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0187 : Tree := (.leaf [o29x5203,o29x5296,o29x5119])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0188 : Tree := (.leaf [o29x5203,o29x5296,o29x5446])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0189 : Tree := (.split [o29x5929, o29x5316, o29x5302,
    o29x5445, o29x5336, o29x5232, o29x5267, o29x5974,
   o29x5287, o29x5178, o29x5226, o29x5151, o29x5980, o29x6002, o29x6013, o29x5653, o29x5391,
   o29x5620, o29x5090, o29x5328, o29x5709, o29x6012] q29x4f5_part_0185 q29x4f5_part_0186
    q29x4f5_part_0187 q29x4f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0190 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0191 : Tree := (.leaf [o29x5929, o29x5232, o29x5267,
    o29x5226])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0192 : Tree := (.leaf
    [o29x5929,o29x5316,o29x5232,o29x5267,o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0193 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0194 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0195 : Tree := (.split [o29x5203, o29x5296, o29x5445,
    o29x5318, o29x5974, o29x5287, o29x5491, o29x5653,
   o29x5154, o29x5391, o29x5612, o29x5613, o29x5933, o29x5990, o29x6187, o29x5328, o29x5709,
   o29x6012] q29x4f5_part_0191 q29x4f5_part_0192 q29x4f5_part_0193 q29x4f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0196 : Tree := (.split [o29x5317, o29x5284, o29x5333,
    o29x5330, o29x5607, o29x5616, o29x5608, o29x5843,
   o29x5201, o29x6021, o29x5306, o29x5369, o29x5372, o29x5180, o29x6008, o29x6196, o29x5375,
   o29x5153, o29x5454, o29x5332, o29x5455, o29x5610, o29x5983, o29x5456, o29x6198, o29x5697,
   o29x5300, o29x6173, o29x5304, o29x5987, o29x5385, o29x6182, o29x6188, o29x5656, o29x5706,
   o29x5458, o29x6005, o29x5614, o29x5259, o29x5528, o29x6183, o29x6027, o29x6199, o29x5711]
    q29x4f5_part_0184 q29x4f5_part_0189 q29x4f5_part_0190 q29x4f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0197 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0198 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0199 : Tree := (.split [o29x5295, o29x5632, o29x5647,
    o29x5310, o29x5346, o29x5282, o29x5601, o29x5634,
   o29x5238, o29x5924, o29x5635, o29x5636, o29x6050, o29x5496, o29x5311, o29x5384, o29x5638,
   o29x5404, o29x5324, o29x6189, o29x6190, o29x5639, o29x5996, o29x5597, o29x5909, o29x6004,
   o29x6191, o29x6178, o29x5641, o29x5516, o29x6143, o29x6170, o29x6134, o29x6192, o29x6193,
   o29x6184, o29x5643, o29x6179, o29x6194, o29x6048, o29x5308, o29x5378, o29x6011, o29x5900,
   o29x6049, o29x5644, o29x5680, o29x6195] q29x4f5_part_0179 q29x4f5_part_0196 q29x4f5_part_0197
    q29x4f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x4f5_part_0200 : Tree := (.split [] q29x4f5_part_0084 q29x4f5_part_0169
    q29x4f5_part_0170 q29x4f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x4f5 : Tree := q29x4f5_part_0200
theorem okq29x4f5 : (covered 29 dirs29 (2, 1, 4) (0, 0, -1) (1, 1, 0) q29x4f5 |||
  (sunMask% [
      "80011z40/88a2z20/1z15/5z10/400008z128/202084800000000410d8z37/109z19/480000000",
      "0082z447/2z35/440800214z17/5z253/8z16/20009z52/12z32/1z143/400824801849z24/804",
      "048z13/10920240000000024004z264/9444z16/511000000000111000002z11/8z147/4894z34",
      "/12z10/108z11/az350/1z57/2z41/80209080020908z53/4z221/4z36/2000042z13/4z80/800",
      "0000002z121/1082z22/208z24/8z21/14000000001z97/1z345/1401108000000008122300000",
      "00002446z34/884z10/8cz11/3000000004z1356/10100800884z31/84z65/2200001z87/218z3",
      "9/184z18/c000184000529z111/1z39/8004z193/8z47/82z20/240000001z21/2400000024z69",
      "/4z18/22z13/60004z216/21z80/2z129/84z27/2z27/4z19/88000000200000004z11/101z139",
      "/1z297/7b00841ec02103601081601082c0210400000804200042z33/4z10/1z113/82z19/11z3",
      "3/2z833/1820028000000410014020028z27/14z30/1z25/2z100/4210000084z28/8z302/4804",
      "z46/148z10/12000040000008z112/4008z19/4z862/8227z47/89cz19/13800000000e000188z",
      "17/10442z46/1108z19/210000000004z23/26884z25/22808z15/1a23000000000a01088c0000",
      "4600000000080000000"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
