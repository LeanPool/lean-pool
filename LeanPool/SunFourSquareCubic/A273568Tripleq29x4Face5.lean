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
noncomputable def q29x4f5Part0000 : Tree := (.leaf [o29x5398])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0002 : Tree := (.leaf [o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0003 : Tree := (.leaf [o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0004 : Tree := (.split [o29x5092, o29x5099, o29x5010,
    o29x4947, o29x5403, o29x4950, o29x5282,
    o29x5405, o29x5041, o29x5066] q29x4f5Part0000 q29x4f5Part0001 q29x4f5Part0002
    q29x4f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0005 : Tree := (.leaf [o29x5099,
   o29x4942, o29x5100, o29x4955, o29x5109, o29x5402])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0006 : Tree := (.leaf
    [o29x5099,o29x5237,o29x5310,o29x5109,o29x4963,o29x5088,o29x5313,o29x5385])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0007 : Tree := (.leaf
    [o29x4942,o29x4947,o29x5403,o29x5405,o29x5402,o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0008 : Tree := (.leaf
    [o29x5237,o29x5310,o29x5109,o29x5088,o29x5402,o29x5888,o29x5385,o29x5889,o29x5231])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0009 : Tree := (.split [o29x5365, o29x5266, o29x4950,
    o29x5282, o29x5107, o29x5212, o29x5174] q29x4f5Part0005 q29x4f5Part0006 q29x4f5Part0007
    q29x4f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0010 : Tree := (.leaf [o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0012 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0013 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0014 : Tree := (.split [o29x5092, o29x5099, o29x5010,
    o29x5397, o29x5403, o29x5405, o29x5888, o29x5886,
   o29x5358, o29x5889, o29x5066] q29x4f5Part0010 q29x4f5Part0011 q29x4f5Part0012
    q29x4f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0015 : Tree := (.leaf [o29x5092, o29x4947, o29x5403])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0016 : Tree := (.leaf
    [o29x5365,o29x5237,o29x5310,o29x5109,o29x5385])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0017 : Tree := (.leaf [o29x5092,o29x4947,o29x5403,o29x5198])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0018 : Tree := (.leaf
    [o29x5545,o29x5310,o29x5798,o29x5109,o29x5385,o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0019 : Tree := (.split [o29x5266, o29x5010, o29x5282,
    o29x6041, o29x5405, o29x5212, o29x5088, o29x6146,
   o29x5388, o29x5402, o29x5888, o29x5889, o29x5897] q29x4f5Part0015 q29x4f5Part0016
    q29x4f5Part0017 q29x4f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0020 : Tree := (.split [o29x5203, o29x5006, o29x5204,
    o29x5073, o29x5336, o29x4946,
    o29x5371, o29x5171, o29x5267, o29x5891, o29x5093, o29x5208, o29x5366, o29x5601, o29x5363,
    o29x5178, o29x5150, o29x5103, o29x5025, o29x5368, o29x5104, o29x5384, o29x5404, o29x5112,
    o29x5362, o29x5595, o29x5880, o29x5293, o29x5893, o29x5033, o29x5155, o29x5339, o29x5356,
    o29x6141, o29x5326, o29x5036, o29x6142, o29x5391, o29x4976, o29x5314, o29x6143, o29x5393,
    o29x5376, o29x5255, o29x5123, o29x5874, o29x5400, o29x5199, o29x5156, o29x6144, o29x6145,
    o29x5308, o29x5167, o29x5410, o29x5378, o29x5200, o29x5389, o29x5048, o29x5159, o29x5143,
    o29x5135] q29x4f5Part0004 q29x4f5Part0009 q29x4f5Part0014 q29x4f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0021 : Tree := (.leaf [o29x5099, o29x5365, o29x4949,
    o29x4950, o29x4963, o29x5313, o29x5033])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0022 : Tree := (.leaf
    [o29x5099,o29x5342,o29x4949,o29x5346,o29x5246,o29x5313])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0023 : Tree := (.leaf [o29x5342,o29x5033,o29x5889,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0024 : Tree := (.leaf [o29x5342,o29x4949,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0025 : Tree := (.split [o29x5237,
   o29x5073, o29x5371, o29x5891, o29x5208, o29x5101, o29x5601, o29x5149, o29x5187, o29x5150,
   o29x5025, o29x5368, o29x5347, o29x5362, o29x5174, o29x5252, o29x5199, o29x5156, o29x5389,
   o29x5159] q29x4f5Part0021 q29x4f5Part0022 q29x4f5Part0023 q29x4f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0026 : Tree := (.leaf [o29x5099, o29x5297, o29x5601,
   o29x5347, o29x4967, o29x5313, o29x5381, o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0027 : Tree := (.leaf
    [o29x5297,o29x5161,o29x5147,o29x5242,o29x5347,o29x5110,o29x4967,o29x5304,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0028 : Tree := (.leaf
    [o29x5208,o29x5601,o29x5368,o29x5347,o29x5404,o29x5889,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0029 : Tree := (.leaf
    [o29x5295,o29x5099,o29x5186,o29x5147,o29x5601,o29x4967,o29x5304,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0030 : Tree := (.split [o29x5237, o29x5284, o29x5170,
    o29x5073, o29x5342, o29x4949, o29x5319, o29x5346,
   o29x5101, o29x5149, o29x5187, o29x5150, o29x5246, o29x5174, o29x5155, o29x5252, o29x4983,
   o29x5156, o29x5257, o29x5389, o29x5159, o29x5344] q29x4f5Part0026 q29x4f5Part0027
    q29x4f5Part0028 q29x4f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0031 : Tree := (.leaf [o29x5405, o29x5174, o29x5033,
    o29x5402])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0032 : Tree := (.leaf [o29x5174,o29x6148])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0033 : Tree := (.leaf
    [o29x5545,o29x5798,o29x5405,o29x5033,o29x5402,o29x5897])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0034 : Tree := (.leaf [o29x5545,o29x6008,o29x6148])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0035 : Tree := (.split [o29x5237, o29x5073, o29x5342,
    o29x5371, o29x5891, o29x5208, o29x5319, o29x5601,
   o29x5149, o29x5150, o29x5025, o29x5368, o29x5362, o29x5155, o29x6141, o29x5889, o29x5199,
   o29x5156, o29x5410, o29x5389, o29x5159] q29x4f5Part0031 q29x4f5Part0032 q29x4f5Part0033
    q29x4f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0036 : Tree := (.leaf [o29x5284, o29x5186, o29x5073,
    o29x5891, o29x4949, o29x5149, o29x5150,
   o29x5368, o29x5252, o29x5199, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0037 : Tree := (.leaf [o29x5295, o29x5284, o29x5186,
    o29x5073, o29x4949, o29x5149, o29x5155, o29x5304,
   o29x5156, o29x5257, o29x6149])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0038 : Tree := (.leaf
    [o29x5073,o29x5545,o29x5891,o29x5368,o29x5304,o29x5156,o29x6145])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0039 : Tree := (.leaf
    [o29x5295,o29x5186,o29x5891,o29x6021,o29x5304,o29x5156,o29x6149])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0040 : Tree := (.split [o29x5237, o29x5170, o29x5342,
    o29x5208, o29x5319, o29x5346, o29x5601, o29x5843,
   o29x5187, o29x6068, o29x5404, o29x5174, o29x6148, o29x4983, o29x5889, o29x5389, o29x5159,
   o29x5344] q29x4f5Part0036 q29x4f5Part0037 q29x4f5Part0038 q29x4f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0041 : Tree := (.split [o29x5203, o29x5006, o29x5266,
    o29x5204, o29x4946, o29x5310, o29x5318, o29x5171,
   o29x5267, o29x5366, o29x5282, o29x5363, o29x5178, o29x6041, o29x4954, o29x5104, o29x5369,
   o29x5212, o29x5109, o29x5384, o29x5088, o29x5173, o29x5112, o29x5324, o29x5293, o29x5408,
   o29x5248, o29x5249, o29x5339, o29x5326, o29x5036, o29x6142, o29x5388, o29x4976, o29x5340,
   o29x5314, o29x5376, o29x5385, o29x5205, o29x5255, o29x5621, o29x5123, o29x5400, o29x5231,
   o29x6147, o29x5328, o29x5308, o29x5218, o29x5167, o29x5378, o29x5200] q29x4f5Part0025
    q29x4f5Part0030 q29x4f5Part0035 q29x4f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0042 : Tree := (.leaf [o29x5336, o29x5900, o29x5436,
    o29x5424,
   o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0043 : Tree := (.leaf
    [o29x5585,o29x5319,o29x5436,o29x5424,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0044 : Tree := (.leaf [o29x5585,o29x5489,o29x5319,o29x5436])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0045 : Tree := (.leaf [o29x5585,o29x5489,o29x5319])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0046 : Tree := (.split [o29x5482, o29x5542, o29x5397,
    o29x5198, o29x5819, o29x5892,
   o29x5112, o29x5324, o29x5293, o29x5199] q29x4f5Part0042 q29x4f5Part0043 q29x4f5Part0044
    q29x4f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0047 : Tree := (.leaf [o29x5099, o29x5010, o29x5336,
   o29x4947, o29x5103, o29x5819, o29x5792, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0048 : Tree := (.leaf
    [o29x5266,o29x5010,o29x5073,o29x5310,o29x5109,o29x6151,o29x6145])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0049 : Tree := (.leaf [o29x5585,o29x5482,o29x5819])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0050 : Tree := (.leaf [o29x5585,o29x5310,o29x5819,o29x5523])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0051 : Tree := (.split [o29x5267, o29x5319, o29x5104,
    o29x5112, o29x5324, o29x5293, o29x5339, o29x6146,
   o29x5314, o29x5123, o29x5874, o29x5199, o29x6049] q29x4f5Part0047 q29x4f5Part0048
    q29x4f5Part0049 q29x4f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0052 : Tree := (.leaf [o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0053 : Tree := (.leaf [o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0055 : Tree := (.leaf [o29x5580,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0056 : Tree := (.split
    [o29x5585,o29x5482,o29x5489,o29x5319,o29x5819] q29x4f5Part0052 q29x4f5Part0053
    q29x4f5Part0054 q29x4f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0057 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0058 : Tree := (.leaf [o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0059 : Tree := (.leaf [o29x5482])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0060 : Tree := (.leaf [o29x5635,o29x5104])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0061 : Tree := (.split [o29x5585, o29x5489, o29x5319,
    o29x5819, o29x6153, o29x6146, o29x5523, o29x6049,
   o29x6152] q29x4f5Part0057 q29x4f5Part0058 q29x4f5Part0059 q29x4f5Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0062 : Tree := (.split [o29x5203, o29x5092, o29x5817,
    o29x5842, o29x5545, o29x6150, o29x5371, o29x5171,
   o29x5891, o29x5208, o29x5366, o29x5601, o29x5363, o29x5150, o29x5798, o29x5405, o29x5277,
   o29x5552, o29x5609, o29x5815, o29x5368, o29x5781, o29x5404, o29x5783, o29x5081, o29x5362,
   o29x5595, o29x5880, o29x5033, o29x5938, o29x5888, o29x4976, o29x5835, o29x4987, o29x5358,
   o29x5518, o29x5255, o29x5889, o29x5156, o29x6144, o29x4993, o29x5898, o29x5878, o29x5200,
   o29x5143, o29x5802] q29x4f5Part0046 q29x4f5Part0051 q29x4f5Part0056 q29x4f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0063 : Tree := (.leaf [o29x5006, o29x5266, o29x5371,
   o29x5405, o29x5025, o29x5362, o29x5033, o29x5326, o29x5199, o29x6145, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0064 : Tree := (.leaf
    [o29x5006,o29x5266,o29x5237,o29x5371,o29x5843,o29x5025,o29x5212,o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0065 : Tree := (.leaf
    [o29x5585,o29x5783,o29x5033,o29x6144,o29x4993,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0066 : Tree := (.leaf [o29x5843, o29x5847, o29x6008,
    o29x5326, o29x5304, o29x5218, o29x5678, o29x6165,
   o29x6166, o29x6167])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0067 : Tree := (.split [o29x5203, o29x5817, o29x5842,
    o29x4946, o29x5171,
   o29x5267, o29x5366, o29x5178, o29x5150, o29x5103, o29x5815, o29x5368, o29x5173, o29x5112,
   o29x5324, o29x5938, o29x5036, o29x5402, o29x4976, o29x5340, o29x5376, o29x4987, o29x6151,
   o29x5167, o29x5410, o29x5459, o29x5200, o29x5905] q29x4f5Part0063 q29x4f5Part0064
    q29x4f5Part0065 q29x4f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0068 : Tree := (.leaf [o29x5235, o29x5847, o29x5025,
    o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0069 : Tree := (.leaf [o29x5235,o29x5170,o29x6021,o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0070 : Tree := (.leaf [o29x5847,o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0071 : Tree := (.leaf [o29x5464,o29x5847])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0072 : Tree := (.split [o29x5295, o29x5203, o29x5817,
    o29x5317, o29x5237, o29x5452, o29x4946, o29x5267,
   o29x5366, o29x5843, o29x5178, o29x5368, o29x6008, o29x5173, o29x5289, o29x5324, o29x5408,
   o29x5326, o29x5036, o29x5340, o29x5304, o29x6151, o29x6168, o29x5218, o29x5678, o29x6149]
    q29x4f5Part0068 q29x4f5Part0069 q29x4f5Part0070 q29x4f5Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0073 : Tree := (.leaf [o29x5092, o29x5033, o29x5523,
    o29x4993])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0074 : Tree := (.leaf [o29x5317,o29x5178])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0075 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0076 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0077 : Tree := (.split [o29x5585, o29x5203, o29x5817,
    o29x5842, o29x5150, o29x5847, o29x5368, o29x5961,
   o29x6008, o29x6169, o29x5500, o29x6153, o29x5410, o29x5678, o29x5531, o29x6165] q29x4f5Part0073
    q29x4f5Part0074 q29x4f5Part0075 q29x4f5Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0078 : Tree := (.leaf [o29x5585, o29x5817, o29x5237])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0079 : Tree := (.leaf [o29x5464, o29x5237, o29x5336,
    o29x5238, o29x5368, o29x5326, o29x5036, o29x6171,
   o29x5340, o29x6172, o29x6048, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0080 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0081 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0082 : Tree := (.split [o29x5295, o29x5203, o29x5317,
    o29x5452, o29x5267, o29x5843, o29x5178, o29x5847,
   o29x6050, o29x5369, o29x5961, o29x6008, o29x5324, o29x5408, o29x6148, o29x6170, o29x6151,
   o29x6168, o29x5678, o29x6149] q29x4f5Part0078 q29x4f5Part0079 q29x4f5Part0080
    q29x4f5Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0083 : Tree := (.split [o29x5204, o29x5342, o29x5545,
    o29x5310, o29x6150, o29x5318, o29x5891, o29x5208,
   o29x5319, o29x5282, o29x5601, o29x5363, o29x5830, o29x6041, o29x5609, o29x5104, o29x6154,
   o29x5109, o29x5384, o29x5088, o29x5902, o29x5404, o29x5595, o29x5880, o29x5293, o29x5339,
   o29x6146, o29x6155, o29x5915, o29x6142, o29x5967, o29x5388, o29x6156, o29x5314, o29x5385,
   o29x5835, o29x5119, o29x6157, o29x5518, o29x5255, o29x5889, o29x5621, o29x5123, o29x5400,
   o29x5156, o29x6158, o29x5094, o29x5931, o29x5328, o29x5378, o29x6049, o29x6159, o29x5389,
   o29x5263, o29x5086, o29x6043, o29x6160, o29x6161, o29x6162, o29x6163, o29x5143, o29x5135,
   o29x5973, o29x6152, o29x6164] q29x4f5Part0067 q29x4f5Part0072 q29x4f5Part0077
    q29x4f5Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0084 : Tree := (.split [o29x5345, o29x5207, o29x5309,
    o29x5367, o29x5320, o29x5018, o29x5241,
    o29x5201, o29x5278, o29x4959, o29x5106, o29x5337, o29x5244, o29x5372, o29x5814, o29x5163,
    o29x5311, o29x6018, o29x5654, o29x5370, o29x5348, o29x5387, o29x6131, o29x5894, o29x5821,
    o29x5250, o29x6132, o29x5251, o29x6133, o29x5392, o29x6134, o29x5253, o29x5896, o29x5394,
    o29x5359, o29x5078, o29x5933, o29x5256, o29x5386, o29x6135, o29x5881, o29x5184, o29x6136,
    o29x5677, o29x6137, o29x5934, o29x6138, o29x6139, o29x5935, o29x6140, o29x5841, o29x5074,
    o29x5067, o29x5265] q29x4f5Part0020 q29x4f5Part0041 q29x4f5Part0062 q29x4f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0085 : Tree := (.leaf [o29x5976, o29x5242])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0086 : Tree := (.leaf [o29x5464,o29x5976])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0088 : Tree := (.leaf [o29x5464,o29x5976])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0089 : Tree := (.split [o29x5203, o29x5099, o29x5161,
    o29x5147,
   o29x5101, o29x5240, o29x5278, o29x5105, o29x4959, o29x5155, o29x6142, o29x5933, o29x5156]
    q29x4f5Part0085 q29x4f5Part0086 q29x4f5Part0087 q29x4f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0090 : Tree := (.leaf [o29x5203, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0091 : Tree := (.leaf [o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0092 : Tree := (.leaf [o29x5207,o29x5327])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0093 : Tree := (.leaf [o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0094 : Tree := (.split [o29x5464, o29x5296, o29x5236,
    o29x5316, o29x5302, o29x5276, o29x5101, o29x5018,
   o29x5976, o29x5245, o29x4962, o29x5429, o29x5097] q29x4f5Part0090 q29x4f5Part0091
    q29x4f5Part0092 q29x4f5Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0095 : Tree := (.leaf [o29x5101, o29x5149, o29x5404,
    o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0096 : Tree := (.leaf [o29x5101,o29x5149,o29x5429,o29x6176])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0097 : Tree := (.leaf [o29x5404,o29x5573])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0098 : Tree := (.leaf [o29x5429])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0099 : Tree := (.split [o29x5464, o29x5207, o29x5601,
    o29x5018, o29x4959, o29x5340, o29x5933, o29x6135] q29x4f5Part0095 q29x4f5Part0096
    q29x4f5Part0097 q29x4f5Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0100 : Tree := (.leaf [o29x5316, o29x5207,
   o29x5302, o29x5276])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0101 : Tree := (.leaf
    [o29x5236,o29x5316,o29x5302,o29x5276,o29x5097])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0102 : Tree := (.leaf
    [o29x5207,o29x5601,o29x5404,o29x5340,o29x5933,o29x6011])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0103 : Tree := (.leaf
    [o29x5316,o29x5302,o29x5276,o29x5601,o29x6177])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0104 : Tree := (.split [o29x5464, o29x5147, o29x5101,
    o29x6021, o29x5372, o29x5322, o29x5163, o29x4962,
   o29x5429, o29x6002, o29x5327, o29x5331, o29x6135, o29x5525] q29x4f5Part0100 q29x4f5Part0101
    q29x4f5Part0102 q29x4f5Part0103)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0105 : Tree := (.split [o29x5235, o29x5929, o29x5297,
    o29x5237, o29x5284, o29x5298, o29x5170, o29x5186,
   o29x5336, o29x4946, o29x4949, o29x5282, o29x5321, o29x5172, o29x5106, o29x5212, o29x6042,
   o29x6102, o29x5088, o29x5174, o29x5248, o29x5249, o29x5339, o29x6003, o29x5326, o29x5036,
   o29x5314, o29x5385, o29x4988, o29x5255, o29x5123, o29x5256, o29x5257, o29x5258, o29x4992,
   o29x5087, o29x5218, o29x5167, o29x5807] q29x4f5Part0089 q29x4f5Part0094 q29x4f5Part0099
    q29x4f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0107 : Tree := (.leaf [o29x5332])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0108 : Tree := (.leaf [o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0109 : Tree := (.leaf [o29x5332])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0110 : Tree := (.split [o29x5464, o29x5236, o29x5097]
    q29x4f5Part0106 q29x4f5Part0107 q29x4f5Part0108 q29x4f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0111 : Tree := (.leaf [o29x5333,o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0112 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0113 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0114 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0115 : Tree := (.split [o29x5236,o29x5329,o29x5332,o29x5272]
    q29x4f5Part0111 q29x4f5Part0112 q29x4f5Part0113 q29x4f5Part0114)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0116 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0117 : Tree := (.leaf [o29x5632,o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0118 : Tree := (.leaf [o29x5632,o29x5929,o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0119 : Tree := (.leaf [o29x5632,o29x5929,o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0120 : Tree := (.split [o29x5464,o29x5332,o29x5097,o29x5385]
    q29x4f5Part0116 q29x4f5Part0117 q29x4f5Part0118 q29x4f5Part0119)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0121 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0122 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0125 : Tree := (.split [o29x5632,o29x5329,o29x5333,o29x5512]
    q29x4f5Part0121 q29x4f5Part0122 q29x4f5Part0123 q29x4f5Part0124)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0126 : Tree := (.split [o29x5235, o29x5296, o29x5316,
    o29x5302, o29x5297, o29x5237, o29x5284, o29x5298,
   o29x5170, o29x5186, o29x5336, o29x5147, o29x4949, o29x5276, o29x5282, o29x5101, o29x5321,
   o29x5240, o29x5303, o29x5245, o29x5322, o29x6102, o29x5299, o29x6008, o29x5088, o29x5429,
   o29x6002, o29x5289, o29x5323, o29x5325, o29x6006, o29x5174, o29x5248, o29x5249, o29x5564,
   o29x6003, o29x5326, o29x4974, o29x5290, o29x5327, o29x4985, o29x5331, o29x5462, o29x5258,
   o29x5292, o29x6005, o29x5614] q29x4f5Part0110 q29x4f5Part0115 q29x4f5Part0120
    q29x4f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0127 : Tree := (.leaf [o29x5235, o29x5891, o29x5208,
    o29x5212, o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0128 : Tree := (.leaf
    [o29x5235,o29x4949,o29x5212,o29x6042,o29x5340,o29x4988,o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0129 : Tree := (.leaf [o29x5647, o29x5891, o29x5208,
    o29x5609, o29x6050, o29x6142, o29x6180, o29x5340,
   o29x5327, o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0130 : Tree := (.leaf
    [o29x5632,o29x5647,o29x5172,o29x5610,o29x6180,o29x6181,o29x5327,o29x6048])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0131 : Tree := (.split [o29x5207,
   o29x5237, o29x5186, o29x5336, o29x4946, o29x5447, o29x5018, o29x5278, o29x6021, o29x4959,
   o29x5106, o29x5595, o29x5036, o29x5573, o29x5423, o29x6135, o29x5258, o29x5218, o29x6137,
   o29x5644, o29x6012] q29x4f5Part0127 q29x4f5Part0128 q29x4f5Part0129 q29x4f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0132 : Tree := (.leaf [o29x5235, o29x5207, o29x5212,
   o29x5429])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0133 : Tree := (.leaf
    [o29x5235,o29x5316,o29x5302,o29x5147,o29x6102])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0134 : Tree := (.leaf [o29x5207,o29x4946,o29x5638,o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0135 : Tree := (.leaf
    [o29x5316,o29x5207,o29x5302,o29x5638,o29x5656])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0136 : Tree := (.split [o29x5632, o29x5170, o29x5186,
    o29x5336, o29x5647, o29x4949, o29x5148, o29x6021,
   o29x5172, o29x6042, o29x5322, o29x5180, o29x6013, o29x5323, o29x5449, o29x5036, o29x6181,
   o29x5327, o29x6182, o29x6135, o29x5258, o29x5525, o29x6005, o29x5527, o29x6048, o29x5218,
   o29x6137, o29x5644, o29x5877, o29x6183, o29x6012] q29x4f5Part0132 q29x4f5Part0133
    q29x4f5Part0134 q29x4f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0137 : Tree := (.leaf [o29x5237, o29x5336, o29x4946,
    o29x5447,
   o29x5891, o29x5208, o29x5018, o29x6021, o29x5106, o29x5961, o29x5036, o29x6142, o29x5327,
   o29x5218, o29x6137, o29x5644])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0138 : Tree := (.leaf [o29x5336, o29x4946, o29x5447,
    o29x5018, o29x6021, o29x5106, o29x5610, o29x5036,
   o29x4973, o29x5327, o29x5218, o29x6137, o29x5644, o29x6012])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0139 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0140 : Tree := (.leaf [o29x5336, o29x6185, o29x5447,
    o29x5634, o29x5635, o29x6021, o29x5610, o29x5327,
   o29x6182, o29x6186, o29x5218, o29x5644, o29x6012])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0141 : Tree := (.split [o29x5632, o29x5203, o29x5647,
    o29x5545, o29x6050, o29x5278, o29x5638, o29x5595,
   o29x5449, o29x6180, o29x6184, o29x6048] q29x4f5Part0137 q29x4f5Part0138 q29x4f5Part0139
    q29x4f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0142 : Tree := (.leaf [o29x5449,
   o29x5036, o29x4973, o29x6135])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0143 : Tree := (.leaf
    [o29x5316,o29x5299,o29x5449,o29x4973,o29x5656,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0144 : Tree := (.leaf [o29x5203,o29x5635])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0145 : Tree := (.leaf [o29x5203,o29x5635,o29x5983,o29x5706])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0146 : Tree := (.split [o29x5632, o29x5207, o29x5186,
    o29x5336, o29x6185, o29x5647, o29x5447, o29x5634,
   o29x6050, o29x6021, o29x5638, o29x5610, o29x5595, o29x5907, o29x5327, o29x6182, o29x6184,
   o29x6187, o29x5458, o29x6048, o29x5218, o29x5644, o29x6183, o29x6012] q29x4f5Part0142
    q29x4f5Part0143 q29x4f5Part0144 q29x4f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0147 : Tree := (.split [o29x5464, o29x5929, o29x5297,
    o29x5452, o29x5298, o29x5282, o29x5601, o29x5238,
   o29x5321, o29x5303, o29x5372, o29x5163, o29x6008, o29x5088, o29x5902, o29x5404, o29x5154,
   o29x5339, o29x6155, o29x5597, o29x5909, o29x6003, o29x5326, o29x6178, o29x5314, o29x6133,
   o29x6134, o29x5385, o29x6151, o29x5255, o29x6179, o29x5881, o29x6011] q29x4f5Part0131
    q29x4f5Part0136 q29x4f5Part0141 q29x4f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0148 : Tree := (.leaf [o29x5235, o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0149 : Tree := (.leaf [o29x5235,o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0150 : Tree := (.leaf [o29x5147,o29x5449])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0151 : Tree := (.leaf [o29x5329,o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0152 : Tree := (.split [o29x5929, o29x5606, o29x5170,
    o29x5601, o29x5163, o29x5429,
   o29x6002, o29x5339, o29x5656, o29x5258, o29x5087, o29x5128] q29x4f5Part0148 q29x4f5Part0149
    q29x4f5Part0150 q29x4f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0153 : Tree := (.leaf [o29x5235, o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0154 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0155 : Tree := (.leaf [o29x5929,o29x5510])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0156 : Tree := (.leaf [o29x5404,o29x5420,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0157 : Tree := (.split [o29x5296, o29x5329, o29x5606,
    o29x5170, o29x5147, o29x6002, o29x4974, o29x5656,
   o29x5258] q29x4f5Part0153 q29x4f5Part0154 q29x4f5Part0155 q29x4f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0158 : Tree := (.leaf [o29x5447,
   o29x5148, o29x5163, o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0159 : Tree := (.leaf [o29x5329,o29x5606,o29x5170,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0160 : Tree := (.leaf [o29x5447,o29x5163])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0161 : Tree := (.leaf [o29x5329,o29x5148,o29x5510,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0162 : Tree := (.split [o29x5929, o29x5601, o29x6002,
    o29x5902, o29x5339, o29x5656, o29x6048] q29x4f5Part0158 q29x4f5Part0159 q29x4f5Part0160
    q29x4f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0163 : Tree := (.leaf [o29x5170, o29x5147, o29x5339])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0164 : Tree := (.leaf [o29x5296,o29x5170,o29x5147,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0165 : Tree := (.leaf [o29x5232,o29x6050,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0166 : Tree := (.leaf [o29x5232,o29x6050,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0167 : Tree := (.split [o29x5929, o29x5329, o29x5148,
    o29x5601, o29x5226, o29x6002, o29x5510, o29x5656,
   o29x5258] q29x4f5Part0163 q29x4f5Part0164 q29x4f5Part0165 q29x4f5Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0168 : Tree := (.split [o29x5632, o29x5316, o29x5302,
    o29x5297, o29x5452, o29x5333, o29x5298, o29x5186,
   o29x5336, o29x5647, o29x5974, o29x5282, o29x5238, o29x5636, o29x6021, o29x6042, o29x5322,
   o29x5180, o29x5299, o29x6008, o29x5152, o29x6013, o29x5638, o29x5289, o29x5154, o29x5323,
   o29x5332, o29x5610, o29x5639, o29x5597, o29x5909, o29x6003, o29x5326, o29x6178, o29x5327,
   o29x6182, o29x6188, o29x5458, o29x5525, o29x6005, o29x5527, o29x5218, o29x6011, o29x5644,
   o29x6183, o29x6012] q29x4f5Part0152 q29x4f5Part0157 q29x4f5Part0162 q29x4f5Part0167)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0169 : Tree := (.split [o29x5295, o29x5317, o29x5342,
    o29x5330, o29x5310, o29x5318, o29x5267, o29x5319,
   o29x5320, o29x5843, o29x5178, o29x5239, o29x5343, o29x6068, o29x5369, o29x5109, o29x5337,
   o29x5979, o29x5151, o29x5311, o29x5384, o29x5998, o29x5077, o29x5324, o29x5408, o29x5456,
   o29x5915, o29x5999, o29x5391, o29x5388, o29x5641, o29x6045, o29x6171, o29x6173, o29x5304,
   o29x5090, o29x5119, o29x5188, o29x6168, o29x6172, o29x5205, o29x5889, o29x5621, o29x6174,
   o29x5400, o29x6175, o29x6147, o29x5328, o29x5459, o29x5580, o29x6014, o29x6159, o29x6052]
    q29x4f5Part0105 q29x4f5Part0126 q29x4f5Part0147 q29x4f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0170 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0171 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0172 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0173 : Tree := (.leaf
    [o29x5298,o29x5607,o29x5616,o29x5287,o29x5983,o29x5907,o29x6182,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0174 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0175 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0176 : Tree := (.split [o29x6185, o29x5267, o29x6021,
    o29x5109, o29x6058, o29x5154, o29x5332, o29x5610,
   o29x5326, o29x6173, o29x6133, o29x5327, o29x5090, o29x5119, o29x5706, o29x5328, o29x5528,
   o29x6012] q29x4f5Part0172 q29x4f5Part0173 q29x4f5Part0174 q29x4f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0177 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0178 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0179 : Tree := (.split [o29x5203, o29x5929, o29x5317,
    o29x5452,
   o29x5342, o29x5545, o29x5901, o29x5318, o29x5319, o29x5843, o29x5178, o29x5830, o29x6154,
   o29x5306, o29x5369, o29x5372, o29x6008, o29x5088, o29x6196, o29x5902, o29x5595, o29x5456,
   o29x6155, o29x6180, o29x5304, o29x5613, o29x5259, o29x5531, o29x6197] q29x4f5Part0171
    q29x4f5Part0176 q29x4f5Part0177 q29x4f5Part0178)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0180 : Tree := (.leaf [o29x5316, o29x5218])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0181 : Tree := (.leaf [o29x5316,o29x5445,o29x6002,o29x5510])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0182 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0183 : Tree := (.leaf [o29x5296,o29x5445,o29x5653,o29x5709])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0184 : Tree := (.split [o29x5203, o29x5929, o29x5302,
    o29x5267, o29x5974, o29x5287, o29x5178, o29x5239,
   o29x5343, o29x5109, o29x5088, o29x6155, o29x5090, o29x5119, o29x5188, o29x5328, o29x5898,
   o29x6012] q29x4f5Part0180 q29x4f5Part0181 q29x4f5Part0182 q29x4f5Part0183)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0185 : Tree := (.leaf [o29x5329, o29x5915, o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0186 : Tree := (.leaf [o29x5296,o29x5329,o29x5446,o29x5915])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0187 : Tree := (.leaf [o29x5203,o29x5296,o29x5119])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0188 : Tree := (.leaf [o29x5203,o29x5296,o29x5446])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0189 : Tree := (.split [o29x5929, o29x5316, o29x5302,
    o29x5445, o29x5336, o29x5232, o29x5267, o29x5974,
   o29x5287, o29x5178, o29x5226, o29x5151, o29x5980, o29x6002, o29x6013, o29x5653, o29x5391,
   o29x5620, o29x5090, o29x5328, o29x5709, o29x6012] q29x4f5Part0185 q29x4f5Part0186
    q29x4f5Part0187 q29x4f5Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0190 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0191 : Tree := (.leaf [o29x5929, o29x5232, o29x5267,
    o29x5226])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0192 : Tree := (.leaf
    [o29x5929,o29x5316,o29x5232,o29x5267,o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0193 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0194 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0195 : Tree := (.split [o29x5203, o29x5296, o29x5445,
    o29x5318, o29x5974, o29x5287, o29x5491, o29x5653,
   o29x5154, o29x5391, o29x5612, o29x5613, o29x5933, o29x5990, o29x6187, o29x5328, o29x5709,
   o29x6012] q29x4f5Part0191 q29x4f5Part0192 q29x4f5Part0193 q29x4f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0196 : Tree := (.split [o29x5317, o29x5284, o29x5333,
    o29x5330, o29x5607, o29x5616, o29x5608, o29x5843,
   o29x5201, o29x6021, o29x5306, o29x5369, o29x5372, o29x5180, o29x6008, o29x6196, o29x5375,
   o29x5153, o29x5454, o29x5332, o29x5455, o29x5610, o29x5983, o29x5456, o29x6198, o29x5697,
   o29x5300, o29x6173, o29x5304, o29x5987, o29x5385, o29x6182, o29x6188, o29x5656, o29x5706,
   o29x5458, o29x6005, o29x5614, o29x5259, o29x5528, o29x6183, o29x6027, o29x6199, o29x5711]
    q29x4f5Part0184 q29x4f5Part0189 q29x4f5Part0190 q29x4f5Part0195)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0197 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0198 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0199 : Tree := (.split [o29x5295, o29x5632, o29x5647,
    o29x5310, o29x5346, o29x5282, o29x5601, o29x5634,
   o29x5238, o29x5924, o29x5635, o29x5636, o29x6050, o29x5496, o29x5311, o29x5384, o29x5638,
   o29x5404, o29x5324, o29x6189, o29x6190, o29x5639, o29x5996, o29x5597, o29x5909, o29x6004,
   o29x6191, o29x6178, o29x5641, o29x5516, o29x6143, o29x6170, o29x6134, o29x6192, o29x6193,
   o29x6184, o29x5643, o29x6179, o29x6194, o29x6048, o29x5308, o29x5378, o29x6011, o29x5900,
   o29x6049, o29x5644, o29x5680, o29x6195] q29x4f5Part0179 q29x4f5Part0196 q29x4f5Part0197
    q29x4f5Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x4f5Part0200 : Tree := (.split [] q29x4f5Part0084 q29x4f5Part0169
    q29x4f5Part0170 q29x4f5Part0199)

/-- Generated certificate tree. -/
noncomputable def q29x4f5 : Tree := q29x4f5Part0200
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
