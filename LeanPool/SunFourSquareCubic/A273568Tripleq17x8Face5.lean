/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x8f5` for the tripleq17x8face5 case. -/
noncomputable def q17x8f5Part0000 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0001 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0006 : Tree := (.leaf [o17x4715,o17x4705])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0007 : Tree := (.leaf [o17x4955])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0008 : Tree := (.split [o17x5102, o17x5103, o17x5213,
    o17x5476, o17x5215, o17x5262, o17x5311, o17x5477,
   o17x4710, o17x5359, o17x4963, o17x5323] q17x8f5Part0004 q17x8f5Part0005 q17x8f5Part0006
    q17x8f5Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0009 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0010 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0011 : Tree := (.leaf
    [o17x5264,o17x5102,o17x5238,o17x5477,o17x4736])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0012 : Tree := (.leaf [o17x5264,o17x5102,o17x5238])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0013 : Tree := (.split [o17x5248, o17x5478, o17x5293,
    o17x5406, o17x5215, o17x5258, o17x4691, o17x5479,
   o17x5321, o17x4963, o17x5323, o17x4974] q17x8f5Part0009 q17x8f5Part0010 q17x8f5Part0011
    q17x8f5Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0014 : Tree := (.split [o17x4895, o17x5254, o17x5369,
    o17x5395, o17x5389, o17x4731, o17x5151, o17x5239,
   o17x5472, o17x5087, o17x5088, o17x5386, o17x4734, o17x5161, o17x5436, o17x5473, o17x4711,
   o17x5474, o17x5475, o17x4953, o17x4949, o17x5147, o17x5060, o17x4970, o17x4801, o17x5130,
   o17x5381] q17x8f5Part0002 q17x8f5Part0003 q17x8f5Part0008 q17x8f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0015 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0017 : Tree := (.leaf [o17x5201, o17x5254, o17x5406,
    o17x4736])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0018 : Tree := (.leaf [o17x5201,o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0019 : Tree := (.leaf
    [o17x5254,o17x5238,o17x5406,o17x5217,o17x4963])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0020 : Tree := (.leaf [o17x5201,o17x5249,o17x5406])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0021 : Tree := (.split [o17x4895, o17x5248, o17x5369,
    o17x4731, o17x5483, o17x5472, o17x5087, o17x5386,
   o17x4734, o17x4691, o17x5161, o17x5092, o17x5475, o17x4953, o17x5323, o17x5381] q17x8f5Part0017
    q17x8f5Part0018 q17x8f5Part0019 q17x8f5Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0022 : Tree := (.leaf [o17x5201, o17x5254,
   o17x5300, o17x5087, o17x5088, o17x4734, o17x4691, o17x5475, o17x5188, o17x5485])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0023 : Tree := (.leaf
    [o17x5300,o17x5431,o17x5088,o17x4714,o17x5188,o17x4933,o17x5381])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0024 : Tree := (.leaf
    [o17x5248,o17x5238,o17x5087,o17x5486,o17x5475])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0025 : Tree := (.leaf
    [o17x5238,o17x5300,o17x4824,o17x5285,o17x5475,o17x4933,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0026 : Tree := (.split [o17x5153, o17x5369, o17x4953,
    o17x5484, o17x4890, o17x5069] q17x8f5Part0022 q17x8f5Part0023 q17x8f5Part0024
    q17x8f5Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0027 : Tree := (.split [o17x4717, o17x5395, o17x5478,
    o17x5389, o17x5151, o17x5066, o17x5318, o17x5258,
   o17x5311, o17x5480, o17x5481, o17x5473, o17x5336, o17x5474, o17x4949, o17x5482, o17x5147,
   o17x5447, o17x5060, o17x5200, o17x4974] q17x8f5Part0015 q17x8f5Part0016 q17x8f5Part0021
    q17x8f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0028 : Tree := (.split [o17x4665, o17x4698, o17x5159,
    o17x4896, o17x4956, o17x5467, o17x4972,
    o17x4900, o17x5054, o17x4973, o17x4957, o17x5365, o17x5378, o17x5408, o17x4680, o17x5055,
    o17x5056, o17x5442, o17x5468, o17x5469, o17x5470, o17x4904, o17x5471, o17x4721, o17x5337,
    o17x5057] q17x8f5Part0000 q17x8f5Part0001 q17x8f5Part0014 q17x8f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0029 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0030 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0031 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0032 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0033 : Tree := (.leaf [o17x4896, o17x4731,
   o17x5088, o17x4714, o17x5378, o17x4730, o17x4874])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0034 : Tree := (.leaf
    [o17x4715,o17x4869,o17x4896,o17x5144,o17x5206,o17x4738,o17x4714,o17x5023,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0035 : Tree := (.leaf
    [o17x4896,o17x4791,o17x4824,o17x5285,o17x4838,o17x5378,o17x4862])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0036 : Tree := (.leaf
    [o17x4845,o17x4791,o17x4738,o17x4773,o17x4862])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0037 : Tree := (.split [o17x4665, o17x4884, o17x5474,
    o17x4953, o17x5276, o17x5484] q17x8f5Part0033 q17x8f5Part0034 q17x8f5Part0035
    q17x8f5Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0038 : Tree := (.leaf [o17x4715, o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0039 : Tree := (.leaf [o17x4715,o17x4869,o17x4905,o17x5091])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0040 : Tree := (.leaf [o17x4715,o17x4819,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0041 : Tree := (.leaf
    [o17x4869,o17x4791,o17x4905,o17x4841,o17x5433])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0042 : Tree := (.split [o17x4845, o17x5203, o17x4884,
    o17x5431, o17x4833, o17x4886, o17x5144, o17x4997,
   o17x4767, o17x5206, o17x4738, o17x4849, o17x4874, o17x4746, o17x5484, o17x4862] q17x8f5Part0038
    q17x8f5Part0039 q17x8f5Part0040 q17x8f5Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0043 : Tree := (.split [o17x5159, o17x4778, o17x5478,
    o17x4956, o17x5007, o17x4972, o17x5066, o17x4848,
   o17x5414, o17x4911, o17x5199, o17x5438, o17x5408, o17x5056, o17x5442, o17x5068, o17x4904,
   o17x5471, o17x5493, o17x5290, o17x5069] q17x8f5Part0031 q17x8f5Part0032 q17x8f5Part0037
    q17x8f5Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0044 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0045 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0046 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0047 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0048 : Tree := (.leaf [o17x4821,o17x4748,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0049 : Tree := (.leaf [o17x4821,o17x4748,o17x4791,o17x5091])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0050 : Tree := (.split [o17x4845, o17x4913, o17x5066,
    o17x4905, o17x4848, o17x5206, o17x4849, o17x5442,
   o17x5073, o17x4860, o17x5433] q17x8f5Part0046 q17x8f5Part0047 q17x8f5Part0048
    q17x8f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0051 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0052 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0053 : Tree := (.leaf [o17x5425])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0054 : Tree := (.leaf [o17x5201,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0055 : Tree := (.split [o17x4748, o17x4757, o17x4832,
    o17x4913, o17x4871, o17x4902, o17x4849, o17x5068,
   o17x5416, o17x5005, o17x4928, o17x5433] q17x8f5Part0051 q17x8f5Part0052 q17x8f5Part0053
    q17x8f5Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0056 : Tree := (.split [o17x5203, o17x4869, o17x4884,
    o17x4778, o17x5007, o17x4972, o17x5431, o17x4833,
   o17x4835, o17x5144, o17x4997, o17x4767, o17x4738, o17x4714, o17x5414, o17x5199, o17x5438,
   o17x5439, o17x5079, o17x4874, o17x5342, o17x5393, o17x5493, o17x5494, o17x5484, o17x4862,
   o17x5069] q17x8f5Part0044 q17x8f5Part0045 q17x8f5Part0050 q17x8f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0057 : Tree := (.split [o17x5142, o17x5153, o17x4717,
    o17x5293, o17x5389, o17x5467, o17x5300, o17x5318,
   o17x5054, o17x5488, o17x5413, o17x5489, o17x4768, o17x5490, o17x5480, o17x5481, o17x5307,
   o17x5063, o17x5491, o17x4933, o17x5019, o17x5177, o17x5447, o17x5492, o17x5200, o17x4974]
    q17x8f5Part0029 q17x8f5Part0030 q17x8f5Part0043 q17x8f5Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0058 : Tree := (.leaf [o17x4665, o17x4698, o17x5102,
    o17x5213, o17x5376, o17x4705, o17x4716, o17x5161,
   o17x5327, o17x5310, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0059 : Tree := (.leaf [o17x5376])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0060 : Tree := (.leaf [o17x5479,o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0061 : Tree := (.leaf [o17x5376,o17x4705])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0062 : Tree := (.leaf [o17x5479,o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0063 : Tree := (.split [o17x4665, o17x4698, o17x5102,
    o17x5406, o17x5258, o17x5161, o17x5309, o17x5408,
   o17x4680, o17x5310, o17x5130, o17x5200] q17x8f5Part0059 q17x8f5Part0060 q17x8f5Part0061
    q17x8f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0064 : Tree := (.leaf [o17x4665, o17x4698, o17x4845,
    o17x5102, o17x5213, o17x5232, o17x5376, o17x4705,
   o17x4716, o17x5310, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0065 : Tree := (.leaf [o17x4665, o17x5102,
   o17x5213, o17x4705, o17x4716])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0066 : Tree := (.leaf
    [o17x4665,o17x5249,o17x4790,o17x4901,o17x5479])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0067 : Tree := (.leaf [o17x4821,o17x5102,o17x5249,o17x5213])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0068 : Tree := (.leaf [o17x4821,o17x5249,o17x5213])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0069 : Tree := (.split [o17x5295, o17x4847, o17x4972,
    o17x5269, o17x5258, o17x5161, o17x4813, o17x5309,
   o17x4867, o17x4873, o17x5068, o17x5310, o17x5256, o17x5130] q17x8f5Part0065 q17x8f5Part0066
    q17x8f5Part0067 q17x8f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0070 : Tree := (.split [o17x5264, o17x5159, o17x5369,
   o17x5476, o17x4896, o17x5389, o17x4731, o17x5299, o17x4868, o17x5215, o17x5283, o17x5151,
   o17x5054, o17x5357, o17x4886, o17x4891, o17x5008, o17x5387, o17x5364, o17x5217, o17x4973,
   o17x4957, o17x5386, o17x5398, o17x5502, o17x5436, o17x4897, o17x4944, o17x4952, o17x5378,
   o17x5321, o17x4963, o17x5392, o17x4918, o17x5468, o17x4899, o17x4721, o17x5337, o17x5381]
    q17x8f5Part0058 q17x8f5Part0063 q17x8f5Part0064 q17x8f5Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0071 : Tree := (.leaf [o17x4717, o17x4731, o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0072 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0073 : Tree := (.leaf [o17x4731,o17x5269,o17x5161])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0074 : Tree := (.leaf [o17x4717,o17x4790,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0075 : Tree := (.split [o17x4665, o17x4698, o17x5264,
    o17x5478,
   o17x4896, o17x5151, o17x5398, o17x5309, o17x4680, o17x5321, o17x4963, o17x5310, o17x4899,
   o17x4721, o17x5200] q17x8f5Part0071 q17x8f5Part0072 q17x8f5Part0073 q17x8f5Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0076 : Tree := (.leaf [o17x4665, o17x4698, o17x5248,
    o17x5299, o17x5151, o17x5066,
   o17x5398, o17x5486, o17x5365, o17x5321])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0077 : Tree := (.leaf [o17x4665, o17x5142, o17x5153,
    o17x5250, o17x5151, o17x4791, o17x5300, o17x5066,
   o17x4838, o17x4933, o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0078 : Tree := (.leaf [o17x4665, o17x4698, o17x5264,
    o17x4790, o17x5151, o17x4791, o17x5269, o17x4901,
   o17x5398, o17x5310])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0079 : Tree := (.leaf [o17x5264,o17x4821,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0080 : Tree := (.split [o17x4717, o17x5478, o17x4896,
    o17x4956, o17x5488, o17x5505, o17x5242, o17x5489,
   o17x5015, o17x5309, o17x4840, o17x4680, o17x5056, o17x4829, o17x4855, o17x5469, o17x4899,
   o17x5177, o17x5200] q17x8f5Part0076 q17x8f5Part0077 q17x8f5Part0078 q17x8f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0081 : Tree := (.leaf [o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0083 : Tree := (.leaf [o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0085 : Tree := (.split [o17x5264, o17x4821, o17x4790,
    o17x5215, o17x4791, o17x5269, o17x5357, o17x5242,
   o17x5364, o17x5309, o17x4873, o17x5321, o17x4829, o17x4721, o17x5256] q17x8f5Part0081
    q17x8f5Part0082 q17x8f5Part0083 q17x8f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0086 : Tree := (.leaf [o17x4717, o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0087 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0088 : Tree := (.leaf [o17x5357,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0089 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0090 : Tree := (.split [o17x5264, o17x4821, o17x4790,
    o17x4791, o17x5269, o17x4914, o17x5242, o17x5015,
   o17x5309, o17x4873, o17x5321, o17x5506, o17x4829, o17x5256] q17x8f5Part0086 q17x8f5Part0087
    q17x8f5Part0088 q17x8f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0091 : Tree := (.split [o17x5295, o17x5159, o17x5249,
    o17x4847, o17x4805, o17x5293, o17x5389, o17x4972,
   o17x4886, o17x4891, o17x4848, o17x5008, o17x5387, o17x5217, o17x5258, o17x4957, o17x4824,
   o17x5285, o17x5503, o17x5436, o17x5479, o17x5378, o17x5442, o17x5392, o17x5068, o17x5468,
   o17x5504, o17x5337, o17x5484, o17x5078] q17x8f5Part0075 q17x8f5Part0080 q17x8f5Part0085
    q17x8f5Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0092 : Tree := (.leaf [o17x4843, o17x4966, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0093 : Tree := (.leaf [o17x4843,o17x5258])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0094 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0095 : Tree := (.leaf [o17x5249,o17x4843])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0096 : Tree := (.split [o17x5159,
   o17x5102, o17x4705, o17x4892] q17x8f5Part0092 q17x8f5Part0093 q17x8f5Part0094
    q17x8f5Part0095)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0099 : Tree := (.leaf [o17x4843])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0101 : Tree := (.split
    [o17x5159,o17x5249,o17x4901,o17x4888,o17x5068] q17x8f5Part0097 q17x8f5Part0098
    q17x8f5Part0099 q17x8f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0102 : Tree := (.leaf
    [o17x5231,o17x5249,o17x4705,o17x4731,o17x4888,o17x5242,o17x4892])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0103 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0104 : Tree := (.leaf [o17x5159,o17x5271])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0105 : Tree := (.leaf [o17x5231,o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0106 : Tree := (.leaf [o17x5231,o17x5332])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0107 : Tree := (.split
    [o17x5249,o17x4901,o17x4843,o17x4888,o17x5242,o17x4892,o17x4829] q17x8f5Part0103
    q17x8f5Part0104 q17x8f5Part0105 q17x8f5Part0106)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0108 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5263, o17x5213, o17x5369, o17x5250, o17x4787,
   o17x5232, o17x4788, o17x4790, o17x5299, o17x4868, o17x5215, o17x5269, o17x5357, o17x4891,
   o17x4848, o17x5217, o17x4813, o17x5252, o17x5309, o17x5327, o17x4873, o17x4798, o17x4919,
   o17x5339, o17x5310, o17x4899, o17x5260, o17x4721, o17x5256, o17x5337] q17x8f5Part0096
    q17x8f5Part0101 q17x8f5Part0102 q17x8f5Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0109 : Tree := (.leaf [o17x5008])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0110 : Tree := (.leaf [o17x5008,o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0111 : Tree := (.leaf [o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0112 : Tree := (.leaf [o17x4903])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0113 : Tree := (.split [o17x5159, o17x5357, o17x4721]
    q17x8f5Part0109 q17x8f5Part0110 q17x8f5Part0111 q17x8f5Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0114 : Tree := (.leaf [o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0117 : Tree := (.leaf [o17x4850])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0118 : Tree := (.split [o17x5159,o17x4903,o17x5443,o17x5312]
    q17x8f5Part0114 q17x8f5Part0115 q17x8f5Part0116 q17x8f5Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0119 : Tree := (.leaf [o17x5159,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0120 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0121 : Tree := (.leaf [o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0123 : Tree := (.split
    [o17x4822,o17x5333,o17x4903,o17x5288,o17x5332,o17x4899] q17x8f5Part0119 q17x8f5Part0120
    q17x8f5Part0121 q17x8f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0124 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0125 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0127 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0128 : Tree := (.split
    [o17x4903,o17x4850,o17x4814,o17x5288,o17x5332,o17x5279] q17x8f5Part0124 q17x8f5Part0125
    q17x8f5Part0126 q17x8f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0129 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5249, o17x4847, o17x5263, o17x4805, o17x5250,
   o17x4790, o17x5299, o17x4868, o17x4791, o17x5269, o17x4901, o17x5301, o17x4841, o17x4848,
   o17x4914, o17x5271, o17x5242, o17x5217, o17x5258, o17x4866, o17x4813, o17x5436, o17x5479,
   o17x4825, o17x5015, o17x5308, o17x5309, o17x4977, o17x4873, o17x5321, o17x4817, o17x5068,
   o17x4829, o17x5292, o17x4919, o17x5310, o17x5256] q17x8f5Part0113 q17x8f5Part0118
    q17x8f5Part0123 q17x8f5Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0130 : Tree := (.split [o17x4819, o17x4846, o17x5395,
    o17x5238, o17x4906, o17x5262, o17x5239, o17x4872,
   o17x4823, o17x5472, o17x5243, o17x5319, o17x5311, o17x5495, o17x5394, o17x5496, o17x5331,
   o17x5497, o17x5058, o17x5498, o17x5474, o17x5475, o17x5499, o17x4953, o17x5275, o17x5500,
   o17x4836, o17x5073, o17x4967, o17x5338, o17x4904, o17x4968, o17x5487, o17x4969, o17x5065,
   o17x5060, o17x5433, o17x5501, o17x4974, o17x5075] q17x8f5Part0070 q17x8f5Part0091
    q17x8f5Part0108 q17x8f5Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0131 : Tree := (.leaf [o17x4665, o17x5142, o17x5153,
    o17x4805, o17x4778, o17x5238,
   o17x5478, o17x4896, o17x5378, o17x5275, o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0132 : Tree := (.leaf [o17x5142, o17x5153, o17x4845,
    o17x4778, o17x5478, o17x4901, o17x4870, o17x5019,
   o17x4773, o17x4860])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0133 : Tree := (.leaf [o17x5264,o17x4821,o17x5238])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0134 : Tree := (.leaf [o17x5142, o17x5153, o17x4821,
    o17x4778, o17x5238, o17x4790, o17x5299, o17x5269,
   o17x4870, o17x4903])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0135 : Tree := (.split [o17x5159, o17x5300, o17x5066,
    o17x5318, o17x4823, o17x4973, o17x4718, o17x5424,
   o17x4768, o17x5319, o17x5309, o17x4680, o17x5056, o17x4829, o17x5338, o17x5468, o17x5280,
   o17x5177, o17x5200] q17x8f5Part0131 q17x8f5Part0132 q17x8f5Part0133 q17x8f5Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0136 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0137 : Tree := (.leaf [o17x5159,o17x5431,o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0138 : Tree := (.leaf [o17x5159,o17x4790,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0139 : Tree := (.leaf [o17x4790,o17x5431,o17x4767])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0140 : Tree := (.split [o17x5142, o17x5153, o17x4821,
    o17x4913, o17x4778, o17x5300, o17x5066, o17x4870,
   o17x5424, o17x4903, o17x4768, o17x5307, o17x5056, o17x5177, o17x4860, o17x5433] q17x8f5Part0136
    q17x8f5Part0137 q17x8f5Part0138 q17x8f5Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0141 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0142 : Tree := (.leaf [o17x5159,o17x4990])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0143 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0144 : Tree := (.leaf [o17x4990,o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0145 : Tree := (.split [o17x5264, o17x4821, o17x5238,
    o17x4790, o17x5269, o17x5271, o17x4823, o17x4903,
   o17x5302, o17x4873, o17x4829, o17x4860, o17x5256] q17x8f5Part0141 q17x8f5Part0142
    q17x8f5Part0143 q17x8f5Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0147 : Tree := (.leaf [o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0149 : Tree := (.leaf [o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0150 : Tree := (.split [o17x5264, o17x4821, o17x4913,
    o17x5238, o17x4790, o17x5269, o17x4823, o17x4927,
   o17x4990, o17x4903, o17x5307, o17x4873, o17x4829, o17x4860, o17x5256] q17x8f5Part0146
    q17x8f5Part0147 q17x8f5Part0148 q17x8f5Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0151 : Tree := (.split [o17x4717, o17x4819, o17x4846,
   o17x5263, o17x5250, o17x5389, o17x4972, o17x4900, o17x4841, o17x4848, o17x5413, o17x5008,
   o17x5387, o17x5483, o17x5509, o17x5258, o17x4824, o17x5285, o17x5489, o17x5311, o17x5437,
   o17x5063, o17x5497, o17x4953, o17x5500, o17x5073, o17x5393, o17x5064, o17x4933, o17x4974]
    q17x8f5Part0135 q17x8f5Part0140 q17x8f5Part0145 q17x8f5Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0152 : Tree := (.leaf [o17x5073, o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0153 : Tree := (.leaf [o17x5001])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0154 : Tree := (.leaf [o17x5073,o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0155 : Tree := (.leaf [o17x5001,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0156 : Tree := (.split [o17x5142, o17x5153, o17x4748,
    o17x4905,
   o17x4848, o17x4767, o17x4903, o17x4768, o17x5079, o17x5056, o17x5177, o17x5447] q17x8f5Part0152
    q17x8f5Part0153 q17x8f5Part0154 q17x8f5Part0155)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0157 : Tree := (.leaf [o17x5142, o17x5153, o17x4748,
    o17x4832, o17x5001, o17x5306, o17x5435, o17x4767,
   o17x4903, o17x5439, o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0158 : Tree := (.leaf [o17x5153, o17x4819,
   o17x5299, o17x5269, o17x5073])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0159 : Tree := (.leaf
    [o17x5153,o17x4748,o17x4832,o17x5306,o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0160 : Tree := (.leaf [o17x5264,o17x4819,o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0161 : Tree := (.leaf [o17x5264,o17x4819,o17x4748,o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0162 : Tree := (.split [o17x4846, o17x5263, o17x5389,
    o17x4790, o17x4848, o17x4767, o17x4903, o17x5311,
   o17x4873, o17x5079, o17x4829, o17x5244, o17x5218, o17x5256] q17x8f5Part0158 q17x8f5Part0159
    q17x8f5Part0160 q17x8f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0163 : Tree := (.leaf [o17x5142, o17x5153, o17x4748,
    o17x5248, o17x4832, o17x4881, o17x5001, o17x5306,
   o17x5435, o17x4903, o17x5439])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0164 : Tree := (.split [o17x4821, o17x4717, o17x4884,
    o17x4913, o17x4908, o17x4778, o17x5467, o17x4871,
   o17x4972, o17x5300, o17x5431, o17x4901, o17x5301, o17x4841, o17x5488, o17x5413, o17x5008,
   o17x5387, o17x4927, o17x5483, o17x4990, o17x5509, o17x4997, o17x4870, o17x5489, o17x5424,
   o17x5259, o17x5437, o17x5307, o17x5063, o17x4874, o17x5393, o17x5417, o17x5208, o17x4772,
   o17x5510, o17x4933, o17x4860, o17x5433] q17x8f5Part0156 q17x8f5Part0157 q17x8f5Part0162
    q17x8f5Part0163)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0166 : Tree := (.leaf [o17x4990])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0167 : Tree := (.leaf [o17x5288])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0169 : Tree := (.split [o17x4717, o17x4866, o17x5058,
   o17x5310] q17x8f5Part0165 q17x8f5Part0166 q17x8f5Part0167 q17x8f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0170 : Tree := (.leaf [o17x5387,o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0171 : Tree := (.leaf [o17x5387])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0172 : Tree := (.leaf [o17x5310])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0173 : Tree := (.leaf [o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0174 : Tree := (.split [o17x4717,o17x4990,o17x5307]
    q17x8f5Part0170 q17x8f5Part0171 q17x8f5Part0172 q17x8f5Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0175 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0176 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0177 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0179 : Tree := (.split
    [o17x4866,o17x4850,o17x4814,o17x5288,o17x5332,o17x5310] q17x8f5Part0175 q17x8f5Part0176
    q17x8f5Part0177 q17x8f5Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0180 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0181 : Tree := (.leaf [o17x4717,o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0183 : Tree := (.leaf [o17x4913])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0184 : Tree := (.split
    [o17x5240,o17x5424,o17x4850,o17x4814,o17x4876,o17x5310] q17x8f5Part0180 q17x8f5Part0181
    q17x8f5Part0182 q17x8f5Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0185 : Tree := (.split [o17x5264, o17x4821, o17x4819,
    o17x4846, o17x4847, o17x5263, o17x4805, o17x5250,
   o17x5238, o17x4790, o17x5299, o17x4868, o17x5269, o17x4901, o17x5301, o17x4841, o17x4848,
   o17x4914, o17x5271, o17x4823, o17x5217, o17x5258, o17x4903, o17x4825, o17x5252, o17x5302,
   o17x5311, o17x5308, o17x5309, o17x4827, o17x4873, o17x4817, o17x4829, o17x5443, o17x5073,
   o17x5292, o17x5338, o17x5279, o17x4860, o17x5256] q17x8f5Part0169 q17x8f5Part0174
    q17x8f5Part0179 q17x8f5Part0184)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0189 : Tree := (.leaf [o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0190 : Tree := (.split [o17x4717,
   o17x4819, o17x5299, o17x5270, o17x5311] q17x8f5Part0186 q17x8f5Part0187 q17x8f5Part0188
    q17x8f5Part0189)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0191 : Tree := (.leaf [o17x4848,o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0192 : Tree := (.leaf [o17x5266,o17x5439,o17x5339])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0193 : Tree := (.leaf [o17x4819,o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0194 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0195 : Tree := (.split [o17x4717,o17x4748,o17x5306,o17x5294]
    q17x8f5Part0191 q17x8f5Part0192 q17x8f5Part0193 q17x8f5Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0196 : Tree := (.leaf [o17x4717,
   o17x4914])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0197 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0198 : Tree := (.leaf [o17x4785,o17x4814])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0199 : Tree := (.leaf [o17x4785,o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0200 : Tree := (.split [o17x4819, o17x5299, o17x5294,
    o17x5270, o17x4823, o17x5266, o17x5309] q17x8f5Part0196 q17x8f5Part0197 q17x8f5Part0198
    q17x8f5Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0201 : Tree := (.leaf
    [o17x4785,o17x4819,o17x5299,o17x5431,o17x5294,o17x5270,o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0202 : Tree := (.split [o17x5264, o17x4821, o17x4846,
    o17x4847, o17x4805, o17x4884, o17x4832, o17x5234,
   o17x4913, o17x4790, o17x5216, o17x4881, o17x5269, o17x4901, o17x5301, o17x4841, o17x4990,
   o17x5509, o17x5258, o17x5424, o17x4903, o17x5009, o17x5251, o17x5302, o17x4966, o17x5307,
   o17x4873, o17x5063, o17x5039, o17x4829, o17x5244, o17x5417, o17x5256] q17x8f5Part0190
    q17x8f5Part0195 q17x8f5Part0200 q17x8f5Part0201)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0203 : Tree := (.split [o17x5295, o17x5249, o17x5298,
    o17x4791, o17x5007, o17x4833, o17x4902, o17x4835,
   o17x5334, o17x5242, o17x5479, o17x5253, o17x5015, o17x5394, o17x4838, o17x5480, o17x5496,
   o17x5441, o17x5438, o17x5391, o17x5498, o17x5442, o17x5507, o17x4963, o17x5506, o17x5068,
   o17x4836, o17x4855, o17x4857, o17x4968, o17x5312, o17x5504, o17x5305, o17x5484, o17x4889,
   o17x5508, o17x4862, o17x5078, o17x5501, o17x5069] q17x8f5Part0151 q17x8f5Part0164
    q17x8f5Part0185 q17x8f5Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x8f5Part0204 : Tree := (.split [] q17x8f5Part0028 q17x8f5Part0057
    q17x8f5Part0130 q17x8f5Part0203)

/-- Generated certificate tree. -/
noncomputable def q17x8f5 : Tree := q17x8f5Part0204
theorem okq17x8f5 : (covered 17 dirs17 (4, 0, 4) (0, 0, -1) (1, 1, 0) q17x8f5 |||
  (sunMask% [
      "2z102/400002z54/4z206/10800004z27/3189108310000000441z52/20008z42/1z44/8z206/4",
      "00000008z161/1z17/1e8a0e8a0d1414502280000500000000400000029z10/48000004z119/1z",
      "364/8z35/5040000000041400042808000000004z123/1z108/110200000000081z11/4z261/4z",
      "22/a2000000001a80080500002z37/15000a004z145/50000004z68/54002801z23/8c00000220",
      "00600008z25/c8250400004z144/110002z59/1z43/800004z107/9000008z140/2z250/8z18/3",
      "4c00029824000300004000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
