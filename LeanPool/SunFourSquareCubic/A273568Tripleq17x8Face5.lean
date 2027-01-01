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
noncomputable def q17x8f5_part_0000 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0001 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0006 : Tree := (.leaf [o17x4715,o17x4705])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0007 : Tree := (.leaf [o17x4955])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0008 : Tree := (.split [o17x5102, o17x5103, o17x5213,
    o17x5476, o17x5215, o17x5262, o17x5311, o17x5477,
   o17x4710, o17x5359, o17x4963, o17x5323] q17x8f5_part_0004 q17x8f5_part_0005 q17x8f5_part_0006
    q17x8f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0009 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0010 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0011 : Tree := (.leaf
    [o17x5264,o17x5102,o17x5238,o17x5477,o17x4736])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0012 : Tree := (.leaf [o17x5264,o17x5102,o17x5238])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0013 : Tree := (.split [o17x5248, o17x5478, o17x5293,
    o17x5406, o17x5215, o17x5258, o17x4691, o17x5479,
   o17x5321, o17x4963, o17x5323, o17x4974] q17x8f5_part_0009 q17x8f5_part_0010 q17x8f5_part_0011
    q17x8f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0014 : Tree := (.split [o17x4895, o17x5254, o17x5369,
    o17x5395, o17x5389, o17x4731, o17x5151, o17x5239,
   o17x5472, o17x5087, o17x5088, o17x5386, o17x4734, o17x5161, o17x5436, o17x5473, o17x4711,
   o17x5474, o17x5475, o17x4953, o17x4949, o17x5147, o17x5060, o17x4970, o17x4801, o17x5130,
   o17x5381] q17x8f5_part_0002 q17x8f5_part_0003 q17x8f5_part_0008 q17x8f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0015 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0017 : Tree := (.leaf [o17x5201, o17x5254, o17x5406,
    o17x4736])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0018 : Tree := (.leaf [o17x5201,o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0019 : Tree := (.leaf
    [o17x5254,o17x5238,o17x5406,o17x5217,o17x4963])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0020 : Tree := (.leaf [o17x5201,o17x5249,o17x5406])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0021 : Tree := (.split [o17x4895, o17x5248, o17x5369,
    o17x4731, o17x5483, o17x5472, o17x5087, o17x5386,
   o17x4734, o17x4691, o17x5161, o17x5092, o17x5475, o17x4953, o17x5323, o17x5381] q17x8f5_part_0017
    q17x8f5_part_0018 q17x8f5_part_0019 q17x8f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0022 : Tree := (.leaf [o17x5201, o17x5254,
   o17x5300, o17x5087, o17x5088, o17x4734, o17x4691, o17x5475, o17x5188, o17x5485])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0023 : Tree := (.leaf
    [o17x5300,o17x5431,o17x5088,o17x4714,o17x5188,o17x4933,o17x5381])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0024 : Tree := (.leaf
    [o17x5248,o17x5238,o17x5087,o17x5486,o17x5475])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0025 : Tree := (.leaf
    [o17x5238,o17x5300,o17x4824,o17x5285,o17x5475,o17x4933,o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0026 : Tree := (.split [o17x5153, o17x5369, o17x4953,
    o17x5484, o17x4890, o17x5069] q17x8f5_part_0022 q17x8f5_part_0023 q17x8f5_part_0024
    q17x8f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0027 : Tree := (.split [o17x4717, o17x5395, o17x5478,
    o17x5389, o17x5151, o17x5066, o17x5318, o17x5258,
   o17x5311, o17x5480, o17x5481, o17x5473, o17x5336, o17x5474, o17x4949, o17x5482, o17x5147,
   o17x5447, o17x5060, o17x5200, o17x4974] q17x8f5_part_0015 q17x8f5_part_0016 q17x8f5_part_0021
    q17x8f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0028 : Tree := (.split [o17x4665, o17x4698, o17x5159,
    o17x4896, o17x4956, o17x5467, o17x4972,
    o17x4900, o17x5054, o17x4973, o17x4957, o17x5365, o17x5378, o17x5408, o17x4680, o17x5055,
    o17x5056, o17x5442, o17x5468, o17x5469, o17x5470, o17x4904, o17x5471, o17x4721, o17x5337,
    o17x5057] q17x8f5_part_0000 q17x8f5_part_0001 q17x8f5_part_0014 q17x8f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0029 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0030 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0031 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0032 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0033 : Tree := (.leaf [o17x4896, o17x4731,
   o17x5088, o17x4714, o17x5378, o17x4730, o17x4874])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0034 : Tree := (.leaf
    [o17x4715,o17x4869,o17x4896,o17x5144,o17x5206,o17x4738,o17x4714,o17x5023,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0035 : Tree := (.leaf
    [o17x4896,o17x4791,o17x4824,o17x5285,o17x4838,o17x5378,o17x4862])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0036 : Tree := (.leaf
    [o17x4845,o17x4791,o17x4738,o17x4773,o17x4862])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0037 : Tree := (.split [o17x4665, o17x4884, o17x5474,
    o17x4953, o17x5276, o17x5484] q17x8f5_part_0033 q17x8f5_part_0034 q17x8f5_part_0035
    q17x8f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0038 : Tree := (.leaf [o17x4715, o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0039 : Tree := (.leaf [o17x4715,o17x4869,o17x4905,o17x5091])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0040 : Tree := (.leaf [o17x4715,o17x4819,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0041 : Tree := (.leaf
    [o17x4869,o17x4791,o17x4905,o17x4841,o17x5433])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0042 : Tree := (.split [o17x4845, o17x5203, o17x4884,
    o17x5431, o17x4833, o17x4886, o17x5144, o17x4997,
   o17x4767, o17x5206, o17x4738, o17x4849, o17x4874, o17x4746, o17x5484, o17x4862] q17x8f5_part_0038
    q17x8f5_part_0039 q17x8f5_part_0040 q17x8f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0043 : Tree := (.split [o17x5159, o17x4778, o17x5478,
    o17x4956, o17x5007, o17x4972, o17x5066, o17x4848,
   o17x5414, o17x4911, o17x5199, o17x5438, o17x5408, o17x5056, o17x5442, o17x5068, o17x4904,
   o17x5471, o17x5493, o17x5290, o17x5069] q17x8f5_part_0031 q17x8f5_part_0032 q17x8f5_part_0037
    q17x8f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0044 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0045 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0046 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0047 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0048 : Tree := (.leaf [o17x4821,o17x4748,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0049 : Tree := (.leaf [o17x4821,o17x4748,o17x4791,o17x5091])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0050 : Tree := (.split [o17x4845, o17x4913, o17x5066,
    o17x4905, o17x4848, o17x5206, o17x4849, o17x5442,
   o17x5073, o17x4860, o17x5433] q17x8f5_part_0046 q17x8f5_part_0047 q17x8f5_part_0048
    q17x8f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0051 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0052 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0053 : Tree := (.leaf [o17x5425])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0054 : Tree := (.leaf [o17x5201,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0055 : Tree := (.split [o17x4748, o17x4757, o17x4832,
    o17x4913, o17x4871, o17x4902, o17x4849, o17x5068,
   o17x5416, o17x5005, o17x4928, o17x5433] q17x8f5_part_0051 q17x8f5_part_0052 q17x8f5_part_0053
    q17x8f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0056 : Tree := (.split [o17x5203, o17x4869, o17x4884,
    o17x4778, o17x5007, o17x4972, o17x5431, o17x4833,
   o17x4835, o17x5144, o17x4997, o17x4767, o17x4738, o17x4714, o17x5414, o17x5199, o17x5438,
   o17x5439, o17x5079, o17x4874, o17x5342, o17x5393, o17x5493, o17x5494, o17x5484, o17x4862,
   o17x5069] q17x8f5_part_0044 q17x8f5_part_0045 q17x8f5_part_0050 q17x8f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0057 : Tree := (.split [o17x5142, o17x5153, o17x4717,
    o17x5293, o17x5389, o17x5467, o17x5300, o17x5318,
   o17x5054, o17x5488, o17x5413, o17x5489, o17x4768, o17x5490, o17x5480, o17x5481, o17x5307,
   o17x5063, o17x5491, o17x4933, o17x5019, o17x5177, o17x5447, o17x5492, o17x5200, o17x4974]
    q17x8f5_part_0029 q17x8f5_part_0030 q17x8f5_part_0043 q17x8f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0058 : Tree := (.leaf [o17x4665, o17x4698, o17x5102,
    o17x5213, o17x5376, o17x4705, o17x4716, o17x5161,
   o17x5327, o17x5310, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0059 : Tree := (.leaf [o17x5376])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0060 : Tree := (.leaf [o17x5479,o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0061 : Tree := (.leaf [o17x5376,o17x4705])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0062 : Tree := (.leaf [o17x5479,o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0063 : Tree := (.split [o17x4665, o17x4698, o17x5102,
    o17x5406, o17x5258, o17x5161, o17x5309, o17x5408,
   o17x4680, o17x5310, o17x5130, o17x5200] q17x8f5_part_0059 q17x8f5_part_0060 q17x8f5_part_0061
    q17x8f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0064 : Tree := (.leaf [o17x4665, o17x4698, o17x4845,
    o17x5102, o17x5213, o17x5232, o17x5376, o17x4705,
   o17x4716, o17x5310, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0065 : Tree := (.leaf [o17x4665, o17x5102,
   o17x5213, o17x4705, o17x4716])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0066 : Tree := (.leaf
    [o17x4665,o17x5249,o17x4790,o17x4901,o17x5479])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0067 : Tree := (.leaf [o17x4821,o17x5102,o17x5249,o17x5213])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0068 : Tree := (.leaf [o17x4821,o17x5249,o17x5213])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0069 : Tree := (.split [o17x5295, o17x4847, o17x4972,
    o17x5269, o17x5258, o17x5161, o17x4813, o17x5309,
   o17x4867, o17x4873, o17x5068, o17x5310, o17x5256, o17x5130] q17x8f5_part_0065 q17x8f5_part_0066
    q17x8f5_part_0067 q17x8f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0070 : Tree := (.split [o17x5264, o17x5159, o17x5369,
   o17x5476, o17x4896, o17x5389, o17x4731, o17x5299, o17x4868, o17x5215, o17x5283, o17x5151,
   o17x5054, o17x5357, o17x4886, o17x4891, o17x5008, o17x5387, o17x5364, o17x5217, o17x4973,
   o17x4957, o17x5386, o17x5398, o17x5502, o17x5436, o17x4897, o17x4944, o17x4952, o17x5378,
   o17x5321, o17x4963, o17x5392, o17x4918, o17x5468, o17x4899, o17x4721, o17x5337, o17x5381]
    q17x8f5_part_0058 q17x8f5_part_0063 q17x8f5_part_0064 q17x8f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0071 : Tree := (.leaf [o17x4717, o17x4731, o17x5092])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0072 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0073 : Tree := (.leaf [o17x4731,o17x5269,o17x5161])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0074 : Tree := (.leaf [o17x4717,o17x4790,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0075 : Tree := (.split [o17x4665, o17x4698, o17x5264,
    o17x5478,
   o17x4896, o17x5151, o17x5398, o17x5309, o17x4680, o17x5321, o17x4963, o17x5310, o17x4899,
   o17x4721, o17x5200] q17x8f5_part_0071 q17x8f5_part_0072 q17x8f5_part_0073 q17x8f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0076 : Tree := (.leaf [o17x4665, o17x4698, o17x5248,
    o17x5299, o17x5151, o17x5066,
   o17x5398, o17x5486, o17x5365, o17x5321])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0077 : Tree := (.leaf [o17x4665, o17x5142, o17x5153,
    o17x5250, o17x5151, o17x4791, o17x5300, o17x5066,
   o17x4838, o17x4933, o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0078 : Tree := (.leaf [o17x4665, o17x4698, o17x5264,
    o17x4790, o17x5151, o17x4791, o17x5269, o17x4901,
   o17x5398, o17x5310])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0079 : Tree := (.leaf [o17x5264,o17x4821,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0080 : Tree := (.split [o17x4717, o17x5478, o17x4896,
    o17x4956, o17x5488, o17x5505, o17x5242, o17x5489,
   o17x5015, o17x5309, o17x4840, o17x4680, o17x5056, o17x4829, o17x4855, o17x5469, o17x4899,
   o17x5177, o17x5200] q17x8f5_part_0076 q17x8f5_part_0077 q17x8f5_part_0078 q17x8f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0081 : Tree := (.leaf [o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0083 : Tree := (.leaf [o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0085 : Tree := (.split [o17x5264, o17x4821, o17x4790,
    o17x5215, o17x4791, o17x5269, o17x5357, o17x5242,
   o17x5364, o17x5309, o17x4873, o17x5321, o17x4829, o17x4721, o17x5256] q17x8f5_part_0081
    q17x8f5_part_0082 q17x8f5_part_0083 q17x8f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0086 : Tree := (.leaf [o17x4717, o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0087 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0088 : Tree := (.leaf [o17x5357,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0089 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0090 : Tree := (.split [o17x5264, o17x4821, o17x4790,
    o17x4791, o17x5269, o17x4914, o17x5242, o17x5015,
   o17x5309, o17x4873, o17x5321, o17x5506, o17x4829, o17x5256] q17x8f5_part_0086 q17x8f5_part_0087
    q17x8f5_part_0088 q17x8f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0091 : Tree := (.split [o17x5295, o17x5159, o17x5249,
    o17x4847, o17x4805, o17x5293, o17x5389, o17x4972,
   o17x4886, o17x4891, o17x4848, o17x5008, o17x5387, o17x5217, o17x5258, o17x4957, o17x4824,
   o17x5285, o17x5503, o17x5436, o17x5479, o17x5378, o17x5442, o17x5392, o17x5068, o17x5468,
   o17x5504, o17x5337, o17x5484, o17x5078] q17x8f5_part_0075 q17x8f5_part_0080 q17x8f5_part_0085
    q17x8f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0092 : Tree := (.leaf [o17x4843, o17x4966, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0093 : Tree := (.leaf [o17x4843,o17x5258])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0094 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0095 : Tree := (.leaf [o17x5249,o17x4843])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0096 : Tree := (.split [o17x5159,
   o17x5102, o17x4705, o17x4892] q17x8f5_part_0092 q17x8f5_part_0093 q17x8f5_part_0094
    q17x8f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0099 : Tree := (.leaf [o17x4843])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0101 : Tree := (.split
    [o17x5159,o17x5249,o17x4901,o17x4888,o17x5068] q17x8f5_part_0097 q17x8f5_part_0098
    q17x8f5_part_0099 q17x8f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0102 : Tree := (.leaf
    [o17x5231,o17x5249,o17x4705,o17x4731,o17x4888,o17x5242,o17x4892])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0103 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0104 : Tree := (.leaf [o17x5159,o17x5271])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0105 : Tree := (.leaf [o17x5231,o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0106 : Tree := (.leaf [o17x5231,o17x5332])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0107 : Tree := (.split
    [o17x5249,o17x4901,o17x4843,o17x4888,o17x5242,o17x4892,o17x4829] q17x8f5_part_0103
    q17x8f5_part_0104 q17x8f5_part_0105 q17x8f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0108 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5263, o17x5213, o17x5369, o17x5250, o17x4787,
   o17x5232, o17x4788, o17x4790, o17x5299, o17x4868, o17x5215, o17x5269, o17x5357, o17x4891,
   o17x4848, o17x5217, o17x4813, o17x5252, o17x5309, o17x5327, o17x4873, o17x4798, o17x4919,
   o17x5339, o17x5310, o17x4899, o17x5260, o17x4721, o17x5256, o17x5337] q17x8f5_part_0096
    q17x8f5_part_0101 q17x8f5_part_0102 q17x8f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0109 : Tree := (.leaf [o17x5008])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0110 : Tree := (.leaf [o17x5008,o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0111 : Tree := (.leaf [o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0112 : Tree := (.leaf [o17x4903])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0113 : Tree := (.split [o17x5159, o17x5357, o17x4721]
    q17x8f5_part_0109 q17x8f5_part_0110 q17x8f5_part_0111 q17x8f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0114 : Tree := (.leaf [o17x5357])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0117 : Tree := (.leaf [o17x4850])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0118 : Tree := (.split [o17x5159,o17x4903,o17x5443,o17x5312]
    q17x8f5_part_0114 q17x8f5_part_0115 q17x8f5_part_0116 q17x8f5_part_0117)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0119 : Tree := (.leaf [o17x5159,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0120 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0121 : Tree := (.leaf [o17x5215])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0123 : Tree := (.split
    [o17x4822,o17x5333,o17x4903,o17x5288,o17x5332,o17x4899] q17x8f5_part_0119 q17x8f5_part_0120
    q17x8f5_part_0121 q17x8f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0124 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0125 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0127 : Tree := (.leaf [o17x5312])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0128 : Tree := (.split
    [o17x4903,o17x4850,o17x4814,o17x5288,o17x5332,o17x5279] q17x8f5_part_0124 q17x8f5_part_0125
    q17x8f5_part_0126 q17x8f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0129 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5249, o17x4847, o17x5263, o17x4805, o17x5250,
   o17x4790, o17x5299, o17x4868, o17x4791, o17x5269, o17x4901, o17x5301, o17x4841, o17x4848,
   o17x4914, o17x5271, o17x5242, o17x5217, o17x5258, o17x4866, o17x4813, o17x5436, o17x5479,
   o17x4825, o17x5015, o17x5308, o17x5309, o17x4977, o17x4873, o17x5321, o17x4817, o17x5068,
   o17x4829, o17x5292, o17x4919, o17x5310, o17x5256] q17x8f5_part_0113 q17x8f5_part_0118
    q17x8f5_part_0123 q17x8f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0130 : Tree := (.split [o17x4819, o17x4846, o17x5395,
    o17x5238, o17x4906, o17x5262, o17x5239, o17x4872,
   o17x4823, o17x5472, o17x5243, o17x5319, o17x5311, o17x5495, o17x5394, o17x5496, o17x5331,
   o17x5497, o17x5058, o17x5498, o17x5474, o17x5475, o17x5499, o17x4953, o17x5275, o17x5500,
   o17x4836, o17x5073, o17x4967, o17x5338, o17x4904, o17x4968, o17x5487, o17x4969, o17x5065,
   o17x5060, o17x5433, o17x5501, o17x4974, o17x5075] q17x8f5_part_0070 q17x8f5_part_0091
    q17x8f5_part_0108 q17x8f5_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0131 : Tree := (.leaf [o17x4665, o17x5142, o17x5153,
    o17x4805, o17x4778, o17x5238,
   o17x5478, o17x4896, o17x5378, o17x5275, o17x5487])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0132 : Tree := (.leaf [o17x5142, o17x5153, o17x4845,
    o17x4778, o17x5478, o17x4901, o17x4870, o17x5019,
   o17x4773, o17x4860])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0133 : Tree := (.leaf [o17x5264,o17x4821,o17x5238])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0134 : Tree := (.leaf [o17x5142, o17x5153, o17x4821,
    o17x4778, o17x5238, o17x4790, o17x5299, o17x5269,
   o17x4870, o17x4903])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0135 : Tree := (.split [o17x5159, o17x5300, o17x5066,
    o17x5318, o17x4823, o17x4973, o17x4718, o17x5424,
   o17x4768, o17x5319, o17x5309, o17x4680, o17x5056, o17x4829, o17x5338, o17x5468, o17x5280,
   o17x5177, o17x5200] q17x8f5_part_0131 q17x8f5_part_0132 q17x8f5_part_0133 q17x8f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0136 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0137 : Tree := (.leaf [o17x5159,o17x5431,o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0138 : Tree := (.leaf [o17x5159,o17x4790,o17x5269])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0139 : Tree := (.leaf [o17x4790,o17x5431,o17x4767])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0140 : Tree := (.split [o17x5142, o17x5153, o17x4821,
    o17x4913, o17x4778, o17x5300, o17x5066, o17x4870,
   o17x5424, o17x4903, o17x4768, o17x5307, o17x5056, o17x5177, o17x4860, o17x5433] q17x8f5_part_0136
    q17x8f5_part_0137 q17x8f5_part_0138 q17x8f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0141 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0142 : Tree := (.leaf [o17x5159,o17x4990])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0143 : Tree := (.leaf [o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0144 : Tree := (.leaf [o17x4990,o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0145 : Tree := (.split [o17x5264, o17x4821, o17x5238,
    o17x4790, o17x5269, o17x5271, o17x4823, o17x4903,
   o17x5302, o17x4873, o17x4829, o17x4860, o17x5256] q17x8f5_part_0141 q17x8f5_part_0142
    q17x8f5_part_0143 q17x8f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0147 : Tree := (.leaf [o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0149 : Tree := (.leaf [o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0150 : Tree := (.split [o17x5264, o17x4821, o17x4913,
    o17x5238, o17x4790, o17x5269, o17x4823, o17x4927,
   o17x4990, o17x4903, o17x5307, o17x4873, o17x4829, o17x4860, o17x5256] q17x8f5_part_0146
    q17x8f5_part_0147 q17x8f5_part_0148 q17x8f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0151 : Tree := (.split [o17x4717, o17x4819, o17x4846,
   o17x5263, o17x5250, o17x5389, o17x4972, o17x4900, o17x4841, o17x4848, o17x5413, o17x5008,
   o17x5387, o17x5483, o17x5509, o17x5258, o17x4824, o17x5285, o17x5489, o17x5311, o17x5437,
   o17x5063, o17x5497, o17x4953, o17x5500, o17x5073, o17x5393, o17x5064, o17x4933, o17x4974]
    q17x8f5_part_0135 q17x8f5_part_0140 q17x8f5_part_0145 q17x8f5_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0152 : Tree := (.leaf [o17x5073, o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0153 : Tree := (.leaf [o17x5001])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0154 : Tree := (.leaf [o17x5073,o17x4746])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0155 : Tree := (.leaf [o17x5001,o17x5306])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0156 : Tree := (.split [o17x5142, o17x5153, o17x4748,
    o17x4905,
   o17x4848, o17x4767, o17x4903, o17x4768, o17x5079, o17x5056, o17x5177, o17x5447] q17x8f5_part_0152
    q17x8f5_part_0153 q17x8f5_part_0154 q17x8f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0157 : Tree := (.leaf [o17x5142, o17x5153, o17x4748,
    o17x4832, o17x5001, o17x5306, o17x5435, o17x4767,
   o17x4903, o17x5439, o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0158 : Tree := (.leaf [o17x5153, o17x4819,
   o17x5299, o17x5269, o17x5073])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0159 : Tree := (.leaf
    [o17x5153,o17x4748,o17x4832,o17x5306,o17x5435])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0160 : Tree := (.leaf [o17x5264,o17x4819,o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0161 : Tree := (.leaf [o17x5264,o17x4819,o17x4748,o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0162 : Tree := (.split [o17x4846, o17x5263, o17x5389,
    o17x4790, o17x4848, o17x4767, o17x4903, o17x5311,
   o17x4873, o17x5079, o17x4829, o17x5244, o17x5218, o17x5256] q17x8f5_part_0158 q17x8f5_part_0159
    q17x8f5_part_0160 q17x8f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0163 : Tree := (.leaf [o17x5142, o17x5153, o17x4748,
    o17x5248, o17x4832, o17x4881, o17x5001, o17x5306,
   o17x5435, o17x4903, o17x5439])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0164 : Tree := (.split [o17x4821, o17x4717, o17x4884,
    o17x4913, o17x4908, o17x4778, o17x5467, o17x4871,
   o17x4972, o17x5300, o17x5431, o17x4901, o17x5301, o17x4841, o17x5488, o17x5413, o17x5008,
   o17x5387, o17x4927, o17x5483, o17x4990, o17x5509, o17x4997, o17x4870, o17x5489, o17x5424,
   o17x5259, o17x5437, o17x5307, o17x5063, o17x4874, o17x5393, o17x5417, o17x5208, o17x4772,
   o17x5510, o17x4933, o17x4860, o17x5433] q17x8f5_part_0156 q17x8f5_part_0157 q17x8f5_part_0162
    q17x8f5_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0166 : Tree := (.leaf [o17x4990])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0167 : Tree := (.leaf [o17x5288])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0169 : Tree := (.split [o17x4717, o17x4866, o17x5058,
   o17x5310] q17x8f5_part_0165 q17x8f5_part_0166 q17x8f5_part_0167 q17x8f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0170 : Tree := (.leaf [o17x5387,o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0171 : Tree := (.leaf [o17x5387])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0172 : Tree := (.leaf [o17x5310])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0173 : Tree := (.leaf [o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0174 : Tree := (.split [o17x4717,o17x4990,o17x5307]
    q17x8f5_part_0170 q17x8f5_part_0171 q17x8f5_part_0172 q17x8f5_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0175 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0176 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0177 : Tree := (.leaf [o17x5058])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0178 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0179 : Tree := (.split
    [o17x4866,o17x4850,o17x4814,o17x5288,o17x5332,o17x5310] q17x8f5_part_0175 q17x8f5_part_0176
    q17x8f5_part_0177 q17x8f5_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0180 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0181 : Tree := (.leaf [o17x4717,o17x5307])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0183 : Tree := (.leaf [o17x4913])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0184 : Tree := (.split
    [o17x5240,o17x5424,o17x4850,o17x4814,o17x4876,o17x5310] q17x8f5_part_0180 q17x8f5_part_0181
    q17x8f5_part_0182 q17x8f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0185 : Tree := (.split [o17x5264, o17x4821, o17x4819,
    o17x4846, o17x4847, o17x5263, o17x4805, o17x5250,
   o17x5238, o17x4790, o17x5299, o17x4868, o17x5269, o17x4901, o17x5301, o17x4841, o17x4848,
   o17x4914, o17x5271, o17x4823, o17x5217, o17x5258, o17x4903, o17x4825, o17x5252, o17x5302,
   o17x5311, o17x5308, o17x5309, o17x4827, o17x4873, o17x4817, o17x4829, o17x5443, o17x5073,
   o17x5292, o17x5338, o17x5279, o17x4860, o17x5256] q17x8f5_part_0169 q17x8f5_part_0174
    q17x8f5_part_0179 q17x8f5_part_0184)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0189 : Tree := (.leaf [o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0190 : Tree := (.split [o17x4717,
   o17x4819, o17x5299, o17x5270, o17x5311] q17x8f5_part_0186 q17x8f5_part_0187 q17x8f5_part_0188
    q17x8f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0191 : Tree := (.leaf [o17x4848,o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0192 : Tree := (.leaf [o17x5266,o17x5439,o17x5339])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0193 : Tree := (.leaf [o17x4819,o17x5266])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0194 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0195 : Tree := (.split [o17x4717,o17x4748,o17x5306,o17x5294]
    q17x8f5_part_0191 q17x8f5_part_0192 q17x8f5_part_0193 q17x8f5_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0196 : Tree := (.leaf [o17x4717,
   o17x4914])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0197 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0198 : Tree := (.leaf [o17x4785,o17x4814])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0199 : Tree := (.leaf [o17x4785,o17x5431])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0200 : Tree := (.split [o17x4819, o17x5299, o17x5294,
    o17x5270, o17x4823, o17x5266, o17x5309] q17x8f5_part_0196 q17x8f5_part_0197 q17x8f5_part_0198
    q17x8f5_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0201 : Tree := (.leaf
    [o17x4785,o17x4819,o17x5299,o17x5431,o17x5294,o17x5270,o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0202 : Tree := (.split [o17x5264, o17x4821, o17x4846,
    o17x4847, o17x4805, o17x4884, o17x4832, o17x5234,
   o17x4913, o17x4790, o17x5216, o17x4881, o17x5269, o17x4901, o17x5301, o17x4841, o17x4990,
   o17x5509, o17x5258, o17x5424, o17x4903, o17x5009, o17x5251, o17x5302, o17x4966, o17x5307,
   o17x4873, o17x5063, o17x5039, o17x4829, o17x5244, o17x5417, o17x5256] q17x8f5_part_0190
    q17x8f5_part_0195 q17x8f5_part_0200 q17x8f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0203 : Tree := (.split [o17x5295, o17x5249, o17x5298,
    o17x4791, o17x5007, o17x4833, o17x4902, o17x4835,
   o17x5334, o17x5242, o17x5479, o17x5253, o17x5015, o17x5394, o17x4838, o17x5480, o17x5496,
   o17x5441, o17x5438, o17x5391, o17x5498, o17x5442, o17x5507, o17x4963, o17x5506, o17x5068,
   o17x4836, o17x4855, o17x4857, o17x4968, o17x5312, o17x5504, o17x5305, o17x5484, o17x4889,
   o17x5508, o17x4862, o17x5078, o17x5501, o17x5069] q17x8f5_part_0151 q17x8f5_part_0164
    q17x8f5_part_0185 q17x8f5_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x8f5_part_0204 : Tree := (.split [] q17x8f5_part_0028 q17x8f5_part_0057
    q17x8f5_part_0130 q17x8f5_part_0203)

/-- Generated certificate tree. -/
noncomputable def q17x8f5 : Tree := q17x8f5_part_0204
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
