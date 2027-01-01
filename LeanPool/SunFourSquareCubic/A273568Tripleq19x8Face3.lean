/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x8f3` for the tripleq19x8face3 case. -/
noncomputable def q19x8f3_part_0000 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0001 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0002 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0003 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0004 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0005 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0006 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0007 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0008 : Tree := (.leaf [o19x5264,o19x5747,o19x5921])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0009 : Tree := (.split [o19x5189, o19x5585, o19x5319,
    o19x5768, o19x5336, o19x5283, o19x5399, o19x5729,
   o19x5919, o19x5356, o19x5474, o19x5920, o19x5393, o19x5757] q19x8f3_part_0005 q19x8f3_part_0006
    q19x8f3_part_0007 q19x8f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0010 : Tree := (.split [o19x5273, o19x5755, o19x5657,
    o19x5213, o19x5567, o19x5471, o19x5830, o19x5790,
   o19x5913, o19x5177, o19x5322, o19x5914, o19x5293, o19x5915, o19x5791, o19x5640, o19x5916,
   o19x5198, o19x5917, o19x5507, o19x5918] q19x8f3_part_0002 q19x8f3_part_0003 q19x8f3_part_0004
    q19x8f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0011 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0012 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0013 : Tree := (.leaf [o19x5182,o19x5177,o19x5356])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0014 : Tree := (.leaf [o19x5182,o19x5356])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0015 : Tree := (.split [o19x5113, o19x5264, o19x5134,
    o19x5135, o19x5624, o19x5117, o19x5613, o19x5152,
   o19x5463, o19x5197, o19x5923, o19x5918] q19x8f3_part_0011 q19x8f3_part_0012 q19x8f3_part_0013
    q19x8f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0016 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0017 : Tree := (.leaf [o19x5134, o19x5135,
   o19x5624, o19x5152, o19x5197])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0018 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0019 : Tree := (.leaf
    [o19x5411,o19x5152,o19x5177,o19x5914,o19x5474])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0020 : Tree := (.leaf [o19x5152,o19x5505,o19x5177,o19x5924])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0021 : Tree := (.split [o19x5264, o19x5174, o19x5356,
    o19x5747, o19x5393, o19x5918] q19x8f3_part_0017 q19x8f3_part_0018 q19x8f3_part_0019
    q19x8f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0022 : Tree := (.leaf [o19x5824, o19x5134, o19x5563,
    o19x5135, o19x5117])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0023 : Tree := (.leaf [o19x5134,o19x5563,o19x5135,o19x5117])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0024 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0025 : Tree := (.leaf [o19x5824,o19x5660,o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0026 : Tree := (.split [o19x5113, o19x5264, o19x5624,
    o19x5152, o19x5505, o19x5174, o19x5356, o19x5747,
   o19x5197, o19x5924, o19x5393] q19x8f3_part_0022 q19x8f3_part_0023 q19x8f3_part_0024
    q19x8f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0027 : Tree := (.split [o19x5189, o19x5273, o19x5238,
    o19x5657, o19x5585, o19x5768, o19x5648, o19x5567,
   o19x5221, o19x5475, o19x5591, o19x5399, o19x5854, o19x5217, o19x5293, o19x5791, o19x5476,
   o19x5640, o19x5916, o19x5500, o19x5198, o19x5818, o19x5507, o19x5922, o19x5129, o19x5757]
    q19x8f3_part_0015 q19x8f3_part_0016 q19x8f3_part_0021 q19x8f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0028 : Tree := (.split [o19x5714, o19x5315, o19x5603,
    o19x5898, o19x5219, o19x5455, o19x5456,
    o19x5899, o19x5770, o19x5774, o19x5900, o19x5211, o19x5398, o19x5901, o19x5902, o19x5223,
    o19x5903, o19x5224, o19x5904, o19x5905, o19x5215, o19x5170, o19x5825, o19x5906, o19x5907,
    o19x5736, o19x5646, o19x5908, o19x5909, o19x5460, o19x5910, o19x5911, o19x5748, o19x5483,
    o19x5912, o19x5226] q19x8f3_part_0000 q19x8f3_part_0001 q19x8f3_part_0010 q19x8f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0029 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0030 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0031 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0032 : Tree := (.leaf
    [o19x5653,o19x5318,o19x5486,o19x5399,o19x5832])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0033 : Tree := (.leaf [o19x5242,o19x5750,o19x5293,o19x5640])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0034 : Tree := (.split [o19x5714, o19x5189, o19x5315,
    o19x5898, o19x5899, o19x5900, o19x5650, o19x5398, o19x5614,
   o19x5410, o19x5938, o19x5909, o19x5484, o19x5485] q19x8f3_part_0030 q19x8f3_part_0031
    q19x8f3_part_0032 q19x8f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0035 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0036 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0037 : Tree := (.leaf [o19x5723,o19x5399])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0038 : Tree := (.leaf [o19x5900,o19x5399])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0039 : Tree := (.split
    [o19x5653,o19x5218,o19x5318,o19x5623,o19x5478,o19x5486,o19x5485] q19x8f3_part_0035
    q19x8f3_part_0036 q19x8f3_part_0037 q19x8f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0040 : Tree := (.leaf [o19x5218, o19x5189, o19x5623,
    o19x5939, o19x5899])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0041 : Tree := (.leaf [o19x5653,o19x5218,o19x5623,o19x5478])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0042 : Tree := (.leaf
    [o19x5728,o19x5353,o19x5374,o19x5872,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0043 : Tree := (.leaf
    [o19x5218,o19x5189,o19x5353,o19x5938,o19x5911])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0044 : Tree := (.split [o19x5723, o19x5318, o19x5898,
    o19x5749, o19x5780, o19x5306, o19x5486, o19x5242,
   o19x5750, o19x5222, o19x5398, o19x5399, o19x5401, o19x5334, o19x5480, o19x5751, o19x5772,
   o19x5813] q19x8f3_part_0040 q19x8f3_part_0041 q19x8f3_part_0042 q19x8f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0045 : Tree := (.leaf [o19x5898, o19x5266,
   o19x5900, o19x5485])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0046 : Tree := (.leaf [o19x5898,o19x5334,o19x5485])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0047 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0048 : Tree := (.leaf [o19x5266,o19x5640])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0049 : Tree := (.split [o19x5714, o19x5189, o19x5318,
    o19x5315, o19x5899, o19x5242, o19x5750, o19x5650,
   o19x5399, o19x5751, o19x5410, o19x5938, o19x5940, o19x5832] q19x8f3_part_0045 q19x8f3_part_0046
    q19x8f3_part_0047 q19x8f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0050 : Tree := (.split [o19x5239, o19x5755, o19x5213,
    o19x5219, o19x5234, o19x5781, o19x5305,
   o19x5455, o19x5411, o19x5471, o19x5902, o19x5729, o19x5542, o19x5790, o19x5297, o19x5786,
   o19x5177, o19x5356, o19x5322, o19x5936, o19x5915, o19x5474, o19x5910, o19x5288, o19x5779,
   o19x5639, o19x5807, o19x5937, o19x5642, o19x5201, o19x5526, o19x5918, o19x5757] q19x8f3_part_0034
    q19x8f3_part_0039 q19x8f3_part_0044 q19x8f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0051 : Tree := (.leaf [o19x5218, o19x5351, o19x5478,
    o19x5554])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0052 : Tree := (.leaf [o19x5218,o19x5610,o19x5620,o19x5723])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0053 : Tree := (.leaf [o19x5620,o19x5723,o19x5318,o19x5554])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0054 : Tree := (.leaf
    [o19x5218,o19x5723,o19x5318,o19x5478,o19x5399])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0055 : Tree := (.split [o19x5653,
   o19x5305, o19x5623, o19x5220, o19x5471, o19x5535, o19x5536, o19x5943, o19x5225] q19x8f3_part_0051
    q19x8f3_part_0052 q19x8f3_part_0053 q19x8f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0056 : Tree := (.leaf [o19x5939])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0057 : Tree := (.leaf [o19x5295])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0058 : Tree := (.leaf [o19x5723,o19x5295])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0059 : Tree := (.leaf [o19x5723])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0060 : Tree := (.split [o19x5653, o19x5610, o19x5620,
    o19x5784, o19x5541, o19x5623, o19x5220, o19x5471,
   o19x5944] q19x8f3_part_0056 q19x8f3_part_0057 q19x8f3_part_0058 q19x8f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0061 : Tree := (.leaf [o19x5653, o19x5242, o19x5471])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0062 : Tree := (.leaf [o19x5653,o19x5784,o19x5541,o19x5471])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0063 : Tree := (.leaf [o19x5219,o19x5784,o19x5471])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0064 : Tree := (.leaf [o19x5653,o19x5242,o19x5471])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0065 : Tree := (.split [o19x5620, o19x5168, o19x5945,
    o19x5731, o19x5723, o19x5318, o19x5758, o19x5220,
   o19x5295] q19x8f3_part_0061 q19x8f3_part_0062 q19x8f3_part_0063 q19x8f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0066 : Tree := (.leaf [o19x5653, o19x5623,
   o19x5485])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0067 : Tree := (.leaf [o19x5653,o19x5620,o19x5220])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0068 : Tree := (.leaf [o19x5724,o19x5220,o19x5745,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0070 : Tree := (.split [o19x5239, o19x5723, o19x5318,
    o19x5898, o19x5219, o19x5305, o19x5306, o19x5242,
   o19x5471, o19x5750, o19x5398, o19x5399, o19x5946, o19x5910] q19x8f3_part_0066 q19x8f3_part_0067
    q19x8f3_part_0068 q19x8f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0071 : Tree := (.split [o19x5280, o19x5755, o19x5213,
    o19x5767, o19x5777, o19x5780, o19x5781, o19x5455,
   o19x5769, o19x5486, o19x5411, o19x5374, o19x5222, o19x5729, o19x5872, o19x5334, o19x5480,
   o19x5297, o19x5495, o19x5322, o19x5941, o19x5333, o19x5772, o19x5813, o19x5532, o19x5915,
   o19x5474, o19x5488, o19x5760, o19x5942, o19x5779, o19x5639, o19x5642] q19x8f3_part_0055
    q19x8f3_part_0060 q19x8f3_part_0065 q19x8f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0072 : Tree := (.leaf [o19x5353, o19x5946])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0073 : Tree := (.leaf [o19x5731,o19x5946,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0074 : Tree := (.leaf [o19x5731,o19x5946,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0075 : Tree := (.leaf [o19x5353,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0076 : Tree := (.split [o19x5242, o19x5471, o19x5401,
    o19x5333, o19x5915, o19x5947,
   o19x5474] q19x8f3_part_0072 q19x8f3_part_0073 q19x8f3_part_0074 q19x8f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0077 : Tree := (.leaf [o19x5220, o19x5915])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0078 : Tree := (.leaf [o19x5220,o19x5915,o19x5752])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0079 : Tree := (.leaf [o19x5220,o19x5681,o19x5752])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0080 : Tree := (.leaf [o19x5681])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0081 : Tree := (.split [o19x5731, o19x5724, o19x5758,
    o19x5455, o19x5295, o19x5948, o19x5312, o19x5325] q19x8f3_part_0077 q19x8f3_part_0078
    q19x8f3_part_0079 q19x8f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0082 : Tree := (.leaf [o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0084 : Tree := (.leaf [o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0085 : Tree := (.leaf [o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0086 : Tree := (.split [o19x5731, o19x5724, o19x5758,
    o19x5661, o19x5242, o19x5295, o19x5312, o19x5681,
   o19x5325, o19x5752] q19x8f3_part_0082 q19x8f3_part_0083 q19x8f3_part_0084 q19x8f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0087 : Tree := (.leaf [o19x5333])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0088 : Tree := (.leaf [o19x5731,o19x5946,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0089 : Tree := (.leaf [o19x5731,o19x5724,o19x5312,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0090 : Tree := (.leaf [o19x5724,o19x5282])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0091 : Tree := (.split
    [o19x5353,o19x5242,o19x5474,o19x5726,o19x5681,o19x5325,o19x5752] q19x8f3_part_0087
    q19x8f3_part_0088 q19x8f3_part_0089 q19x8f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0092 : Tree := (.split [o19x5728, o19x5280, o19x5239,
    o19x5318, o19x5755, o19x5749, o19x5219, o19x5780,
   o19x5781, o19x5306, o19x5241, o19x5486, o19x5774, o19x5374, o19x5750, o19x5691, o19x5398,
   o19x5399, o19x5745, o19x5480, o19x5751, o19x5297, o19x5786, o19x5376, o19x5772, o19x5760,
   o19x5327, o19x5779] q19x8f3_part_0076 q19x8f3_part_0081 q19x8f3_part_0086 q19x8f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0093 : Tree := (.leaf [o19x5189, o19x5648, o19x5266,
    o19x5325,
   o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0094 : Tree := (.leaf
    [o19x5189,o19x5213,o19x5899,o19x5938,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0095 : Tree := (.leaf [o19x5774,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0096 : Tree := (.leaf
    [o19x5189,o19x5648,o19x5266,o19x5325,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0097 : Tree := (.split [o19x5282, o19x5780, o19x5274,
    o19x5234,
   o19x5781, o19x5816, o19x5293, o19x5915] q19x8f3_part_0093 q19x8f3_part_0094 q19x8f3_part_0095
    q19x8f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0098 : Tree := (.leaf [o19x5282, o19x5274, o19x5234,
    o19x5305])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0099 : Tree := (.leaf [o19x5305])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0100 : Tree := (.leaf [o19x5390,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0101 : Tree := (.leaf [o19x5282,o19x5274,o19x5234])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0102 : Tree := (.split [o19x5213, o19x5780, o19x5781,
    o19x5486, o19x5480, o19x5915, o19x5760, o19x5779] q19x8f3_part_0098 q19x8f3_part_0099
    q19x8f3_part_0100 q19x8f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0103 : Tree := (.leaf [o19x5486, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0104 : Tree := (.leaf [o19x5486,o19x5684,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0105 : Tree := (.leaf [o19x5724,o19x5486,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0106 : Tree := (.leaf [o19x5724,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0107 : Tree := (.split [o19x5661, o19x5282, o19x5780,
    o19x5274, o19x5781, o19x5774, o19x5390, o19x5760,
   o19x5325, o19x5752] q19x8f3_part_0103 q19x8f3_part_0104 q19x8f3_part_0105 q19x8f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0108 : Tree := (.leaf [o19x5714, o19x5315, o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0109 : Tree := (.leaf [o19x5234,o19x5781,o19x5774])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0110 : Tree := (.leaf [o19x5781,o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0111 : Tree := (.leaf [o19x5737,o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0112 : Tree := (.split [o19x5661, o19x5282, o19x5780,
    o19x5266, o19x5720, o19x5293, o19x5325, o19x5684] q19x8f3_part_0108 q19x8f3_part_0109
    q19x8f3_part_0110 q19x8f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0113 : Tree := (.split [o19x5728, o19x5280, o19x5239,
    o19x5318, o19x5755, o19x5715, o19x5265, o19x5306,
   o19x5353, o19x5242, o19x5471, o19x5750, o19x5691, o19x5398, o19x5399, o19x5401, o19x5751,
   o19x5786, o19x5772, o19x5474, o19x5681] q19x8f3_part_0097 q19x8f3_part_0102 q19x8f3_part_0107
    q19x8f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0114 : Tree := (.split [o19x5203, o19x5210, o19x5643,
    o19x5657, o19x5319, o19x5768, o19x5717, o19x5770,
   o19x5355, o19x5336, o19x5283, o19x5771, o19x5404, o19x5246, o19x5901, o19x5340, o19x5925,
   o19x5830, o19x5919, o19x5783, o19x5321, o19x5215, o19x5926, o19x5778, o19x5658, o19x5927,
   o19x5914, o19x5928, o19x5929, o19x5930, o19x5931, o19x5773, o19x5932, o19x5776, o19x5916,
   o19x5819, o19x5764, o19x5492, o19x5407, o19x5933, o19x5912, o19x5934, o19x5935, o19x5226,
   o19x5548] q19x8f3_part_0050 q19x8f3_part_0071 q19x8f3_part_0092 q19x8f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0115 : Tree := (.leaf [o19x5113, o19x5660, o19x5567,
    o19x5959, o19x5197,
   o19x5129])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0116 : Tree := (.leaf
    [o19x5113,o19x5660,o19x5567,o19x5959,o19x5577,o19x5129,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0117 : Tree := (.leaf [o19x5248,o19x5960,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0118 : Tree := (.leaf [o19x5113,o19x5660,o19x5959,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0119 : Tree := (.split [o19x5824, o19x5475,
   o19x5211, o19x5720, o19x5152, o19x5505, o19x5224, o19x5454, o19x5957, o19x5909, o19x5924,
   o19x5923, o19x5958, o19x5517] q19x8f3_part_0115 q19x8f3_part_0116 q19x8f3_part_0117
    q19x8f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0120 : Tree := (.leaf [o19x5824, o19x5455, o19x5567,
    o19x5924,
   o19x5129, o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0121 : Tree := (.leaf
    [o19x5455,o19x5774,o19x5567,o19x5329,o19x5918])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0122 : Tree := (.leaf
    [o19x5567,o19x5242,o19x5248,o19x5505,o19x5764,o19x5960,o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0123 : Tree := (.leaf
    [o19x5824,o19x5248,o19x5505,o19x5558,o19x5960,o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0124 : Tree := (.split [o19x5239, o19x5411, o19x5475,
    o19x5211, o19x5961, o19x5177, o19x5915, o19x5962,
   o19x5474, o19x5909, o19x5526, o19x5226] q19x8f3_part_0120 q19x8f3_part_0121 q19x8f3_part_0122
    q19x8f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0125 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0126 : Tree := (.leaf [o19x5475,o19x5915])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0127 : Tree := (.leaf [o19x5815,o19x5703,o19x5915])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0128 : Tree := (.leaf [o19x5360,o19x5475,o19x5815])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0129 : Tree := (.split [o19x5239, o19x5715, o19x5242,
    o19x5248, o19x5505, o19x5558, o19x5797, o19x5961,
   o19x5474, o19x5699, o19x5909, o19x5684, o19x5764, o19x5960, o19x5958, o19x5526] q19x8f3_part_0125
    q19x8f3_part_0126 q19x8f3_part_0127 q19x8f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0130 : Tree := (.leaf [o19x5660, o19x5211, o19x5152,
    o19x5924, o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0131 : Tree := (.leaf
    [o19x5248,o19x5152,o19x5474,o19x5909,o19x5924,o19x5764,o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0132 : Tree := (.leaf
    [o19x5248,o19x5815,o19x5474,o19x5764,o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0133 : Tree := (.leaf
    [o19x5248,o19x5815,o19x5474,o19x5924,o19x5764,o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0134 : Tree := (.split [o19x5824, o19x5715, o19x5360,
    o19x5475, o19x5720, o19x5505, o19x5558, o19x5454,
   o19x5957, o19x5958, o19x5526] q19x8f3_part_0130 q19x8f3_part_0131 q19x8f3_part_0132
    q19x8f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0135 : Tree := (.split [o19x5189, o19x5273, o19x5264,
    o19x5238,
   o19x5157, o19x5898, o19x5768, o19x5456, o19x5648, o19x5266, o19x5900, o19x5650, o19x5408,
   o19x5854, o19x5614, o19x5250, o19x5903, o19x5217, o19x5904, o19x5155, o19x5215, o19x5252,
   o19x5499, o19x5170, o19x5907, o19x5174, o19x5736, o19x5791, o19x5908, o19x5726, o19x5747,
   o19x5460, o19x5314, o19x5955, o19x5507, o19x5508, o19x5956] q19x8f3_part_0119 q19x8f3_part_0124
    q19x8f3_part_0129 q19x8f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0136 : Tree := (.leaf [o19x5264, o19x5567,
   o19x5211, o19x5830, o19x5329, o19x5747])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0137 : Tree := (.leaf
    [o19x5319,o19x5242,o19x5211,o19x5335,o19x5830,o19x5747,o19x5935])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0138 : Tree := (.leaf
    [o19x5264,o19x5319,o19x5242,o19x5335,o19x5248,o19x5155,o19x5747,o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0139 : Tree := (.leaf
    [o19x5264,o19x5567,o19x5242,o19x5248,o19x5155,o19x5747,o19x5960])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0140 : Tree := (.split [o19x5157, o19x5898, o19x5455,
    o19x5648, o19x5475, o19x5250, o19x5903, o19x5160,
   o19x5908, o19x5909, o19x5507, o19x5226, o19x5918, o19x5921] q19x8f3_part_0136 q19x8f3_part_0137
    q19x8f3_part_0138 q19x8f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0141 : Tree := (.leaf [o19x5585, o19x5250, o19x5908,
   o19x5917, o19x5483, o19x5507, o19x5484, o19x5934, o19x5485])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0142 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0143 : Tree := (.leaf [o19x5769, o19x5242, o19x5246,
    o19x5542, o19x5250, o19x5297, o19x5484, o19x5934,
   o19x5485, o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0144 : Tree := (.leaf
    [o19x5769,o19x5242,o19x5246,o19x5250,o19x5908,o19x5921])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0145 : Tree := (.split [o19x5213, o19x5319, o19x5898,
    o19x5455, o19x5335, o19x5830, o19x5903, o19x5904,
   o19x5909, o19x5779, o19x5935, o19x5226, o19x5918] q19x8f3_part_0141 q19x8f3_part_0142
    q19x8f3_part_0143 q19x8f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0146 : Tree := (.leaf [o19x5898, o19x5455, o19x5306,
    o19x5903, o19x5908, o19x5909])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0147 : Tree := (.leaf
    [o19x5643,o19x5898,o19x5455,o19x5296,o19x5297,o19x5909,o19x5934])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0148 : Tree := (.leaf
    [o19x5280,o19x5318,o19x5306,o19x5717,o19x5750,o19x5751,o19x5297,o19x5684,o19x5934])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0149 : Tree := (.leaf
    [o19x5280,o19x5264,o19x5306,o19x5854,o19x5751,o19x5297,o19x5908,o19x5909,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0150 : Tree := (.split [o19x5319, o19x5648, o19x5769,
    o19x5242, o19x5771, o19x5246, o19x5830, o19x5248,
   o19x5542, o19x5250, o19x5217, o19x5155, o19x5388, o19x5226, o19x5918, o19x5548] q19x8f3_part_0146
    q19x8f3_part_0147 q19x8f3_part_0148 q19x8f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0151 : Tree := (.leaf [o19x5157, o19x5699, o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0152 : Tree := (.leaf [o19x5319,o19x5335,o19x5918])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0153 : Tree := (.leaf
    [o19x5319,o19x5771,o19x5830,o19x5815,o19x5388,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0154 : Tree := (.leaf
    [o19x5157,o19x5373,o19x5335,o19x5815,o19x5797,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0155 : Tree := (.split [o19x5264, o19x5648, o19x5306,
    o19x5769, o19x5242, o19x5246, o19x5854, o19x5248,
   o19x5250, o19x5903, o19x5217, o19x5904, o19x5558, o19x5155, o19x5908, o19x5747, o19x5909,
   o19x5684] q19x8f3_part_0151 q19x8f3_part_0152 q19x8f3_part_0153 q19x8f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0156 : Tree := (.split [o19x5189, o19x5239, o19x5273,
    o19x5768, o19x5219, o19x5963, o19x5456, o19x5770,
   o19x5411, o19x5471, o19x5650, o19x5404, o19x5408, o19x5614, o19x5543, o19x5790, o19x5215,
   o19x5499, o19x5926, o19x5961, o19x5177, o19x5736, o19x5322, o19x5914, o19x5915, o19x5791,
   o19x5962, o19x5931, o19x5474, o19x5916, o19x5955, o19x5764, o19x5814, o19x5964, o19x5526]
    q19x8f3_part_0140 q19x8f3_part_0145 q19x8f3_part_0150 q19x8f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0157 : Tree := (.leaf [o19x5281, o19x5903, o19x5908])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0158 : Tree := (.leaf [o19x5770,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0159 : Tree := (.leaf [o19x5281,o19x5770,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0160 : Tree := (.leaf [o19x5702,o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0161 : Tree := (.split [o19x5189,
   o19x5273, o19x5264, o19x5854, o19x5815, o19x5797, o19x5155, o19x5499, o19x5170, o19x5736,
   o19x5322, o19x5699, o19x5747, o19x5820] q19x8f3_part_0157 q19x8f3_part_0158 q19x8f3_part_0159
    q19x8f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0162 : Tree := (.leaf [o19x5273, o19x5815, o19x5699,
    o19x5747])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0163 : Tree := (.leaf [o19x5728,o19x5318,o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0164 : Tree := (.leaf [o19x5728,o19x5318,o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0165 : Tree := (.leaf [o19x5728,o19x5318])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0166 : Tree := (.split [o19x5280, o19x5189, o19x5319,
    o19x5790, o19x5155, o19x5751, o19x5297, o19x5926,
   o19x5410, o19x5322, o19x5915] q19x8f3_part_0162 q19x8f3_part_0163 q19x8f3_part_0164
    q19x8f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0167 : Tree := (.leaf [o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0168 : Tree := (.leaf [o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0170 : Tree := (.leaf [o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0171 : Tree := (.split [o19x5728, o19x5280, o19x5189,
    o19x5702, o19x5318, o19x5319, o19x5717, o19x5751] q19x8f3_part_0167 q19x8f3_part_0168
    q19x8f3_part_0169 q19x8f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0172 : Tree := (.leaf [o19x5499, o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0173 : Tree := (.leaf [o19x5728,o19x5318,o19x5751])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0174 : Tree := (.leaf
    [o19x5728,o19x5318,o19x5319,o19x5751,o19x5297])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0175 : Tree := (.leaf [o19x5728,o19x5245,o19x5519,o19x5262])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0176 : Tree := (.split [o19x5189, o19x5702, o19x5264,
    o19x5281, o19x5360, o19x5717, o19x5815, o19x5797,
   o19x5155, o19x5736, o19x5747, o19x5820, o19x5548] q19x8f3_part_0172 q19x8f3_part_0173
    q19x8f3_part_0174 q19x8f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0177 : Tree := (.split [o19x5239, o19x5238, o19x5715,
    o19x5265, o19x5768, o19x5648, o19x5306, o19x5373,
   o19x5769, o19x5266, o19x5242, o19x5471, o19x5335, o19x5691, o19x5404, o19x5246, o19x5408,
   o19x5399, o19x5729, o19x5340, o19x5830, o19x5248, o19x5703, o19x5250, o19x5217, o19x5543,
   o19x5558, o19x5321, o19x5296, o19x5816, o19x5914, o19x5474, o19x5681, o19x5325, o19x5314,
   o19x5684, o19x5764, o19x5388, o19x5814, o19x5328, o19x5765, o19x5526] q19x8f3_part_0161
    q19x8f3_part_0166 q19x8f3_part_0171 q19x8f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0178 : Tree := (.leaf [o19x5543, o19x5924])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0179 : Tree := (.leaf [o19x5543])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0180 : Tree := (.leaf [o19x5702,o19x5820,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0181 : Tree := (.leaf [o19x5702,o19x5820,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0182 : Tree := (.split [o19x5824, o19x5157, o19x5245,
    o19x5903, o19x5904, o19x5908, o19x5893] q19x8f3_part_0178 q19x8f3_part_0179 q19x8f3_part_0180
    q19x8f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0183 : Tree := (.leaf [o19x5157, o19x5898, o19x5245,
    o19x5904,
   o19x5170, o19x5908])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0184 : Tree := (.leaf
    [o19x5157,o19x5898,o19x5245,o19x5904,o19x5170,o19x5908,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0185 : Tree := (.leaf
    [o19x5702,o19x5373,o19x5245,o19x5830,o19x5170,o19x5388,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0186 : Tree := (.leaf
    [o19x5702,o19x5157,o19x5898,o19x5245,o19x5820,o19x5262])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0187 : Tree := (.split [o19x5903, o19x5543, o19x5961,
    o19x5765] q19x8f3_part_0183 q19x8f3_part_0184 q19x8f3_part_0185 q19x8f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0188 : Tree := (.leaf [o19x5543])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0189 : Tree := (.leaf [o19x5543,o19x5321,o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0190 : Tree := (.leaf [o19x5543,o19x5321,o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0192 : Tree := (.split [o19x5702, o19x5373, o19x5717,
    o19x5245, o19x5830, o19x5519, o19x5388, o19x5820,
   o19x5765, o19x5262] q19x8f3_part_0188 q19x8f3_part_0189 q19x8f3_part_0190 q19x8f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0193 : Tree := (.leaf [o19x5157,
   o19x5903, o19x5449, o19x5388, o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0194 : Tree := (.leaf [o19x5157,o19x5903])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0195 : Tree := (.leaf [o19x5373,o19x5830,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0196 : Tree := (.leaf
    [o19x5157,o19x5722,o19x5449,o19x5388,o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0197 : Tree := (.split [o19x5824, o19x5702, o19x5245,
    o19x5519, o19x5820, o19x5765, o19x5262] q19x8f3_part_0193 q19x8f3_part_0194 q19x8f3_part_0195
    q19x8f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0198 : Tree := (.split [o19x5189, o19x5239, o19x5622,
    o19x5264, o19x5238, o19x5281, o19x5715, o19x5768,
   o19x5219, o19x5360, o19x5648, o19x5306, o19x5242, o19x5246, o19x5408, o19x5854, o19x5248,
   o19x5815, o19x5505, o19x5217, o19x5558, o19x5797, o19x5155, o19x5252, o19x5499, o19x5736,
   o19x5791, o19x5474, o19x5726, o19x5747, o19x5314, o19x5684, o19x5764, o19x5507, o19x5396,
   o19x5526] q19x8f3_part_0182 q19x8f3_part_0187 q19x8f3_part_0192 q19x8f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0199 : Tree := (.split [o19x5714, o19x5315, o19x5657,
    o19x5899, o19x5387, o19x5336, o19x5472, o19x5398,
   o19x5901, o19x5949, o19x5950, o19x5919, o19x5303, o19x5481, o19x5825, o19x5951, o19x5778,
   o19x5495, o19x5496, o19x5497, o19x5356, o19x5646, o19x5952, o19x5228, o19x5293, o19x5938,
   o19x5640, o19x5910, o19x5953, o19x5288, o19x5198, o19x5707, o19x5326, o19x5754, o19x5826,
   o19x5393, o19x5954, o19x5832, o19x5757] q19x8f3_part_0135 q19x8f3_part_0156 q19x8f3_part_0177
    q19x8f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x8f3_part_0200 : Tree := (.split [] q19x8f3_part_0028 q19x8f3_part_0029
    q19x8f3_part_0114 q19x8f3_part_0199)

/-- Generated certificate tree. -/
noncomputable def q19x8f3 : Tree := q19x8f3_part_0200
theorem okq19x8f3 : (covered 19 dirs19 (4, 0, 4) (0, -1, 0) (1, 0, 1) q19x8f3 |||
  (sunMask% [
      "2z22/4z72/40000000008z320/2z241/8000008z10/1z141/84z24/86z16/8z44/4z86/c0804z1",
      "0/6000000003000060604080000002z21/4z14/8z284/8z10/590000000824z22/32402000002z",
      "96/414c8z13/4z11/1400008000000024010c1z14/104z16/200000008z98/14z33/80001a0002",
      "2004z34/2000000008z240/4z36/700000c8z50/44z33/8z40/10200004z330/501z374/8z45/5",
      "300000000c01804z413/8z121/100060048z15/26000001c0450440000020080000011z17/8z31",
      "/50200000010200004z28/108z15/900000050114010000008z37/c010100400028z23/2800100",
      "08z40/4z15/1408z26/2b001280d0d3z11/28z86/10148000000000148z19/4003000d00110000",
      "20000000008z65/4z104/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
