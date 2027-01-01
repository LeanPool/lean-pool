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


/-- Subdivision tree `q17x8f2` for the tripleq17x8face2 case. -/
noncomputable def q17x8f2_part_0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0007 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0008 : Tree := (.leaf
    [o17x5231,o17x5369,o17x4809,o17x4827,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0009 : Tree := (.split [o17x5082, o17x5105, o17x5131,
    o17x5083, o17x4688, o17x4811, o17x4707, o17x4887,
   o17x4708, o17x5108, o17x4929, o17x5121] q17x8f2_part_0005 q17x8f2_part_0006 q17x8f2_part_0007
    q17x8f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0010 : Tree := (.split [o17x5355, o17x4786, o17x5254,
    o17x5213, o17x5224, o17x5225, o17x5226, o17x4810,
   o17x5363, o17x5364, o17x5335, o17x5139, o17x4957, o17x5143, o17x4897, o17x4710, o17x5365,
   o17x4730, o17x5366, o17x5229, o17x5367, o17x4949, o17x5368] q17x8f2_part_0002 q17x8f2_part_0003
    q17x8f2_part_0004 q17x8f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0011 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0012 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0014 : Tree := (.leaf [o17x4727])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0015 : Tree := (.split [o17x5104, o17x5085, o17x4708,
    o17x5135, o17x4775, o17x4669, o17x4726, o17x5112,
   o17x5089, o17x5373, o17x4730, o17x5207, o17x5027] q17x8f2_part_0011 q17x8f2_part_0012
    q17x8f2_part_0013 q17x8f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0017 : Tree := (.leaf [o17x5104, o17x5375, o17x5173,
    o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0018 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0019 : Tree := (.leaf [o17x5231,o17x5369,o17x4809])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0020 : Tree := (.leaf [o17x5231,o17x4809,o17x5173,o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0021 : Tree := (.split [o17x4811, o17x4887, o17x4708,
    o17x4822, o17x4929, o17x5335, o17x5374, o17x4730,
   o17x4949] q17x8f2_part_0017 q17x8f2_part_0018 q17x8f2_part_0019 q17x8f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0022 : Tree := (.leaf [o17x4818, o17x4727, o17x4730,
    o17x5375])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0023 : Tree := (.leaf
    [o17x4708,o17x5335,o17x5112,o17x4730,o17x5375])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0024 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0025 : Tree := (.leaf [o17x4818,o17x4727,o17x5375])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0026 : Tree := (.split [o17x4811, o17x4887, o17x4822,
    o17x4929, o17x4775, o17x4726, o17x5373, o17x5173,
   o17x5027] q17x8f2_part_0022 q17x8f2_part_0023 q17x8f2_part_0024 q17x8f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0027 : Tree := (.split [o17x5355, o17x5082, o17x4786,
    o17x5105, o17x5131, o17x5224, o17x5083, o17x5225,
   o17x4688, o17x5226, o17x4707, o17x5108, o17x5364, o17x5139, o17x5117, o17x4675, o17x5370,
   o17x5229, o17x5371, o17x5121, o17x5372, o17x4931, o17x4954, o17x5260, o17x4925, o17x5138]
    q17x8f2_part_0015 q17x8f2_part_0016 q17x8f2_part_0021 q17x8f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0028 : Tree := (.split [o17x4803, o17x4687, o17x5356,
    o17x5106, o17x5084, o17x5357, o17x5358,
    o17x4689, o17x4792, o17x5110, o17x4690, o17x4691, o17x5113, o17x5114, o17x5115, o17x4944,
    o17x5359, o17x4983, o17x4946, o17x4678, o17x4947, o17x5360, o17x5361, o17x5132, o17x4701,
    o17x5362, o17x5230, o17x5122, o17x5123, o17x5095, o17x4681] q17x8f2_part_0000 q17x8f2_part_0001
    q17x8f2_part_0010 q17x8f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0029 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0030 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0031 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0032 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0033 : Tree := (.leaf [o17x4804,o17x4788,o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0034 : Tree := (.split [o17x5385, o17x5082, o17x5356,
    o17x5232, o17x4961, o17x4731,
   o17x5225, o17x5095] q17x8f2_part_0030 q17x8f2_part_0031 q17x8f2_part_0032 q17x8f2_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0035 : Tree := (.leaf
    [o17x4715,o17x5385,o17x5295,o17x5232,o17x4961,o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0036 : Tree := (.leaf [o17x5385, o17x5082])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0037 : Tree := (.leaf [o17x4715,o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0038 : Tree := (.leaf
    [o17x4821,o17x4823,o17x5387,o17x5334,o17x5258])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0039 : Tree := (.leaf [o17x5385,o17x5082])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0040 : Tree := (.split [o17x5264, o17x4845, o17x5295,
    o17x5232, o17x4788, o17x4961, o17x4731, o17x5217,
   o17x5386, o17x5233, o17x4963, o17x4864] q17x8f2_part_0036 q17x8f2_part_0037 q17x8f2_part_0038
    q17x8f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0041 : Tree := (.leaf [o17x5385, o17x5264, o17x5295,
    o17x5082, o17x4804, o17x5232, o17x4788, o17x4811,
   o17x5388, o17x5095])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0042 : Tree := (.split [o17x5231, o17x4786,
   o17x5254, o17x5369, o17x5224, o17x4956, o17x4810, o17x5382, o17x5139, o17x4957, o17x4690,
   o17x4958, o17x4793, o17x4959, o17x4710, o17x4827, o17x4894, o17x4960, o17x5067, o17x5368,
   o17x5383, o17x5384] q17x8f2_part_0034 q17x8f2_part_0035 q17x8f2_part_0040 q17x8f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0043 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0044 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0045 : Tree := (.leaf [o17x4665,o17x4845,o17x5295])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0046 : Tree := (.leaf [o17x5385])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0047 : Tree := (.split [o17x4715, o17x4786, o17x5247,
    o17x4961,
   o17x5359] q17x8f2_part_0043 q17x8f2_part_0044 q17x8f2_part_0045 q17x8f2_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0048 : Tree := (.leaf [o17x4715,o17x4665,o17x4698,o17x4972])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0049 : Tree := (.leaf
    [o17x4665,o17x4845,o17x5295,o17x5159,o17x4666,o17x5065,o17x4974])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0050 : Tree := (.leaf [o17x4715, o17x4961])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0051 : Tree := (.leaf [o17x4715,o17x4665])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0052 : Tree := (.leaf [o17x4819,o17x5254,o17x5338,o17x4974])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0053 : Tree := (.leaf [o17x5254])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0054 : Tree := (.split [o17x4845, o17x5295, o17x5231,
    o17x4786, o17x4788, o17x5238, o17x5334, o17x5233,
   o17x5383] q17x8f2_part_0050 q17x8f2_part_0051 q17x8f2_part_0052 q17x8f2_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0055 : Tree := (.split [o17x5264, o17x5369, o17x5232,
    o17x5224, o17x5389, o17x4731, o17x4956, o17x4868,
   o17x5151, o17x4823, o17x5387, o17x5217, o17x4892, o17x4716, o17x4957, o17x4690, o17x5386,
   o17x5161, o17x4959, o17x4966, o17x5390, o17x5391, o17x5092, o17x4963, o17x5392, o17x5393,
   o17x5310, o17x4969, o17x5060, o17x4970] q17x8f2_part_0047 q17x8f2_part_0048 q17x8f2_part_0049
    q17x8f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0056 : Tree := (.leaf [o17x4786, o17x5268, o17x4966])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0057 : Tree := (.leaf [o17x4846,o17x5268,o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0058 : Tree := (.leaf [o17x4846,o17x5268,o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0059 : Tree := (.leaf [o17x4976,o17x5268,o17x4826])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0060 : Tree := (.split [o17x5258,
   o17x4957, o17x4692, o17x5383, o17x5384] q17x8f2_part_0056 q17x8f2_part_0057 q17x8f2_part_0058
    q17x8f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0061 : Tree := (.leaf [o17x4819,o17x4846,o17x5395,o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0062 : Tree := (.leaf [o17x4819,o17x4846,o17x5268,o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0063 : Tree := (.leaf [o17x4804,o17x4976,o17x4957])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0064 : Tree := (.leaf [o17x4846,o17x5338,o17x5065])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0065 : Tree := (.leaf [o17x4819,o17x4846,o17x5338])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0066 : Tree := (.leaf [o17x4819,o17x4804,o17x4976])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0067 : Tree := (.split
    [o17x5268,o17x5258,o17x4826,o17x5274,o17x4692] q17x8f2_part_0063 q17x8f2_part_0064
    q17x8f2_part_0065 q17x8f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0068 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5231, o17x5369, o17x5232, o17x4788, o17x5238,
   o17x4956, o17x4868, o17x5269, o17x4843, o17x4888, o17x4914, o17x4823, o17x5334, o17x5217,
   o17x4892, o17x4716, o17x5326, o17x5394, o17x4827, o17x5310, o17x5260] q17x8f2_part_0060
    q17x8f2_part_0061 q17x8f2_part_0062 q17x8f2_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0069 : Tree := (.leaf [o17x5385, o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0070 : Tree := (.leaf [o17x5385,o17x5388])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0071 : Tree := (.leaf
    [o17x4914,o17x5274,o17x4796,o17x5324,o17x5383])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0072 : Tree := (.leaf [o17x5385,o17x5225])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0073 : Tree := (.split [o17x4786, o17x4811, o17x5320,
   o17x4977] q17x8f2_part_0069 q17x8f2_part_0070 q17x8f2_part_0071 q17x8f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0074 : Tree := (.leaf [o17x4786,
   o17x4811, o17x5388, o17x5274])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0075 : Tree := (.leaf [o17x4786,o17x5238,o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0076 : Tree := (.leaf [o17x5238,o17x4823,o17x5274])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0077 : Tree := (.leaf [o17x4786,o17x5268,o17x5274])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0078 : Tree := (.split [o17x4956, o17x4914, o17x5334,
    o17x4957, o17x5310, o17x5324, o17x5383] q17x8f2_part_0074 q17x8f2_part_0075 q17x8f2_part_0076
    q17x8f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0079 : Tree := (.leaf [o17x4796])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0080 : Tree := (.leaf [o17x4868,o17x5336])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0081 : Tree := (.leaf [o17x4819])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0082 : Tree := (.leaf [o17x4819])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0083 : Tree := (.split
    [o17x4956,o17x5268,o17x4914,o17x5334,o17x5274,o17x5324] q17x8f2_part_0079 q17x8f2_part_0080
    q17x8f2_part_0081 q17x8f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0084 : Tree := (.leaf [o17x4803, o17x4819, o17x5224])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0085 : Tree := (.leaf [o17x4786,o17x4956])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0086 : Tree := (.leaf [o17x4819,o17x4956])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0087 : Tree := (.leaf [o17x4819,o17x4786,o17x5224])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0088 : Tree := (.split [o17x5214, o17x4811, o17x4914,
    o17x5136, o17x5274, o17x4796, o17x5324, o17x4898] q17x8f2_part_0084 q17x8f2_part_0085
    q17x8f2_part_0086 q17x8f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0089 : Tree := (.split [o17x5264, o17x4821, o17x5295,
    o17x5231, o17x5254, o17x4804, o17x5369, o17x5232,
   o17x4788, o17x4976, o17x4843, o17x5217, o17x4892, o17x5258, o17x5326, o17x4826, o17x5396,
   o17x4692, o17x4827, o17x4967, o17x4975, o17x5260] q17x8f2_part_0073 q17x8f2_part_0078
    q17x8f2_part_0083 q17x8f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0090 : Tree := (.split [o17x4895, o17x5102, o17x5103,
    o17x5263, o17x5213, o17x4787, o17x5376, o17x4705,
   o17x4896, o17x5299, o17x5226, o17x5215, o17x4906, o17x5357, o17x5358, o17x5262, o17x5335,
   o17x5110, o17x4951, o17x5377, o17x5252, o17x4893, o17x5327, o17x5378, o17x5379, o17x5370,
   o17x5380, o17x4798, o17x4954, o17x4899, o17x4955, o17x5381] q17x8f2_part_0042 q17x8f2_part_0055
    q17x8f2_part_0068 q17x8f2_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0091 : Tree := (.leaf [o17x4727, o17x5346, o17x5173])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0092 : Tree := (.leaf [o17x5231,o17x5083])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0093 : Tree := (.leaf [o17x5231,o17x5369,o17x5404])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0094 : Tree := (.leaf [o17x5369,o17x4727,o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0095 : Tree := (.split [o17x4818, o17x4687, o17x5105,
    o17x5237,
   o17x4795, o17x4797, o17x5403, o17x5138] q17x8f2_part_0091 q17x8f2_part_0092 q17x8f2_part_0093
    q17x8f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0096 : Tree := (.leaf [o17x5105,
   o17x5083, o17x5084])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0097 : Tree := (.leaf [o17x5105,o17x5083,o17x5084])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0098 : Tree := (.leaf [o17x4787,o17x4807,o17x5406,o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0099 : Tree := (.leaf [o17x5105,o17x4807,o17x5406])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0100 : Tree := (.split [o17x5231, o17x4687, o17x5369,
    o17x5405, o17x5368, o17x5260, o17x5138] q17x8f2_part_0096 q17x8f2_part_0097 q17x8f2_part_0098
    q17x8f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0101 : Tree := (.leaf [o17x4687, o17x5158])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0102 : Tree := (.leaf [o17x4687,o17x5405])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0103 : Tree := (.leaf [o17x5215,o17x4850,o17x4893])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0104 : Tree := (.leaf [o17x5215,o17x4850])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0105 : Tree := (.split [o17x5231, o17x4805, o17x4787,
    o17x4807, o17x5406, o17x5283, o17x5217, o17x4827,
   o17x4955] q17x8f2_part_0101 q17x8f2_part_0102 q17x8f2_part_0103 q17x8f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0106 : Tree := (.leaf [o17x4687, o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0107 : Tree := (.leaf [o17x4687])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0108 : Tree := (.leaf [o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0110 : Tree := (.split [o17x4818, o17x5369, o17x4787,
    o17x4807, o17x5158, o17x5217, o17x4850, o17x4955] q17x8f2_part_0106 q17x8f2_part_0107
    q17x8f2_part_0108 q17x8f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0111 : Tree := (.split [o17x5355, o17x5082, o17x4705,
    o17x5224, o17x4809,
   o17x4811, o17x4707, o17x5388, o17x5401, o17x5108, o17x4929, o17x5227, o17x4792, o17x5139,
   o17x5125, o17x5186, o17x4670, o17x4812, o17x5114, o17x4675, o17x4816, o17x5029, o17x4701,
   o17x5182, o17x5027, o17x5123, o17x5402] q17x8f2_part_0095 q17x8f2_part_0100 q17x8f2_part_0105
    q17x8f2_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0112 : Tree := (.leaf [o17x5105, o17x4675, o17x5123,
    o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0113 : Tree := (.leaf [o17x4909,o17x5405,o17x5408,o17x5123])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0114 : Tree := (.leaf [o17x4787,o17x5182,o17x4955])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0115 : Tree := (.leaf
    [o17x4787,o17x5405,o17x4675,o17x5182,o17x4955])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0116 : Tree := (.split [o17x4687, o17x5084, o17x4809,
    o17x4811,
   o17x4707, o17x4689, o17x5186, o17x5407] q17x8f2_part_0112 q17x8f2_part_0113 q17x8f2_part_0114
    q17x8f2_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0117 : Tree := (.leaf [o17x4956, o17x4809, o17x4707,
    o17x4689, o17x5186])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0118 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0119 : Tree := (.leaf [o17x4788,o17x5217,o17x5380])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0120 : Tree := (.leaf [o17x4809,o17x4707,o17x5186,o17x5029])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0121 : Tree := (.split [o17x4687, o17x5263, o17x4787,
    o17x4906, o17x4811, o17x5262, o17x4959, o17x5408,
   o17x4955] q17x8f2_part_0117 q17x8f2_part_0118 q17x8f2_part_0119 q17x8f2_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0122 : Tree := (.leaf [o17x4809, o17x5186, o17x5029,
    o17x5156])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0123 : Tree := (.leaf [o17x4895,o17x5380])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0124 : Tree := (.leaf [o17x5264,o17x5380])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0125 : Tree := (.leaf [o17x5264,o17x5029])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0126 : Tree := (.split [o17x5263, o17x4787, o17x5232,
    o17x4788, o17x5215, o17x4811, o17x5262, o17x5217,
   o17x4959, o17x4955] q17x8f2_part_0122 q17x8f2_part_0123 q17x8f2_part_0124 q17x8f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0127 : Tree := (.leaf [o17x4675, o17x5182])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0128 : Tree := (.leaf [o17x4788,o17x5262])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0129 : Tree := (.leaf [o17x4788,o17x5262])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0130 : Tree := (.leaf [o17x4788,o17x5262])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0131 : Tree := (.split [o17x4787, o17x4807, o17x5215,
    o17x4809, o17x4811, o17x4707, o17x5401, o17x5227,
   o17x5186, o17x4812, o17x5029, o17x4955] q17x8f2_part_0127 q17x8f2_part_0128 q17x8f2_part_0129
    q17x8f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0132 : Tree := (.split [o17x5355, o17x5231, o17x5082,
    o17x5369, o17x5106, o17x5224, o17x4896, o17x5406,
   o17x5283, o17x4929, o17x5139, o17x4670, o17x5114, o17x4893, o17x4710, o17x5378, o17x4827,
   o17x4701, o17x5368, o17x5260, o17x5095] q17x8f2_part_0116 q17x8f2_part_0121 q17x8f2_part_0126
    q17x8f2_part_0131)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0133 : Tree := (.leaf [o17x4896])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0134 : Tree := (.leaf [o17x4896,o17x5368])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0135 : Tree := (.leaf [o17x4896])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0137 : Tree := (.split [o17x5355, o17x5082, o17x4809,
    o17x5139,
   o17x5186, o17x4670, o17x4812, o17x5407, o17x4893, o17x4816, o17x5029] q17x8f2_part_0133
    q17x8f2_part_0134 q17x8f2_part_0135 q17x8f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0138 : Tree := (.leaf [o17x5029])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0139 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0140 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0141 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0142 : Tree := (.split
    [o17x5264,o17x5082,o17x4896,o17x5139,o17x4670,o17x4893,o17x5260] q17x8f2_part_0138
    q17x8f2_part_0139 q17x8f2_part_0140 q17x8f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0143 : Tree := (.leaf
    [o17x5264,o17x4821,o17x4785,o17x4819,o17x5295,o17x5260])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0145 : Tree := (.leaf [o17x4821,o17x4896])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0146 : Tree := (.leaf [o17x4821,o17x4896])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0147 : Tree := (.leaf [o17x4821,o17x4914])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0148 : Tree := (.split [o17x4756, o17x4785, o17x5082,
    o17x5214, o17x4809, o17x4689, o17x4670, o17x4812,
   o17x5407, o17x4816] q17x8f2_part_0144 q17x8f2_part_0145 q17x8f2_part_0146 q17x8f2_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0149 : Tree := (.split [o17x5231, o17x5263, o17x5213,
    o17x4805, o17x4787, o17x5232, o17x4788, o17x5106,
   o17x5224, o17x5215, o17x4811, o17x4707, o17x5262, o17x5217, o17x4824, o17x5114, o17x5378,
   o17x5396, o17x4827, o17x5095, o17x4955] q17x8f2_part_0137 q17x8f2_part_0142 q17x8f2_part_0143
    q17x8f2_part_0148)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0151 : Tree := (.leaf [o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0152 : Tree := (.leaf [o17x4785,o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0153 : Tree := (.leaf [o17x4785,o17x5283])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0154 : Tree := (.split [o17x4818, o17x5158, o17x5401,
    o17x5228] q17x8f2_part_0150 q17x8f2_part_0151 q17x8f2_part_0152 q17x8f2_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0155 : Tree := (.leaf [o17x5401,o17x4701])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0156 : Tree := (.leaf [o17x5232,o17x5401,o17x4893])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0157 : Tree := (.leaf [o17x4785,o17x5232,o17x5262])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0158 : Tree := (.leaf [o17x4785,o17x5232,o17x5401])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0159 : Tree := (.split [o17x4788,o17x5283,o17x4675,o17x5182]
    q17x8f2_part_0155 q17x8f2_part_0156 q17x8f2_part_0157 q17x8f2_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0160 : Tree := (.leaf [o17x4675,o17x5182])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0161 : Tree := (.leaf [o17x5262,o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0162 : Tree := (.leaf [o17x5262,o17x4914,o17x5228])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0163 : Tree := (.leaf [o17x5262,o17x4813,o17x5182])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0164 : Tree := (.split [o17x4785,o17x5232] q17x8f2_part_0160
    q17x8f2_part_0161 q17x8f2_part_0162 q17x8f2_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0165 : Tree := (.leaf [o17x5283,o17x5401,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0166 : Tree := (.leaf [o17x5232])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0167 : Tree := (.leaf [o17x5232,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0168 : Tree := (.leaf [o17x5232,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0169 : Tree := (.split [o17x4785,o17x4818,o17x5228]
    q17x8f2_part_0165 q17x8f2_part_0166 q17x8f2_part_0167 q17x8f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0170 : Tree := (.split [o17x4756, o17x5231, o17x5082,
    o17x4805, o17x4787, o17x5106, o17x5224, o17x4807,
   o17x5406, o17x5215, o17x4809, o17x4811, o17x4707, o17x4689, o17x5108, o17x4929, o17x5227,
   o17x5217, o17x5139, o17x5186, o17x4670, o17x4812, o17x4850, o17x5114, o17x4816, o17x4827,
   o17x5027, o17x5123, o17x4955] q17x8f2_part_0154 q17x8f2_part_0159 q17x8f2_part_0164
    q17x8f2_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0171 : Tree := (.split [o17x4803, o17x4786, o17x5254,
    o17x5131, o17x4806, o17x5225, o17x5397, o17x5226,
   o17x4810, o17x4843, o17x4887, o17x4822, o17x5364, o17x5374, o17x5145, o17x5398, o17x4981,
   o17x5117, o17x5030, o17x5399, o17x5365, o17x4983, o17x5229, o17x5230, o17x5400, o17x4985,
   o17x4975, o17x4949, o17x5289] q17x8f2_part_0111 q17x8f2_part_0132 q17x8f2_part_0149
    q17x8f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x8f2_part_0172 : Tree := (.split [] q17x8f2_part_0028 q17x8f2_part_0029
    q17x8f2_part_0090 q17x8f2_part_0171)

/-- Generated certificate tree. -/
noncomputable def q17x8f2 : Tree := q17x8f2_part_0172
theorem okq17x8f2 : (covered 17 dirs17 (4, 0, 4) (0, 1, 0) (1, 0, 1) q17x8f2 |||
  (sunMask% [
      "2z231/500024010000802z23/200440088z51/4z50/8z75/1000100000004z325/4z51/4z14/10",
      "40000000004z26/8z160/4z60/21000002z66/308z16/2z284/1z252/4z57/22z10/8z82/48z75",
      "/1z29/8z45/4z182/2z126/1013z13/48z16/c02z41/4z793/4z50/49z23/120004z71/4z44/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
