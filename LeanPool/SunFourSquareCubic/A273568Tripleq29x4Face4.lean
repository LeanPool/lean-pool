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


/-- Subdivision tree `q29x4f4` for the tripleq29x4face4 case. -/
noncomputable def q29x4f4_part_0000 : Tree := (.leaf [o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0001 : Tree := (.leaf [o29x5096,o29x5083])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0002 : Tree := (.leaf [o29x6001,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0003 : Tree := (.leaf [o29x6001,o29x5083,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0004 : Tree := (.split [o29x5797, o29x5056,
    o29x5042] q29x4f4_part_0000 q29x4f4_part_0001 q29x4f4_part_0002 q29x4f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0005 : Tree := (.leaf [o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0006 : Tree := (.leaf [o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0009 : Tree := (.split
    [o29x5096,o29x5073,o29x4955,o29x5029,o29x5089,o29x5083] q29x4f4_part_0005 q29x4f4_part_0006
    q29x4f4_part_0007 q29x4f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0010 : Tree := (.leaf [o29x5042])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0011 : Tree := (.leaf [o29x5042])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0013 : Tree := (.leaf [o29x5042])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0014 : Tree := (.split [o29x6001,o29x5797,o29x5056,o29x5075]
    q29x4f4_part_0010 q29x4f4_part_0011 q29x4f4_part_0012 q29x4f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0015 : Tree := (.leaf [o29x5797])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0016 : Tree := (.leaf [o29x5313])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0017 : Tree := (.leaf [o29x5313])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0018 : Tree := (.leaf [o29x5769])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0019 : Tree := (.split
    [o29x5096,o29x5073,o29x5028,o29x5029,o29x5089,o29x5083] q29x4f4_part_0015 q29x4f4_part_0016
    q29x4f4_part_0017 q29x4f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0020 : Tree := (.split [o29x5005,
    o29x5006, o29x5236, o29x4942, o29x5007, o29x5723, o29x5011, o29x4945, o29x5100, o29x5013,
    o29x5014, o29x5403, o29x5210, o29x5805, o29x5022, o29x5023, o29x4957, o29x5024, o29x5025,
    o29x5055, o29x5031, o29x5032, o29x5112, o29x4968, o29x5035, o29x5785, o29x5040, o29x5061,
    o29x5789, o29x5064, o29x6082, o29x5003, o29x5069, o29x5051] q29x4f4_part_0004 q29x4f4_part_0009
    q29x4f4_part_0014 q29x4f4_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0021 : Tree := (.leaf [o29x5011, o29x5107, o29x5429])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0022 : Tree := (.leaf [o29x5011,o29x5107,o29x5429,o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0023 : Tree := (.leaf [o29x5011,o29x5403,o29x6086,o29x5785])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0024 : Tree := (.leaf [o29x5005,o29x5429,o29x5338,o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0025 : Tree := (.split [o29x5014, o29x4955, o29x6083,
    o29x5230, o29x6084, o29x6085, o29x5222, o29x5051] q29x4f4_part_0021 q29x4f4_part_0022
    q29x4f4_part_0023 q29x4f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0026 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0027 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0028 : Tree := (.leaf [o29x5629])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0029 : Tree := (.leaf [o29x4950])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0030 : Tree := (.split [o29x5005, o29x5147, o29x5179,
    o29x4955, o29x6083, o29x5429, o29x5338, o29x5444,
   o29x5222] q29x4f4_part_0026 q29x4f4_part_0027 q29x4f4_part_0028 q29x4f4_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0031 : Tree := (.leaf [o29x5403, o29x5785, o29x5061,
    o29x5789,
   o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0032 : Tree := (.leaf [o29x5429,o29x5222,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0033 : Tree := (.leaf
    [o29x5403,o29x5785,o29x5061,o29x5789,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0034 : Tree := (.leaf [o29x5061,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0035 : Tree := (.split [o29x5005, o29x5629, o29x5769,
    o29x6083] q29x4f4_part_0031 q29x4f4_part_0032 q29x4f4_part_0033 q29x4f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0036 : Tree := (.leaf [o29x5338,
   o29x5222])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0037 : Tree := (.leaf [o29x5686,o29x5232])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0038 : Tree := (.leaf [o29x5686])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0039 : Tree := (.leaf [o29x5686,o29x5232])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0040 : Tree := (.split [o29x5005, o29x5629, o29x5147,
    o29x5179, o29x6083, o29x5429, o29x5444] q29x4f4_part_0036 q29x4f4_part_0037 q29x4f4_part_0038
    q29x4f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0041 : Tree := (.split [o29x5006, o29x5223, o29x5236,
    o29x4942, o29x5007, o29x5628, o29x5136, o29x5096,
   o29x5073, o29x4945, o29x5013, o29x5102, o29x5355, o29x5210, o29x5225, o29x5022, o29x4957,
   o29x5024, o29x5025, o29x5108, o29x5212, o29x5095, o29x5029, o29x5110, o29x5164, o29x5031,
   o29x5089, o29x5917, o29x4968, o29x5083, o29x5097, o29x5044, o29x5069, o29x5887] q29x4f4_part_0025
    q29x4f4_part_0030 q29x4f4_part_0035 q29x4f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0042 : Tree := (.leaf [o29x5797, o29x5802])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0043 : Tree := (.leaf [o29x5236,o29x5011])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0044 : Tree := (.leaf [o29x5092,o29x5550,o29x5797,o29x5861])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0045 : Tree := (.leaf [o29x5629,o29x5868,o29x5743])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0046 : Tree := (.split [o29x5586, o29x4942, o29x5623,
    o29x5024, o29x5112, o29x5056,
   o29x5785, o29x5806, o29x5852, o29x6082, o29x5075] q29x4f4_part_0042 q29x4f4_part_0043
    q29x4f4_part_0044 q29x4f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0047 : Tree := (.leaf [o29x5623, o29x5011, o29x5029,
    o29x5042, o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0048 : Tree := (.leaf [o29x5073,o29x5029,o29x5083])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0049 : Tree := (.leaf
    [o29x5586,o29x5623,o29x5056,o29x5743,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0050 : Tree := (.leaf
    [o29x5586,o29x5623,o29x5073,o29x5029,o29x5083])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0051 : Tree := (.split [o29x5236, o29x4942, o29x5136,
    o29x5096, o29x5629, o29x5024, o29x5769, o29x5089,
   o29x5785, o29x6082, o29x5051] q29x4f4_part_0047 q29x4f4_part_0048 q29x4f4_part_0049
    q29x4f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0052 : Tree := (.leaf [o29x5543, o29x5366, o29x5112,
    o29x5056, o29x5806])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0053 : Tree := (.leaf [o29x4942,o29x5024,o29x5112,o29x5056])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0054 : Tree := (.leaf [o29x5096,o29x5543,o29x5748])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0055 : Tree := (.leaf [o29x5096,o29x5543,o29x5748,o29x5095])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0056 : Tree := (.split [o29x5586, o29x5628, o29x5008,
    o29x5623, o29x4953, o29x5550, o29x5198, o29x5864,
   o29x5596, o29x5861, o29x5785, o29x5868, o29x5742, o29x5743, o29x5852, o29x5867, o29x5075]
    q29x4f4_part_0052 q29x4f4_part_0053 q29x4f4_part_0054 q29x4f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0057 : Tree := (.leaf [o29x4942, o29x5136,
   o29x5596, o29x5861, o29x6082])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0058 : Tree := (.leaf [o29x5236,o29x4942,o29x5136,o29x6082])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0059 : Tree := (.leaf
    [o29x5748,o29x4953,o29x5550,o29x5596,o29x5861,o29x5742])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0060 : Tree := (.leaf
    [o29x5136,o29x5550,o29x5024,o29x5596,o29x5742])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0061 : Tree := (.split [o29x5586, o29x5628, o29x5008,
    o29x5096, o29x5623, o29x5629, o29x5095, o29x5864,
   o29x5453, o29x5594, o29x5785, o29x5743, o29x5852, o29x5075] q29x4f4_part_0057 q29x4f4_part_0058
    q29x4f4_part_0059 q29x4f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0062 : Tree := (.split [o29x5005, o29x5006, o29x5007,
    o29x5723, o29x6001, o29x5014, o29x5397, o29x5403,
   o29x5778, o29x5805, o29x5023, o29x5661, o29x5025, o29x5055, o29x5862, o29x4963, o29x5848,
   o29x5981, o29x5031, o29x5032, o29x5091, o29x6087, o29x5035, o29x6088, o29x5040, o29x5283,
   o29x5061, o29x5789, o29x6089, o29x5469, o29x5866, o29x5795, o29x6090, o29x5003, o29x5069,
   o29x5801, o29x5922] q29x4f4_part_0046 q29x4f4_part_0051 q29x4f4_part_0056 q29x4f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0063 : Tree := (.leaf [o29x5403, o29x4968, o29x5789,
    o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0064 : Tree := (.leaf [o29x5686,o29x4968])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0065 : Tree := (.leaf
    [o29x5623,o29x5403,o29x5789,o29x5743,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0066 : Tree := (.leaf [o29x5686,o29x5687,o29x5649])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0067 : Tree := (.split [o29x5006,
   o29x4942, o29x5007, o29x5136, o29x5073, o29x4945, o29x5013, o29x5035, o29x5745] q29x4f4_part_0063
    q29x4f4_part_0064 q29x4f4_part_0065 q29x4f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0068 : Tree := (.leaf [o29x4968])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0069 : Tree := (.leaf [o29x5232,o29x4968])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0070 : Tree := (.leaf [o29x5007,o29x5649])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0071 : Tree := (.leaf [o29x6093])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0072 : Tree := (.split [o29x5006, o29x5686, o29x4942,
    o29x5136, o29x5073, o29x5687, o29x4945, o29x5334,
   o29x5179, o29x5025, o29x5444, o29x5745] q29x4f4_part_0068 q29x4f4_part_0069 q29x4f4_part_0070
    q29x4f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0073 : Tree := (.leaf [o29x5006, o29x5586,
   o29x5007, o29x5073, o29x5789, o29x5852, o29x5745])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0074 : Tree := (.leaf
    [o29x5006,o29x5073,o29x4945,o29x5334,o29x5745])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0075 : Tree := (.leaf
    [o29x5006,o29x5586,o29x5030,o29x5852,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0076 : Tree := (.leaf
    [o29x5006,o29x5334,o29x5546,o29x5699,o29x5513,o29x6096,o29x5852,o29x5745,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0077 : Tree := (.split [o29x4942, o29x5136, o29x5623,
    o29x5687, o29x5649, o29x5025, o29x6087, o29x5035,
   o29x6088, o29x5743, o29x5194, o29x6089, o29x6094, o29x6095] q29x4f4_part_0073 q29x4f4_part_0074
    q29x4f4_part_0075 q29x4f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0078 : Tree := (.leaf [o29x5006, o29x5136, o29x4945,
   o29x5179, o29x5025, o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0079 : Tree := (.leaf
    [o29x5604,o29x5136,o29x5179,o29x5430,o29x6098,o29x6093,o29x5426])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0080 : Tree := (.leaf
    [o29x5546,o29x6075,o29x5023,o29x6096,o29x5852,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0081 : Tree := (.leaf
    [o29x5604,o29x5486,o29x5546,o29x5551,o29x5503,o29x6096,o29x6093])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0082 : Tree := (.split [o29x5686, o29x5411, o29x5623,
    o29x5617, o29x5334, o29x5649, o29x5414, o29x5513,
   o29x6097, o29x6089, o29x5745, o29x5765, o29x6094] q29x4f4_part_0078 q29x4f4_part_0079
    q29x4f4_part_0080 q29x4f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0083 : Tree := (.split [o29x5005, o29x5236, o29x5628,
    o29x5722, o29x5723, o29x5096, o29x5629, o29x5778,
   o29x5210, o29x5024, o29x5769, o29x5662, o29x4961, o29x6083, o29x5095, o29x5347, o29x5981,
   o29x5031, o29x5091, o29x5089, o29x6057, o29x4965, o29x5917, o29x6091, o29x5083, o29x5925,
   o29x6092, o29x5758, o29x5315, o29x5956, o29x5755, o29x5069, o29x5922] q29x4f4_part_0067
    q29x4f4_part_0072 q29x4f4_part_0077 q29x4f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0084 : Tree := (.split [o29x5080, o29x5809, o29x5009,
    o29x4944, o29x5012, o29x5777, o29x5076,
    o29x4948, o29x5015, o29x5016, o29x5019, o29x5020, o29x5726, o29x4958, o29x5936, o29x5054,
    o29x5211, o29x5145, o29x5026, o29x5027, o29x5413, o29x5227, o29x4964, o29x5269, o29x5731,
    o29x5966, o29x5206, o29x5082, o29x5057, o29x5937, o29x6076, o29x5871, o29x5058, o29x5059,
    o29x5438, o29x5213, o29x5060, o29x5041, o29x5406, o29x5752, o29x5740, o29x5062, o29x5787,
    o29x6077, o29x6078, o29x6079, o29x5121, o29x5219, o29x5049, o29x5261, o29x5352, o29x5050,
    o29x5960, o29x5859, o29x6080, o29x6081, o29x5948, o29x5070, o29x5071] q29x4f4_part_0020
    q29x4f4_part_0041 q29x4f4_part_0062 q29x4f4_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0085 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0086 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0087 : Tree := (.leaf [o29x5769])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0088 : Tree := (.leaf [o29x5769])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0089 : Tree := (.split [o29x5294, o29x5006, o29x5009]
    q29x4f4_part_0085 q29x4f4_part_0086 q29x4f4_part_0087 q29x4f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0090 : Tree := (.leaf [o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0091 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0092 : Tree := (.leaf [o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0094 : Tree := (.split [o29x5294,o29x5235,o29x5161]
    q29x4f4_part_0090 q29x4f4_part_0091 q29x4f4_part_0092 q29x4f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0095 : Tree := (.leaf [o29x5294,o29x5235,o29x5009,o29x5769])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0096 : Tree := (.leaf [o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0097 : Tree := (.leaf [o29x5963])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0098 : Tree := (.leaf [o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0099 : Tree := (.leaf [o29x5963])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0100 : Tree := (.split [o29x5294,o29x5235,o29x5769]
    q29x4f4_part_0096 q29x4f4_part_0097 q29x4f4_part_0098 q29x4f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0101 : Tree := (.split [o29x5080, o29x4940, o29x5809,
    o29x5136, o29x5096, o29x5073, o29x5617, o29x5012, o29x5427,
   o29x5777, o29x4948, o29x5232, o29x5724, o29x5015, o29x5179, o29x5102, o29x4952, o29x5210,
   o29x5021, o29x5225, o29x5022, o29x4957, o29x5936, o29x5661, o29x4961, o29x5027, o29x6102,
   o29x5110, o29x5227, o29x5429, o29x5730, o29x5966, o29x5415, o29x4968, o29x5338, o29x5082,
   o29x5057, o29x5058, o29x5213, o29x5097, o29x5142, o29x5044, o29x6077, o29x5364, o29x5426,
   o29x5069, o29x5070] q29x4f4_part_0089 q29x4f4_part_0094 q29x4f4_part_0095 q29x4f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0102 : Tree := (.leaf [o29x5011, o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0103 : Tree := (.leaf [o29x5011,o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0104 : Tree := (.leaf [o29x5963,o29x5948])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0105 : Tree := (.leaf [o29x5011,o29x5289])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0106 : Tree := (.split [o29x5294, o29x5479, o29x5235,
    o29x4940, o29x4943, o29x5136, o29x5161, o29x5170,
   o29x5629, o29x5073, o29x5617, o29x5179, o29x5102, o29x5977, o29x5174, o29x5441, o29x5057]
    q29x4f4_part_0102 q29x4f4_part_0103 q29x4f4_part_0104 q29x4f4_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0107 : Tree := (.leaf [o29x5294, o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0108 : Tree := (.leaf [o29x5294,o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0109 : Tree := (.leaf [o29x5604,o29x5723,o29x5925,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0110 : Tree := (.leaf
    [o29x5604,o29x5723,o29x6024,o29x5612,o29x5925])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0111 : Tree := (.split [o29x5136, o29x5009,
   o29x5722, o29x5073, o29x5232, o29x4952, o29x4968, o29x5364, o29x5121, o29x5426, o29x5069]
    q29x4f4_part_0107 q29x4f4_part_0108 q29x4f4_part_0109 q29x4f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0112 : Tree := (.leaf [o29x5294,
   o29x5073])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0113 : Tree := (.leaf [o29x5294,o29x5073])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0114 : Tree := (.leaf [o29x5073,o29x6024,o29x5121])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0115 : Tree := (.leaf [o29x5294,o29x6024])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0116 : Tree := (.split [o29x5235, o29x5136, o29x5286,
    o29x4952, o29x5963, o29x5364, o29x5069] q29x4f4_part_0112 q29x4f4_part_0113 q29x4f4_part_0114
    q29x4f4_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0117 : Tree := (.leaf [o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0118 : Tree := (.leaf [o29x5486])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0119 : Tree := (.leaf [o29x5486,o29x5546,o29x6089,o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0120 : Tree := (.leaf [o29x5486,o29x5648,o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0121 : Tree := (.split [o29x5604, o29x5009, o29x5722,
    o29x5723, o29x5232, o29x6024, o29x5612, o29x5925,
   o29x5121, o29x5712] q29x4f4_part_0117 q29x4f4_part_0118 q29x4f4_part_0119 q29x4f4_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0123 : Tree := (.leaf [o29x5235,o29x5302])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0124 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0125 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0126 : Tree := (.split [o29x5604, o29x5486, o29x5009,
    o29x5722, o29x5589, o29x5232, o29x6024, o29x5612,
   o29x6104, o29x5121, o29x5712] q29x4f4_part_0122 q29x4f4_part_0123 q29x4f4_part_0124
    q29x4f4_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0127 : Tree := (.split [o29x5479, o29x5236, o29x5686,
    o29x5329, o29x5809, o29x4944, o29x5096, o29x5629,
   o29x5617, o29x5777, o29x4948, o29x5724, o29x5015, o29x5179, o29x5649, o29x5102, o29x5210,
   o29x4957, o29x5936, o29x5661, o29x5054, o29x5769, o29x5662, o29x5730, o29x5966, o29x5082,
   o29x6098, o29x6007, o29x6077, o29x5948, o29x6103, o29x5070] q29x4f4_part_0111 q29x4f4_part_0116
    q29x4f4_part_0121 q29x4f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0128 : Tree := (.leaf [o29x5235, o29x5170, o29x5174])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0129 : Tree := (.leaf [o29x5073])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0130 : Tree := (.leaf [o29x5174])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0132 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0133 : Tree := (.split [o29x5235,o29x5170] q29x4f4_part_0129
    q29x4f4_part_0130 q29x4f4_part_0131 q29x4f4_part_0132)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0134 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0135 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0137 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0138 : Tree := (.split [o29x5604, o29x5486, o29x5009,
    o29x5589, o29x5869, o29x5144, o29x5015, o29x5210,
   o29x5662] q29x4f4_part_0134 q29x4f4_part_0135 q29x4f4_part_0136 q29x4f4_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0139 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0140 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0141 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0142 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0143 : Tree := (.split [o29x5235,o29x5170] q29x4f4_part_0139
    q29x4f4_part_0140 q29x4f4_part_0141 q29x4f4_part_0142)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0144 : Tree := (.split [o29x5479, o29x4940, o29x5686,
    o29x5329, o29x5302, o29x5809, o29x5445, o29x5136,
   o29x4944, o29x5629, o29x5617, o29x5232, o29x5724, o29x5179, o29x5549, o29x5021, o29x4956,
   o29x5977, o29x5054, o29x5769, o29x6023, o29x5323, o29x6024, o29x6098, o29x5612, o29x5963,
   o29x5213, o29x5229, o29x5986, o29x6077, o29x5757, o29x5948, o29x5992, o29x5478] q29x4f4_part_0128
    q29x4f4_part_0133 q29x4f4_part_0138 q29x4f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0145 : Tree := (.split [o29x5005, o29x5411, o29x5628,
    o29x4945, o29x5334, o29x6001, o29x5076, o29x5162,
   o29x6099, o29x6100, o29x5019, o29x5024, o29x5950, o29x5951, o29x5164, o29x5952, o29x5089,
   o29x5430, o29x5414, o29x5431, o29x5432, o29x5761, o29x5666, o29x4975, o29x5083, o29x5060,
   o29x5234, o29x6101, o29x6093, o29x5758, o29x6097, o29x4991, o29x5803, o29x5045, o29x5625,
   o29x5437, o29x5130, o29x5049, o29x5050, o29x5444, o29x5745, o29x6080, o29x6081] q29x4f4_part_0101
    q29x4f4_part_0106 q29x4f4_part_0127 q29x4f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0146 : Tree := (.leaf [o29x5007, o29x5544,
   o29x4955, o29x5358, o29x5859, o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0147 : Tree := (.leaf [o29x5007,o29x5358,o29x5859,o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0148 : Tree := (.leaf [o29x4955,o29x5671,o29x5702])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0149 : Tree := (.leaf
    [o29x6075,o29x4955,o29x5692,o29x5083,o29x5702])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0150 : Tree := (.split [o29x5006, o29x5586, o29x5809,
    o29x5543, o29x5913, o29x5016,
   o29x5779, o29x5025, o29x5413, o29x5693, o29x5960, o29x5075] q29x4f4_part_0146 q29x4f4_part_0147
    q29x4f4_part_0148 q29x4f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0151 : Tree := (.leaf [o29x5006, o29x4948, o29x5994,
    o29x5859, o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0152 : Tree := (.leaf
    [o29x5006,o29x4948,o29x5453,o29x5859,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0153 : Tree := (.leaf [o29x5544,o29x5546,o29x6075,o29x5703])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0154 : Tree := (.leaf
    [o29x5687,o29x5546,o29x4948,o29x6075,o29x5210,o29x5453,o29x5703])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0155 : Tree := (.split [o29x5586, o29x5809, o29x4944,
    o29x5543, o29x5591, o29x5016, o29x5550, o29x5095,
   o29x5413, o29x5981, o29x5692, o29x5819, o29x5594, o29x5699, o29x5083, o29x5194, o29x6077,
   o29x5050, o29x5755, o29x5948] q29x4f4_part_0151 q29x4f4_part_0152 q29x4f4_part_0153
    q29x4f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0156 : Tree := (.leaf [o29x6107, o29x5016, o29x6075,
    o29x5785, o29x5960])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0157 : Tree := (.leaf
    [o29x4944,o29x6107,o29x6075,o29x5210,o29x6077,o29x6108])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0158 : Tree := (.leaf
    [o29x5622,o29x5210,o29x5501,o29x5736,o29x5703,o29x5131])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0159 : Tree := (.leaf
    [o29x5622,o29x6107,o29x5427,o29x6075,o29x5210,o29x5745])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0160 : Tree := (.split [o29x5586, o29x5543, o29x5913,
    o29x5544, o29x5013, o29x5591, o29x5371, o29x5546,
   o29x5550, o29x5692, o29x5499, o29x5819, o29x5693, o29x5671, o29x5603, o29x5861, o29x5965]
    q29x4f4_part_0156 q29x4f4_part_0157 q29x4f4_part_0158 q29x4f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0161 : Tree := (.leaf [o29x5050])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0162 : Tree := (.leaf [o29x5453,o29x5664])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0163 : Tree := (.leaf [o29x5962,o29x5745])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0164 : Tree := (.leaf [o29x5962,o29x5664,o29x5745])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0165 : Tree := (.split [o29x5622, o29x6107, o29x5544,
    o29x5427, o29x5591, o29x5546, o29x6075, o29x5210,
   o29x5692, o29x5499, o29x5819, o29x5703, o29x5920, o29x5755] q29x4f4_part_0161 q29x4f4_part_0162
    q29x4f4_part_0163 q29x4f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0166 : Tree := (.split [o29x5005, o29x5008, o29x5009,
    o29x5629, o29x5777, o29x5397, o29x5748,
   o29x5015, o29x5019, o29x5592, o29x5407, o29x5726, o29x4958, o29x5054, o29x5815, o29x5030,
   o29x4963, o29x5461, o29x5593, o29x5966, o29x5782, o29x5431, o29x5733, o29x5082, o29x5672,
   o29x5596, o29x5871, o29x5035, o29x6088, o29x5040, o29x5421, o29x5060, o29x5941, o29x5742,
   o29x5787, o29x5958, o29x5118, o29x5964, o29x5852, o29x5049, o29x6089, o29x5866, o29x6095,
   o29x5069, o29x5922] q29x4f4_part_0150 q29x4f4_part_0155 q29x4f4_part_0160 q29x4f4_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0167 : Tree := (.leaf [o29x5025, o29x5040, o29x5958,
    o29x5194])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0168 : Tree := (.leaf [o29x5334,o29x5664,o29x5194])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0169 : Tree := (.leaf
    [o29x5622,o29x5591,o29x5664,o29x5958,o29x6109])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0170 : Tree := (.leaf
    [o29x5622,o29x5551,o29x4961,o29x5503,o29x5664,o29x5958])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0171 : Tree := (.split [o29x5809, o29x5008, o29x5777,
    o29x4948, o29x5748, o29x5019,
   o29x4958, o29x5413, o29x5030, o29x5892, o29x5733, o29x5434, o29x5035, o29x5060, o29x5742,
   o29x5787, o29x6096, o29x5703, o29x5964, o29x5520, o29x5852, o29x5352, o29x5050, o29x6095,
   o29x5948, o29x5069] q29x4f4_part_0167 q29x4f4_part_0168 q29x4f4_part_0169 q29x4f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0172 : Tree := (.leaf [o29x5686, o29x5411, o29x5748,
    o29x5019,
   o29x5733, o29x5787, o29x5964, o29x5520])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0173 : Tree := (.leaf
    [o29x5622,o29x5236,o29x5686,o29x5411,o29x5557,o29x6093])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0174 : Tree := (.leaf
    [o29x5622,o29x5600,o29x5748,o29x5733,o29x5035,o29x5787,o29x5958])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0175 : Tree := (.leaf
    [o29x5622,o29x5686,o29x5411,o29x5600,o29x5557,o29x5728,o29x5030,o29x5733])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0176 : Tree := (.split [o29x5604, o29x5486, o29x5809,
    o29x5777, o29x4948, o29x5551, o29x5024, o29x5413,
   o29x6110, o29x5414, o29x6087, o29x5503, o29x5761, o29x5060, o29x6096, o29x6092, o29x6097,
   o29x5352, o29x5050, o29x5745, o29x5315] q29x4f4_part_0172 q29x4f4_part_0173 q29x4f4_part_0174
    q29x4f4_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0177 : Tree := (.leaf [o29x5544, o29x4948, o29x5815])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0178 : Tree := (.leaf [o29x5486,o29x4948,o29x5413])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0179 : Tree := (.leaf [o29x5486,o29x5544,o29x5815,o29x5819])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0180 : Tree := (.leaf [o29x5486,o29x5544,o29x6055])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0181 : Tree := (.split [o29x5622, o29x5008, o29x5543,
    o29x5591, o29x5748, o29x5019, o29x5592, o29x5779,
   o29x5551, o29x4964, o29x5499, o29x5892, o29x5733, o29x5035, o29x5664, o29x5655, o29x5060,
   o29x6096, o29x5958, o29x5703, o29x5920] q29x4f4_part_0177 q29x4f4_part_0178 q29x4f4_part_0179
    q29x4f4_part_0180)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0182 : Tree := (.leaf [o29x5543, o29x5779, o29x5413,
    o29x5035, o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0183 : Tree := (.leaf
    [o29x5483,o29x5689,o29x5557,o29x5413,o29x5538])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0184 : Tree := (.leaf
    [o29x5543,o29x5544,o29x5688,o29x5779,o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0185 : Tree := (.leaf
    [o29x5483,o29x5543,o29x5688,o29x5779,o29x5538])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0186 : Tree := (.split [o29x5622, o29x5486, o29x5600,
    o29x5008, o29x5748, o29x5592, o29x6111, o29x5551,
   o29x5728, o29x5030, o29x4964, o29x5414, o29x5733, o29x6024, o29x6062, o29x5958, o29x5745,
   o29x6109] q29x4f4_part_0182 q29x4f4_part_0183 q29x4f4_part_0184 q29x4f4_part_0185)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0187 : Tree := (.split [o29x5005, o29x5009, o29x4944,
    o29x5629, o29x5687, o29x6107, o29x5397, o29x5546,
   o29x5015, o29x6075, o29x5448, o29x5649, o29x5210, o29x5726, o29x5054, o29x5651, o29x5095,
   o29x5981, o29x5692, o29x5453, o29x5966, o29x5917, o29x5594, o29x5784, o29x5082, o29x5596,
   o29x5466, o29x5699, o29x5083, o29x5513, o29x5941, o29x6077, o29x5121, o29x6089, o29x5765,
   o29x5002, o29x5755] q29x4f4_part_0171 q29x4f4_part_0176 q29x4f4_part_0181 q29x4f4_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0188 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0189 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0190 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0191 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0192 : Tree := (.split [o29x5005, o29x5586, o29x5407,
    o29x5818, o29x4964, o29x5501, o29x5790] q29x4f4_part_0188 q29x4f4_part_0189 q29x4f4_part_0190
    q29x4f4_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0193 : Tree := (.leaf [o29x5407, o29x5798, o29x5818])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0194 : Tree := (.leaf
    [o29x5689,o29x5407,o29x5650,o29x5082,o29x6096])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0195 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0196 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0197 : Tree := (.split [o29x5005, o29x5009, o29x6107,
    o29x5427, o29x6075, o29x5461, o29x4964, o29x5871,
   o29x5664, o29x5360, o29x5755] q29x4f4_part_0193 q29x4f4_part_0194 q29x4f4_part_0195
    q29x4f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0198 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0199 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0200 : Tree := (.split [o29x5622, o29x5008, o29x5543,
    o29x5544, o29x5591, o29x5397, o29x5546, o29x5748,
   o29x5019, o29x5725, o29x5592, o29x5210, o29x5726, o29x5779, o29x4958, o29x5495, o29x5554,
   o29x5198, o29x5815, o29x6066, o29x5211, o29x5962, o29x5952, o29x5692, o29x5593, o29x5499,
   o29x5966, o29x5819, o29x5782, o29x5733, o29x5672, o29x5937, o29x5694, o29x5696, o29x5596,
   o29x6112, o29x5141, o29x6113, o29x5736, o29x5466, o29x5060, o29x5234, o29x5739, o29x6114,
   o29x6115, o29x5941, o29x5742, o29x5958, o29x5703, o29x5534, o29x6116, o29x5744, o29x5920,
   o29x5745] q29x4f4_part_0192 q29x4f4_part_0197 q29x4f4_part_0198 q29x4f4_part_0199)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0201 : Tree := (.leaf [o29x5819, o29x5871])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0202 : Tree := (.leaf [o29x5871])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0203 : Tree := (.leaf [o29x5819,o29x5871])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0204 : Tree := (.leaf [o29x5538])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0205 : Tree := (.split [o29x5005, o29x5008,
   o29x5629, o29x6107, o29x6055, o29x5019, o29x5495, o29x5054, o29x5952, o29x4964, o29x5082,
   o29x5060, o29x5941, o29x6101, o29x5824] q29x4f4_part_0201 q29x4f4_part_0202 q29x4f4_part_0203
    q29x4f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0206 : Tree := (.leaf [o29x5008])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0207 : Tree := (.leaf [o29x5670,o29x5095])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0208 : Tree := (.leaf [o29x5008])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0209 : Tree := (.leaf [o29x5670])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0210 : Tree := (.split [o29x5005, o29x5600, o29x4944,
    o29x5629, o29x5588, o29x5054, o29x5952, o29x6120,
   o29x5941, o29x6101, o29x6077, o29x5538] q29x4f4_part_0206 q29x4f4_part_0207 q29x4f4_part_0208
    q29x4f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0211 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0212 : Tree := (.leaf [o29x5008, o29x5884, o29x5941])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0213 : Tree := (.leaf [o29x5483,o29x5054,o29x5941])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0214 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0215 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0216 : Tree := (.split [o29x5600, o29x5588, o29x5637,
    o29x5225, o29x5670, o29x5439, o29x6121, o29x5453,
   o29x6120, o29x6101, o29x6062, o29x6077, o29x5538] q29x4f4_part_0212 q29x4f4_part_0213
    q29x4f4_part_0214 q29x4f4_part_0215)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0217 : Tree := (.split [o29x5622, o29x5486, o29x5009,
    o29x5687, o29x5543, o29x5427, o29x5591, o29x5397,
   o29x5546, o29x5748, o29x5689, o29x5448, o29x5690, o29x5592, o29x5210, o29x5726, o29x5650,
   o29x5779, o29x5551, o29x5797, o29x5024, o29x5651, o29x5145, o29x5728, o29x6110, o29x5692,
   o29x5729, o29x5499, o29x5430, o29x5966, o29x6117, o29x5733, o29x5694, o29x5696, o29x5596,
   o29x5035, o29x5566, o29x5466, o29x5655, o29x5737, o29x5701, o29x5739, o29x5740, o29x6118,
   o29x5742, o29x5451, o29x5744, o29x5745, o29x6119, o29x5755] q29x4f4_part_0205 q29x4f4_part_0210
    q29x4f4_part_0211 q29x4f4_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0218 : Tree := (.split [o29x5479, o29x5722, o29x5723,
    o29x5096, o29x5623, o29x5076, o29x5778, o29x5020,
   o29x5661, o29x5662, o29x5750, o29x5870, o29x5027, o29x5950, o29x5862, o29x5951, o29x5031,
   o29x5091, o29x5864, o29x6057, o29x5730, o29x5193, o29x5206, o29x5768, o29x5883, o29x5140,
   o29x6076, o29x5953, o29x5058, o29x5868, o29x5849, o29x5963, o29x5925, o29x5406, o29x5756,
   o29x5062, o29x5624, o29x5954, o29x5743, o29x5120, o29x5758, o29x6085, o29x4999, o29x6105,
   o29x5746, o29x5959, o29x6106, o29x5537, o29x5867, o29x6094, o29x5956, o29x5801, o29x5860,
   o29x5912] q29x4f4_part_0166 q29x4f4_part_0187 q29x4f4_part_0200 q29x4f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0219 : Tree := (.leaf [o29x5236,
   o29x6098, o29x6092, o29x6089])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0220 : Tree := (.leaf [o29x5236,o29x5232,o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0221 : Tree := (.leaf [o29x5726,o29x5413,o29x5733,o29x6089])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0222 : Tree := (.leaf [o29x5232,o29x5179,o29x5726,o29x6098])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0223 : Tree := (.split [o29x5686, o29x5411, o29x5076,
    o29x5015,
   o29x5020, o29x5661, o29x5027, o29x5060, o29x6097, o29x5050, o29x6094] q29x4f4_part_0219
    q29x4f4_part_0220 q29x4f4_part_0221 q29x4f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0224 : Tree := (.leaf [o29x5236, o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0225 : Tree := (.leaf [o29x5236])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0226 : Tree := (.leaf [o29x5027,o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0227 : Tree := (.leaf [o29x5986])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0228 : Tree := (.split [o29x5686, o29x5411, o29x5747,
    o29x5015, o29x5286, o29x5179, o29x4956, o29x5977,
   o29x5661, o29x5325, o29x5984, o29x5612, o29x5437] q29x4f4_part_0224 q29x4f4_part_0225
    q29x4f4_part_0226 q29x4f4_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0229 : Tree := (.leaf [o29x5413, o29x6089])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0230 : Tree := (.leaf [o29x5286])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0231 : Tree := (.leaf [o29x5543,o29x5691,o29x5779])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0232 : Tree := (.leaf [o29x5747,o29x5286,o29x5691])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0233 : Tree := (.split [o29x5483, o29x5411, o29x5689,
    o29x5020, o29x5726, o29x5027, o29x5733, o29x5698,
   o29x5508, o29x6094, o29x5538] q29x4f4_part_0229 q29x4f4_part_0230 q29x4f4_part_0231
    q29x4f4_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0234 : Tree := (.leaf [o29x5179, o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0235 : Tree := (.leaf [o29x5412,o29x5179])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0236 : Tree := (.leaf [o29x5698,o29x6094])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0237 : Tree := (.leaf [o29x5027,o29x5698,o29x5986])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0238 : Tree := (.split [o29x5686, o29x5688, o29x5747,
    o29x5689, o29x5286, o29x5691, o29x5726, o29x5952,
   o29x5730, o29x5984, o29x5508, o29x6098, o29x5437, o29x5538] q29x4f4_part_0234 q29x4f4_part_0235
    q29x4f4_part_0236 q29x4f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0239 : Tree := (.split [o29x5479, o29x5005, o29x5329,
    o29x5809, o29x5628, o29x5600, o29x5722,
   o29x4944, o29x5096, o29x5623, o29x5617, o29x5778, o29x5054, o29x5095, o29x5557, o29x5164,
   o29x5692, o29x5091, o29x6057, o29x5414, o29x5966, o29x5432, o29x4970, o29x6126, o29x5466,
   o29x6127, o29x5757, o29x5130, o29x5960] q29x4f4_part_0223 q29x4f4_part_0228 q29x4f4_part_0233
    q29x4f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0240 : Tree := (.leaf [o29x4940, o29x5466])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0241 : Tree := (.leaf [o29x4940,o29x5288])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0242 : Tree := (.leaf [o29x5651,o29x6056])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0243 : Tree := (.leaf [o29x5485,o29x5049])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0244 : Tree := (.split [o29x5411, o29x5722, o29x5623,
    o29x6126] q29x4f4_part_0240 q29x4f4_part_0241 q29x4f4_part_0242 q29x4f4_part_0243)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0245 : Tree := (.leaf [o29x5170,o29x5015])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0246 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0247 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0248 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0249 : Tree := (.split [o29x5485,o29x5411,o29x5098,o29x5288]
    q29x4f4_part_0245 q29x4f4_part_0246 q29x4f4_part_0247 q29x4f4_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0250 : Tree := (.leaf [o29x5411])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0251 : Tree := (.leaf [o29x5485,o29x5411])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0252 : Tree := (.leaf [o29x5697])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0253 : Tree := (.leaf [o29x5485])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0254 : Tree := (.split
    [o29x5722,o29x5333,o29x5623,o29x5651,o29x5692,o29x6126,o29x5957] q29x4f4_part_0250
    q29x4f4_part_0251 q29x4f4_part_0252 q29x4f4_part_0253)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0256 : Tree := (.leaf [o29x5638])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0257 : Tree := (.leaf [o29x5638])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0258 : Tree := (.leaf [o29x5638])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0259 : Tree := (.split [o29x5632,o29x5485,o29x5692,o29x6128]
    q29x4f4_part_0255 q29x4f4_part_0256 q29x4f4_part_0257 q29x4f4_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0260 : Tree := (.split [o29x5479, o29x5005, o29x5686,
    o29x5329, o29x5809, o29x5628, o29x5600, o29x5136,
   o29x4944, o29x5617, o29x5591, o29x5747, o29x5286, o29x5179, o29x5549, o29x5805, o29x5977,
   o29x5054, o29x6022, o29x5095, o29x5557, o29x5164, o29x5952, o29x5432, o29x5761, o29x6127,
   o29x5986, o29x6063, o29x5757, o29x5437, o29x5130, o29x5668, o29x5960, o29x5538] q29x4f4_part_0244
    q29x4f4_part_0249 q29x4f4_part_0254 q29x4f4_part_0259)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0261 : Tree := (.leaf [o29x5779, o29x5095])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0262 : Tree := (.leaf [o29x5005,o29x5747,o29x5095])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0263 : Tree := (.leaf [o29x5544,o29x5779,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0264 : Tree := (.leaf [o29x5747,o29x5744,o29x5960])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0265 : Tree := (.split [o29x5223, o29x5329, o29x5778,
    o29x5592, o29x5054, o29x5031, o29x5091, o29x5466, o29x6129,
   o29x5757, o29x6109] q29x4f4_part_0261 q29x4f4_part_0262 q29x4f4_part_0263 q29x4f4_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0266 : Tree := (.leaf [o29x5005, o29x5091])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0267 : Tree := (.leaf [o29x5005,o29x5548])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0268 : Tree := (.leaf [o29x5548])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0269 : Tree := (.leaf [o29x5548])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0270 : Tree := (.split [o29x5223, o29x5329, o29x5747,
    o29x5286, o29x5054, o29x5095, o29x5557, o29x5164,
   o29x5432, o29x5757, o29x5668] q29x4f4_part_0266 q29x4f4_part_0267 q29x4f4_part_0268
    q29x4f4_part_0269)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0271 : Tree := (.leaf [o29x5223, o29x5543, o29x5544,
   o29x5779, o29x5054, o29x5966, o29x5466, o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0272 : Tree := (.leaf
    [o29x5223,o29x5329,o29x5747,o29x5054,o29x5466,o29x5757])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0273 : Tree := (.leaf [o29x5779,o29x5797,o29x6105,o29x5796])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0274 : Tree := (.leaf
    [o29x5223,o29x5747,o29x5286,o29x5291,o29x5757])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0275 : Tree := (.split [o29x5427, o29x5748, o29x5778,
    o29x5592, o29x5548, o29x5020, o29x5670, o29x5499,
   o29x6129, o29x6101, o29x6085, o29x5744, o29x6130] q29x4f4_part_0271 q29x4f4_part_0272
    q29x4f4_part_0273 q29x4f4_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0276 : Tree := (.leaf [o29x5744, o29x6109])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0278 : Tree := (.leaf [o29x5499,o29x5744])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0279 : Tree := (.leaf [o29x5744])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0280 : Tree := (.split [o29x5223, o29x5329, o29x5747,
    o29x5286, o29x5592, o29x5548, o29x5054, o29x5757,
   o29x5668, o29x5754] q29x4f4_part_0276 q29x4f4_part_0277 q29x4f4_part_0278 q29x4f4_part_0279)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0281 : Tree := (.split [o29x5479, o29x5483, o29x5628,
    o29x5600, o29x5722, o29x5096, o29x5623, o29x5687,
   o29x5688, o29x5689, o29x5691, o29x5637, o29x5726, o29x5650, o29x5651, o29x5145, o29x5027,
   o29x5692, o29x5730, o29x5733, o29x5694, o29x5695, o29x5696, o29x5596, o29x5698, o29x6016,
   o29x5508, o29x5566, o29x5736, o29x5737, o29x5756, o29x5739, o29x5740, o29x5062, o29x5624,
   o29x5742, o29x5753, o29x5758, o29x5437, o29x5746, o29x5537, o29x6090, o29x5538] q29x4f4_part_0265
    q29x4f4_part_0270 q29x4f4_part_0275 q29x4f4_part_0280)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0282 : Tree := (.leaf [o29x5108, o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0283 : Tree := (.leaf [o29x5316,o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0284 : Tree := (.leaf [o29x5592,o29x5756,o29x5537])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0285 : Tree := (.leaf [o29x5737,o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0286 : Tree := (.split [o29x5223, o29x5432] q29x4f4_part_0282
    q29x4f4_part_0283 q29x4f4_part_0284 q29x4f4_part_0285)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0287 : Tree := (.leaf [o29x5316])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0288 : Tree := (.leaf [o29x5316])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0289 : Tree := (.leaf [o29x5608])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0290 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0291 : Tree := (.split
    [o29x5632,o29x5223,o29x5412,o29x5638,o29x5756] q29x4f4_part_0287 q29x4f4_part_0288
    q29x4f4_part_0289 q29x4f4_part_0290)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0292 : Tree := (.leaf [o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0293 : Tree := (.leaf [o29x5638,o29x5721])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0294 : Tree := (.leaf [o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0295 : Tree := (.leaf [o29x5638,o29x5721])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0296 : Tree := (.split [o29x5223,o29x5608,o29x5592,o29x5737]
    q29x4f4_part_0292 q29x4f4_part_0293 q29x4f4_part_0294 q29x4f4_part_0295)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0297 : Tree := (.leaf [o29x5223,o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0298 : Tree := (.leaf [o29x5294,o29x5223])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0299 : Tree := (.leaf [o29x5294,o29x5223])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0300 : Tree := (.leaf [o29x5294,o29x5592])
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0301 : Tree := (.split
    [o29x5632,o29x5759,o29x5608,o29x5638,o29x5696,o29x5721] q29x4f4_part_0297 q29x4f4_part_0298
    q29x4f4_part_0299 q29x4f4_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0302 : Tree := (.split [o29x5080, o29x5686, o29x5329,
    o29x5485, o29x5628, o29x5600, o29x5136, o29x5333,
   o29x5623, o29x5446, o29x5688, o29x6015, o29x5747, o29x5689, o29x5286, o29x5602, o29x5548,
   o29x5637, o29x5549, o29x5650, o29x5054, o29x5651, o29x5164, o29x5692, o29x5560, o29x5730,
   o29x5694, o29x5695, o29x5739, o29x5740, o29x5757, o29x5437, o29x5668, o29x5746] q29x4f4_part_0286
    q29x4f4_part_0291 q29x4f4_part_0296 q29x4f4_part_0301)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0303 : Tree := (.split [o29x5622, o29x5072, o29x5949,
    o29x5486, o29x5009, o29x5589, o29x5648, o29x5869,
   o29x5144, o29x6122, o29x6099, o29x5804, o29x5649, o29x5210, o29x5225, o29x6111, o29x5551,
   o29x5024, o29x5749, o29x5439, o29x5662, o29x6121, o29x5750, o29x5055, o29x6083, o29x5728,
   o29x5475, o29x5993, o29x5751, o29x6110, o29x5729, o29x5864, o29x5453, o29x5430, o29x5731,
   o29x5732, o29x6024, o29x6120, o29x5470, o29x6060, o29x5741, o29x5954, o29x5743, o29x6077,
   o29x6051, o29x6123, o29x6124, o29x5625, o29x5219, o29x5224, o29x5444, o29x5745, o29x6125,
   o29x5755] q29x4f4_part_0239 q29x4f4_part_0260 q29x4f4_part_0281 q29x4f4_part_0302)
/-- Generated certificate helper. -/
noncomputable def q29x4f4_part_0304 : Tree := (.split [] q29x4f4_part_0084 q29x4f4_part_0145
    q29x4f4_part_0218 q29x4f4_part_0303)

/-- Generated certificate tree. -/
noncomputable def q29x4f4 : Tree := q29x4f4_part_0304
theorem okq29x4f4 : (covered 29 dirs29 (2, 1, 4) (0, 0, 1) (1, 1, 0) q29x4f4 |||
  (sunMask% [
      "9z49/4z16/4z41/8z108/1z108/88z50/880014002z36/a8z56/400000000028z50/14z57/4z21",
      "4/2z121/1z43/2z27/4z20/8z46/2802z38/a0000001z10/2z13/1000004z21/24301000001z22",
      "/218z11/301z14/80802z196/24z17/4804z45/91z24/4015022440000000002z20/az1775/100",
      "0448z16/4z50/8z138/8022z33/4000000022z30/1z40/14z20/2z18/2z17/4z334/8z118/4z46",
      "/88z45/2z21/88z12/808002z17/100148z11/2000000200000000018z18/4000400000100001z",
      "41/202z46/8z57/1004z60/4z156/2z1734/4z54/20000000008z26/800031z11/2z61/401004z",
      "25/1z83/15z57/2az34/14402001004010022z25/28z44/1z11/22z14/2z44/8z58/8z109/8z28",
      "/40az54/az18/1z88/404z14/4z12/800141z24/104z61/2080004z19/6z89/4z10/404z23/121",
      "4z14/802z44/428000088001z82/1z30/2001z73/808z14/8z1751/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
