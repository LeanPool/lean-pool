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


/-- Subdivision tree `q19x8f4` for the tripleq19x8face4 case. -/
noncomputable def q19x8f4_part_0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0001 : Tree := (.leaf [o19x5659, o19x5586,
   o19x5570, o19x5608])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0002 : Tree := (.leaf [o19x5603,o19x5586,o19x5609,o19x5153])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0003 : Tree := (.leaf [o19x5659,o19x5586,o19x5608])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0004 : Tree := (.leaf [o19x5659,o19x5586,o19x5608])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0005 : Tree := (.split [o19x5111, o19x5149, o19x5155,
    o19x5607, o19x5254, o19x5187] q19x8f4_part_0001 q19x8f4_part_0002 q19x8f4_part_0003
    q19x8f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0007 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0008 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0009 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0010 : Tree := (.split [o19x5659, o19x5687, o19x5688,
    o19x5586, o19x5412, o19x5607, o19x5254, o19x5371,
   o19x5844] q19x8f4_part_0006 q19x8f4_part_0007 q19x8f4_part_0008 q19x8f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0011 : Tree := (.leaf [o19x5111, o19x5586, o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0012 : Tree := (.leaf [o19x5111,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0013 : Tree := (.leaf [o19x5273,o19x5687,o19x5800])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0014 : Tree := (.leaf [o19x5273,o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0015 : Tree := (.split [o19x5659, o19x5149, o19x5689,
    o19x5412, o19x5607, o19x5254, o19x5706, o19x5608] q19x8f4_part_0011 q19x8f4_part_0012
    q19x8f4_part_0013 q19x8f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0016 : Tree := (.split [o19x5561, o19x5582, o19x5154,
    o19x5113, o19x5133, o19x5135, o19x5587, o19x5425, o19x5588,
    o19x5137, o19x5565, o19x5649, o19x5589, o19x5140, o19x5567, o19x5362, o19x5593, o19x5269,
    o19x5841, o19x5183, o19x5966, o19x5205, o19x5598, o19x5415, o19x5509, o19x5599, o19x5697,
    o19x5126, o19x5576, o19x5146, o19x5636, o19x5600, o19x5502, o19x5524, o19x5967]
    q19x8f4_part_0000 q19x8f4_part_0005 q19x8f4_part_0010 q19x8f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0017 : Tree := (.leaf [o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0019 : Tree := (.leaf [o19x5154,o19x5254,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0021 : Tree := (.split [o19x5111, o19x5582, o19x5603,
    o19x5190, o19x5587, o19x5425, o19x5150,
   o19x5153, o19x5126, o19x5146] q19x8f4_part_0017 q19x8f4_part_0018 q19x8f4_part_0019
    q19x8f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0022 : Tree := (.leaf [o19x5425, o19x5575])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0023 : Tree := (.leaf [o19x5656,o19x5645])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0024 : Tree := (.leaf [o19x5425,o19x5126])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0025 : Tree := (.leaf [o19x5656,o19x5645,o19x5425])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0026 : Tree := (.split [o19x5189, o19x5582, o19x5603,
    o19x5190, o19x5150, o19x5117, o19x5153, o19x5146,
   o19x5197] q19x8f4_part_0022 q19x8f4_part_0023 q19x8f4_part_0024 q19x8f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0027 : Tree := (.leaf [o19x5659, o19x5154, o19x5150,
   o19x5126, o19x5576, o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0028 : Tree := (.leaf
    [o19x5603,o19x5190,o19x5150,o19x5117,o19x5126,o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0029 : Tree := (.leaf
    [o19x5659,o19x5154,o19x5511,o19x5576,o19x5678])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0030 : Tree := (.leaf [o19x5659,o19x5154,o19x5603,o19x5150])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0031 : Tree := (.split [o19x5582, o19x5425, o19x5254,
    o19x5146, o19x5197] q19x8f4_part_0027 q19x8f4_part_0028 q19x8f4_part_0029 q19x8f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0032 : Tree := (.leaf [o19x5582, o19x5153, o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0033 : Tree := (.leaf [o19x5645,o19x5648,o19x5153,o19x5482])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0034 : Tree := (.leaf [o19x5589,o19x5648,o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0035 : Tree := (.leaf [o19x5645,o19x5648,o19x5153,o19x5482])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0036 : Tree := (.split [o19x5189, o19x5656, o19x5603,
    o19x5190, o19x5425, o19x5150, o19x5788, o19x5640] q19x8f4_part_0032 q19x8f4_part_0033
    q19x8f4_part_0034 q19x8f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0037 : Tree := (.split [o19x5561, o19x5622, o19x5113,
    o19x5562, o19x5133, o19x5149, o19x5135, o19x5588,
   o19x5609, o19x5137, o19x5565, o19x5191, o19x5566, o19x5140, o19x5567, o19x5595, o19x5224,
   o19x5155, o19x5269, o19x5569, o19x5966, o19x5571, o19x5205, o19x5509, o19x5144, o19x5636,
   o19x5923] q19x8f4_part_0021 q19x8f4_part_0026 q19x8f4_part_0031 q19x8f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0042 : Tree := (.split [o19x5133, o19x5800, o19x5589,
    o19x5122, o19x5509, o19x5636] q19x8f4_part_0038 q19x8f4_part_0039 q19x8f4_part_0040
    q19x8f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0043 : Tree := (.leaf [o19x5800])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0045 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0046 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0047 : Tree := (.split
    [o19x5133,o19x5589,o19x5505,o19x5509,o19x5636] q19x8f4_part_0043 q19x8f4_part_0044
    q19x8f4_part_0045 q19x8f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0048 : Tree := (.leaf
    [o19x5281,o19x5800,o19x5589,o19x5158,o19x5696,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0049 : Tree := (.leaf [o19x5133])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0050 : Tree := (.leaf [o19x5133])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0051 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0052 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0053 : Tree := (.split
    [o19x5281,o19x5505,o19x5696,o19x5509,o19x5893,o19x5700] q19x8f4_part_0049 q19x8f4_part_0050
    q19x8f4_part_0051 q19x8f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0054 : Tree := (.split [o19x5864, o19x5561, o19x5273,
    o19x5659, o19x5154, o19x5687, o19x5264, o19x5135,
   o19x5115, o19x5587, o19x5425, o19x5588, o19x5137, o19x5593, o19x5412, o19x5665, o19x5269,
   o19x5254, o19x5598, o19x5968, o19x5697, o19x5428, o19x5706, o19x5418, o19x5502] q19x8f4_part_0042
    q19x8f4_part_0047 q19x8f4_part_0048 q19x8f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0055 : Tree := (.leaf [o19x5582, o19x5562, o19x5587,
    o19x5608])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0056 : Tree := (.leaf [o19x5281,o19x5562,o19x5903,o19x5571])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0057 : Tree := (.leaf [o19x5864,o19x5687,o19x5281,o19x5587])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0058 : Tree := (.leaf [o19x5281,o19x5737,o19x5566,o19x5903])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0059 : Tree := (.split [o19x5561, o19x5659, o19x5154,
    o19x5133, o19x5609, o19x5137,
   o19x5589, o19x5689, o19x5269, o19x5183, o19x5205, o19x5254, o19x5511, o19x5599, o19x5697,
   o19x5146, o19x5678] q19x8f4_part_0055 q19x8f4_part_0056 q19x8f4_part_0057 q19x8f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0060 : Tree := (.leaf [o19x5659, o19x5562, o19x5149,
   o19x5589, o19x5569, o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0061 : Tree := (.leaf
    [o19x5189,o19x5645,o19x5562,o19x5149,o19x5190,o19x5569])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0062 : Tree := (.leaf
    [o19x5659,o19x5154,o19x5737,o19x5308,o19x5589,o19x5689,o19x5511])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0063 : Tree := (.leaf [o19x5189,o19x5645,o19x5737,o19x5308])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0064 : Tree := (.split [o19x5656, o19x5561, o19x5281,
    o19x5133, o19x5609, o19x5137, o19x5565, o19x5648,
   o19x5566, o19x5903, o19x5269, o19x5205, o19x5144] q19x8f4_part_0060 q19x8f4_part_0061
    q19x8f4_part_0062 q19x8f4_part_0063)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0065 : Tree := (.leaf [o19x5714, o19x5864, o19x5561,
    o19x5659, o19x5154, o19x5687, o19x5688, o19x5660,
   o19x5269, o19x5254])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0066 : Tree := (.leaf [o19x5561, o19x5659])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0067 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0068 : Tree := (.leaf [o19x5561,o19x5659])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0069 : Tree := (.leaf [o19x5696,o19x5734,o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0070 : Tree := (.split [o19x5714, o19x5263, o19x5315,
    o19x5688, o19x5660, o19x5316, o19x5205, o19x5254,
   o19x5392] q19x8f4_part_0066 q19x8f4_part_0067 q19x8f4_part_0068 q19x8f4_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0071 : Tree := (.split [o19x5622, o19x5113, o19x5135,
    o19x5425, o19x5588, o19x5969, o19x5795, o19x5302,
   o19x5788, o19x5512, o19x5412, o19x5665, o19x5595, o19x5505, o19x5224, o19x5155, o19x5721,
   o19x5966, o19x5509, o19x5891, o19x5636, o19x5197, o19x5748, o19x5868, o19x5970, o19x5632,
   o19x5633, o19x5506] q19x8f4_part_0059 q19x8f4_part_0064 q19x8f4_part_0065 q19x8f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0072 : Tree := (.split [o19x5209, o19x5132, o19x5156,
    o19x5605, o19x5584, o19x5563, o19x5585,
    o19x5114, o19x5229, o19x5116, o19x5828, o19x5590, o19x5221, o19x5733, o19x5427, o19x5719,
    o19x5606, o19x5854, o19x5413, o19x5568, o19x5597, o19x5124, o19x5521, o19x5125, o19x5382,
    o19x5463, o19x5747, o19x5235, o19x5500, o19x5602, o19x5199, o19x5396, o19x5965]
    q19x8f4_part_0016 q19x8f4_part_0037 q19x8f4_part_0054 q19x8f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0073 : Tree := (.leaf [o19x5132, o19x5156])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0074 : Tree := (.leaf [o19x5648,o19x5635])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0075 : Tree := (.leaf [o19x5132,o19x5156,o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0076 : Tree := (.leaf [o19x5648,o19x5635])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0077 : Tree := (.split [o19x5203, o19x5561, o19x5133,
    o19x5588, o19x5565, o19x5566, o19x5568, o19x5972, o19x5642] q19x8f4_part_0073 q19x8f4_part_0074
    q19x8f4_part_0075 q19x8f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0079 : Tree := (.leaf [o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0081 : Tree := (.leaf [o19x5657,o19x5215,o19x5818])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0082 : Tree := (.split [o19x5620, o19x5203, o19x5133,
    o19x5565, o19x5456, o19x5648, o19x5566, o19x5972,
   o19x5642, o19x5635] q19x8f4_part_0078 q19x8f4_part_0079 q19x8f4_part_0080 q19x8f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0083 : Tree := (.leaf [o19x5132, o19x5425, o19x5569,
    o19x5972])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0084 : Tree := (.leaf [o19x5203,o19x5972,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0085 : Tree := (.leaf [o19x5132,o19x5425,o19x5569,o19x5972])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0086 : Tree := (.leaf [o19x5219,o19x5425,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0087 : Tree := (.split [o19x5561, o19x5156, o19x5133,
    o19x5565, o19x5648, o19x5566, o19x5606, o19x5269] q19x8f4_part_0083 q19x8f4_part_0084
    q19x8f4_part_0085 q19x8f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0088 : Tree := (.leaf [o19x5133, o19x5588, o19x5565,
   o19x5566, o19x5201, o19x5635])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0089 : Tree := (.leaf
    [o19x5238,o19x5657,o19x5566,o19x5215,o19x5201,o19x5635])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0090 : Tree := (.leaf [o19x5238,o19x5657,o19x5133,o19x5566])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0091 : Tree := (.leaf
    [o19x5238,o19x5657,o19x5296,o19x5817,o19x5201])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0092 : Tree := (.split [o19x5203, o19x5648, o19x5568,
    o19x5818, o19x5642] q19x8f4_part_0088 q19x8f4_part_0089 q19x8f4_part_0090 q19x8f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0093 : Tree := (.split [o19x5209,
   o19x5189, o19x5605, o19x5603, o19x5562, o19x5149, o19x5563, o19x5190, o19x5564, o19x5609,
   o19x5137, o19x5150, o19x5117, o19x5140, o19x5567, o19x5595, o19x5224, o19x5155, o19x5509,
   o19x5630, o19x5482, o19x5636, o19x5196, o19x5640, o19x5602, o19x5641, o19x5923] q19x8f4_part_0077
    q19x8f4_part_0082 q19x8f4_part_0087 q19x8f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0094 : Tree := (.leaf [o19x5133,
   o19x5213, o19x5140, o19x5972])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0095 : Tree := (.leaf [o19x5238,o19x5213,o19x5658,o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0096 : Tree := (.leaf [o19x5238,o19x5213,o19x5658])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0097 : Tree := (.leaf [o19x5238,o19x5213,o19x5658])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0098 : Tree := (.split [o19x5620, o19x5562, o19x5212,
    o19x5293, o19x5636, o19x5818, o19x5634] q19x8f4_part_0094 q19x8f4_part_0095 q19x8f4_part_0096
    q19x8f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0099 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0100 : Tree := (.leaf [o19x5620,
   o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0101 : Tree := (.leaf [o19x5620,o19x5213,o19x5305])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0102 : Tree := (.leaf [o19x5824,o19x5305])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0103 : Tree := (.leaf [o19x5824,o19x5264,o19x5774])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0104 : Tree := (.split [o19x5238, o19x5562, o19x5900,
    o19x5212, o19x5499, o19x5658, o19x5818] q19x8f4_part_0100 q19x8f4_part_0101 q19x8f4_part_0102
    q19x8f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0105 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0106 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0107 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0108 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0109 : Tree := (.split [o19x5687, o19x5264, o19x5238,
    o19x5213, o19x5900, o19x5212, o19x5907, o19x5818,
   o19x5918] q19x8f4_part_0105 q19x8f4_part_0106 q19x8f4_part_0107 q19x8f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0110 : Tree := (.split [o19x5189, o19x5203, o19x5605,
    o19x5657, o19x5603, o19x5563, o19x5190, o19x5462,
   o19x5219, o19x5609, o19x5137, o19x5456, o19x5648, o19x5117, o19x5567, o19x5398, o19x5901,
   o19x5155, o19x5215, o19x5736, o19x5646, o19x5515, o19x5973, o19x5630, o19x5640, o19x5460,
   o19x5500, o19x5641, o19x5507, o19x5923, o19x5912, o19x5642, o19x5201, o19x5635] q19x8f4_part_0098
    q19x8f4_part_0099 q19x8f4_part_0104 q19x8f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0111 : Tree := (.leaf [o19x5561,
   o19x5132, o19x5562, o19x5149, o19x5565, o19x5269, o19x5196])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0112 : Tree := (.leaf
    [o19x5238,o19x5562,o19x5149,o19x5219,o19x5196,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0113 : Tree := (.leaf [o19x5561,o19x5132,o19x5737,o19x5308])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0114 : Tree := (.leaf
    [o19x5238,o19x5657,o19x5737,o19x5219,o19x5308,o19x5399,o19x5817])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0115 : Tree := (.split [o19x5189, o19x5156, o19x5603,
    o19x5660, o19x5190, o19x5425,
   o19x5150, o19x5140, o19x5567, o19x5413, o19x5640, o19x5602, o19x5641] q19x8f4_part_0111
    q19x8f4_part_0112 q19x8f4_part_0113 q19x8f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0116 : Tree := (.leaf [o19x5660, o19x5149, o19x5413,
    o19x5482])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0117 : Tree := (.leaf [o19x5203,o19x5149,o19x5456,o19x5658])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0118 : Tree := (.leaf [o19x5660,o19x5150,o19x5308,o19x5413])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0119 : Tree := (.leaf [o19x5218,o19x5264,o19x5660,o19x5456])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0120 : Tree := (.split [o19x5189, o19x5238, o19x5657,
    o19x5603, o19x5219, o19x5140, o19x5567, o19x5399,
   o19x5296, o19x5332, o19x5646, o19x5515, o19x5640, o19x5817, o19x5818, o19x5641, o19x5507]
    q19x8f4_part_0116 q19x8f4_part_0117 q19x8f4_part_0118 q19x8f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0121 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0122 : Tree := (.leaf [o19x5189,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0123 : Tree := (.leaf [o19x5721,o19x5696,o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0124 : Tree := (.leaf [o19x5189,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0125 : Tree := (.split [o19x5714, o19x5263, o19x5315,
    o19x5688, o19x5281, o19x5804, o19x5602, o19x5748,
   o19x5818] q19x8f4_part_0121 q19x8f4_part_0122 q19x8f4_part_0123 q19x8f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0126 : Tree := (.leaf [o19x5218, o19x5263, o19x5189,
    o19x5687, o19x5264, o19x5238, o19x5657, o19x5281,
   o19x5640, o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0127 : Tree := (.split [o19x5209, o19x5605, o19x5563,
    o19x5116, o19x5274, o19x5828, o19x5648, o19x5117,
   o19x5900, o19x5719, o19x5284, o19x5665, o19x5595, o19x5505, o19x5224, o19x5155, o19x5568,
   o19x5316, o19x5410, o19x5974, o19x5124, o19x5405, o19x5125, o19x5463, o19x5636, o19x5734,
   o19x5923, o19x5517] q19x8f4_part_0115 q19x8f4_part_0120 q19x8f4_part_0125 q19x8f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0129 : Tree := (.leaf [o19x5774])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0130 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0131 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0132 : Tree := (.split [o19x5603, o19x5219, o19x5665,
    o19x5155, o19x5923] q19x8f4_part_0128 q19x8f4_part_0129 q19x8f4_part_0130 q19x8f4_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0137 : Tree := (.split
    [o19x5603,o19x5219,o19x5774,o19x5155,o19x5215,o19x5907] q19x8f4_part_0133 q19x8f4_part_0134
    q19x8f4_part_0135 q19x8f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0138 : Tree := (.leaf [o19x5603])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0139 : Tree := (.leaf [o19x5603])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0140 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0141 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0142 : Tree := (.split
    [o19x5660,o19x5665,o19x5155,o19x5481,o19x5454] q19x8f4_part_0138 q19x8f4_part_0139
    q19x8f4_part_0140 q19x8f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0143 : Tree := (.leaf
    [o19x5660,o19x5219,o19x5774,o19x5650,o19x5215,o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0144 : Tree := (.split [o19x5218, o19x5824, o19x5189,
    o19x5687, o19x5264, o19x5238, o19x5657, o19x5563,
   o19x5623, o19x5456, o19x5648, o19x5117, o19x5567, o19x5900, o19x5398, o19x5505, o19x5499,
   o19x5975, o19x5736, o19x5646, o19x5640, o19x5500, o19x5818, o19x5507, o19x5832] q19x8f4_part_0132
    q19x8f4_part_0137 q19x8f4_part_0142 q19x8f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0145 : Tree := (.split [o19x5656, o19x5645, o19x5622,
    o19x5113, o19x5134, o19x5157, o19x5135, o19x5234,
   o19x5624, o19x5969, o19x5613, o19x5302, o19x5788, o19x5591, o19x5512, o19x5401, o19x5594,
   o19x5152, o19x5903, o19x5270, o19x5597, o19x5966, o19x5205, o19x5598, o19x5572, o19x5698,
   o19x5971, o19x5197, o19x5235, o19x5924, o19x5632, o19x5633, o19x5647] q19x8f4_part_0093
    q19x8f4_part_0110 q19x8f4_part_0127 q19x8f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0146 : Tree := (.leaf [o19x5800, o19x5839, o19x5600,
    o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0147 : Tree := (.leaf [o19x5135,o19x5600,o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0148 : Tree := (.leaf
    [o19x5839,o19x5674,o19x5890,o19x5600,o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0149 : Tree := (.leaf [o19x5839,o19x5497,o19x5674,o19x5748])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0150 : Tree := (.split [o19x5587, o19x5141, o19x5854,
    o19x5249, o19x5142, o19x5269, o19x5568, o19x5885, o19x5705,
   o19x5124, o19x5853, o19x5418] q19x8f4_part_0146 q19x8f4_part_0147 q19x8f4_part_0148
    q19x8f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0151 : Tree := (.leaf [o19x5135, o19x5587, o19x5229,
    o19x5588, o19x5116,
   o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0152 : Tree := (.leaf [o19x5714,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0153 : Tree := (.leaf [o19x5587,o19x5249,o19x5674])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0154 : Tree := (.leaf [o19x5714,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0155 : Tree := (.split [o19x5828, o19x5141, o19x5854,
    o19x5142, o19x5269, o19x5568, o19x5497, o19x5124,
   o19x5853, o19x5500, o19x5748] q19x8f4_part_0151 q19x8f4_part_0152 q19x8f4_part_0153
    q19x8f4_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0156 : Tree := (.leaf [o19x5141, o19x5854])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0157 : Tree := (.leaf [o19x5141,o19x5854,o19x5497,o19x5707])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0159 : Tree := (.leaf [o19x5625,o19x5142,o19x5707])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0160 : Tree := (.split [o19x5265, o19x5249, o19x5269,
    o19x5885, o19x5705, o19x5674, o19x5418, o19x5748] q19x8f4_part_0156 q19x8f4_part_0157
    q19x8f4_part_0158 q19x8f4_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0161 : Tree := (.leaf [o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0162 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0164 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0165 : Tree := (.split [o19x5265, o19x5828, o19x5625,
    o19x5249, o19x5142, o19x5269, o19x5497, o19x5674,
   o19x5418, o19x5748, o19x5707] q19x8f4_part_0161 q19x8f4_part_0162 q19x8f4_part_0163
    q19x8f4_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0166 : Tree := (.split [o19x5561, o19x5154, o19x5281,
    o19x5584, o19x5425, o19x5309, o19x5362,
   o19x5689, o19x5593, o19x5412, o19x5851, o19x5275, o19x5413, o19x5176, o19x5607, o19x5369,
   o19x5598, o19x5574, o19x5521, o19x5276, o19x5428, o19x5700, o19x5706, o19x5849] q19x8f4_part_0150
    q19x8f4_part_0155 q19x8f4_part_0160 q19x8f4_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0167 : Tree := (.leaf [o19x5561, o19x5651, o19x5595,
    o19x5505, o19x5224, o19x5700,
   o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0168 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0169 : Tree := (.leaf [o19x5563,o19x5721,o19x5205,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0170 : Tree := (.leaf [o19x5651,o19x5721,o19x5294,o19x5875])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0171 : Tree := (.leaf [o19x5205,o19x5356,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0172 : Tree := (.split
    [o19x5157,o19x5135,o19x5425,o19x5595,o19x5505,o19x5224,o19x5217] q19x8f4_part_0168
    q19x8f4_part_0169 q19x8f4_part_0170 q19x8f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0173 : Tree := (.leaf [o19x5561, o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0174 : Tree := (.leaf [o19x5561,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0175 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0176 : Tree := (.leaf [o19x5505,o19x5418])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0177 : Tree := (.split [o19x5425, o19x5309, o19x5593,
    o19x5249, o19x5269, o19x5694, o19x5598, o19x5294,
   o19x5976] q19x8f4_part_0173 q19x8f4_part_0174 q19x8f4_part_0175 q19x8f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0178 : Tree := (.leaf [o19x5595, o19x5700])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0179 : Tree := (.leaf [o19x5595])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0180 : Tree := (.leaf [o19x5269,o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0181 : Tree := (.leaf [o19x5595])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0182 : Tree := (.split [o19x5505, o19x5224, o19x5804,
    o19x5356, o19x5294, o19x5812, o19x5977, o19x5849] q19x8f4_part_0178 q19x8f4_part_0179
    q19x8f4_part_0180 q19x8f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0183 : Tree := (.split [o19x5714, o19x5113, o19x5281,
    o19x5584, o19x5625, o19x5413, o19x5627, o19x5568,
   o19x5197, o19x5748] q19x8f4_part_0167 q19x8f4_part_0172 q19x8f4_part_0177 q19x8f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0184 : Tree := (.leaf [o19x5596, o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0185 : Tree := (.leaf [o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0186 : Tree := (.leaf
    [o19x5239,o19x5703,o19x5596,o19x5311,o19x5259,o19x5260])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0187 : Tree := (.leaf
    [o19x5239,o19x5596,o19x5311,o19x5259,o19x5260])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0188 : Tree := (.split [o19x5561, o19x5281, o19x5413,
    o19x5885,
   o19x5705, o19x5521, o19x5276, o19x5707] q19x8f4_part_0184 q19x8f4_part_0185 q19x8f4_part_0186
    q19x8f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0193 : Tree := (.split
    [o19x5714,o19x5561,o19x5281,o19x5413,o19x5707] q19x8f4_part_0189 q19x8f4_part_0190
    q19x8f4_part_0191 q19x8f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0194 : Tree := (.leaf [o19x5413, o19x5596])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0195 : Tree := (.leaf [o19x5472,o19x5413])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0196 : Tree := (.leaf [o19x5413,o19x5596])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0197 : Tree := (.leaf [o19x5246,o19x5703,o19x5713])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0198 : Tree := (.split [o19x5239, o19x5561, o19x5704,
    o19x5885, o19x5311, o19x5705, o19x5259, o19x5276,
   o19x5676, o19x5260, o19x5707] q19x8f4_part_0194 q19x8f4_part_0195 q19x8f4_part_0196
    q19x8f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0199 : Tree := (.leaf [o19x5561,o19x5413])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0200 : Tree := (.leaf [o19x5113])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0201 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0202 : Tree := (.leaf [o19x5113])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0203 : Tree := (.split [o19x5714,o19x5281,o19x5294,o19x5707]
    q19x8f4_part_0199 q19x8f4_part_0200 q19x8f4_part_0201 q19x8f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0204 : Tree := (.split [o19x5154, o19x5584, o19x5265,
    o19x5425, o19x5309, o19x5689, o19x5266, o19x5691,
   o19x5593, o19x5663, o19x5412, o19x5249, o19x5250, o19x5269, o19x5978, o19x5607, o19x5369,
   o19x5454, o19x5694, o19x5695, o19x5672, o19x5391, o19x5674, o19x5675, o19x5428, o19x5700,
   o19x5706, o19x5679, o19x5418, o19x5748] q19x8f4_part_0188 q19x8f4_part_0193 q19x8f4_part_0198
    q19x8f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0205 : Tree := (.leaf [o19x5265, o19x5593, o19x5625,
    o19x5875])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0206 : Tree := (.leaf [o19x5593,o19x5625,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0207 : Tree := (.leaf [o19x5265,o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0208 : Tree := (.leaf [o19x5625])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0209 : Tree := (.split [o19x5425] q19x8f4_part_0205
    q19x8f4_part_0206 q19x8f4_part_0207 q19x8f4_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0213 : Tree := (.leaf [o19x5744])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0214 : Tree := (.split [o19x5625,o19x5505,o19x5197]
    q19x8f4_part_0210 q19x8f4_part_0211 q19x8f4_part_0212 q19x8f4_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0215 : Tree := (.leaf [o19x5265,o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0217 : Tree := (.leaf [o19x5265,o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0218 : Tree := (.leaf [o19x5241,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0219 : Tree := (.split [o19x5425] q19x8f4_part_0215
    q19x8f4_part_0216 q19x8f4_part_0217 q19x8f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0221 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0223 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0224 : Tree := (.split [o19x5425,o19x5744,o19x5505]
    q19x8f4_part_0220 q19x8f4_part_0221 q19x8f4_part_0222 q19x8f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0225 : Tree := (.split [o19x5714, o19x5113, o19x5281,
    o19x5662, o19x5663, o19x5666, o19x5269, o19x5804,
   o19x5736, o19x5695, o19x5294, o19x5977, o19x5418, o19x5748, o19x5707, o19x5976] q19x8f4_part_0209
    q19x8f4_part_0214 q19x8f4_part_0219 q19x8f4_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0226 : Tree := (.split [o19x5263, o19x5209, o19x5273,
    o19x5659, o19x5687, o19x5605, o19x5688, o19x5660,
   o19x5243, o19x5427, o19x5665, o19x5667, o19x5722, o19x5270, o19x5451, o19x5316, o19x5175,
   o19x5254, o19x5449, o19x5696, o19x5712, o19x5509, o19x5697, o19x5698, o19x5973, o19x5464,
   o19x5891, o19x5855, o19x5893, o19x5636, o19x5747, o19x5417, o19x5392, o19x5602, o19x5502,
   o19x5519] q19x8f4_part_0166 q19x8f4_part_0183 q19x8f4_part_0204 q19x8f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0227 : Tree := (.leaf [o19x5135, o19x5722, o19x5597,
    o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0228 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0229 : Tree := (.leaf [o19x5722,o19x5602,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0230 : Tree := (.leaf [o19x5160,o19x5722,o19x5495,o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0231 : Tree := (.split [o19x5584, o19x5563, o19x5648,
    o19x5665, o19x5667,
   o19x5595, o19x5224] q19x8f4_part_0227 q19x8f4_part_0228 q19x8f4_part_0229 q19x8f4_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0232 : Tree := (.leaf
    [o19x5189,o19x5665,o19x5595,o19x5224,o19x5481,o19x5356])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0233 : Tree := (.leaf [o19x5224])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0234 : Tree := (.leaf [o19x5224,o19x5481])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0235 : Tree := (.leaf [o19x5224])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0236 : Tree := (.leaf [o19x5481,o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0237 : Tree := (.split
    [o19x5665,o19x5595,o19x5722,o19x5253,o19x5331,o19x5356,o19x5849] q19x8f4_part_0233
    q19x8f4_part_0234 q19x8f4_part_0235 q19x8f4_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0238 : Tree := (.leaf [o19x5189, o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0239 : Tree := (.leaf [o19x5189,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0240 : Tree := (.leaf [o19x5665,o19x5646])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0241 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0242 : Tree := (.split [o19x5768, o19x5648, o19x5398,
    o19x5722, o19x5481, o19x5495, o19x5980, o19x5326] q19x8f4_part_0238 q19x8f4_part_0239
    q19x8f4_part_0240 q19x8f4_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0243 : Tree := (.split [o19x5263, o19x5605, o19x5660,
    o19x5157, o19x5118, o19x5903, o19x5120,
   o19x5568, o19x5316, o19x5449] q19x8f4_part_0231 q19x8f4_part_0232 q19x8f4_part_0237
    q19x8f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0244 : Tree := (.leaf [o19x5263, o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0245 : Tree := (.leaf
    [o19x5563,o19x5456,o19x5117,o19x5969,o19x5613,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0246 : Tree := (.leaf [o19x5263,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0247 : Tree := (.leaf [o19x5456,o19x5919,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0248 : Tree := (.split [o19x5302,
   o19x5959, o19x5152, o19x5981, o19x5316, o19x5598, o19x5886, o19x5640, o19x5197, o19x5633,
   o19x5129] q19x8f4_part_0244 q19x8f4_part_0245 q19x8f4_part_0246 q19x8f4_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0249 : Tree := (.leaf [o19x5563, o19x5215, o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0250 : Tree := (.leaf [o19x5774,o19x5211,o19x5215,o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0251 : Tree := (.leaf [o19x5211,o19x5316,o19x5886,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0252 : Tree := (.leaf
    [o19x5211,o19x5215,o19x5170,o19x5526,o19x5956])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0253 : Tree := (.split [o19x5456, o19x5959, o19x5152,
    o19x5981, o19x5919, o19x5646, o19x5640, o19x5197,
   o19x5826, o19x5633, o19x5954, o19x5129] q19x8f4_part_0249 q19x8f4_part_0250 q19x8f4_part_0251
    q19x8f4_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0254 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0255 : Tree := (.leaf [o19x5197])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0256 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0257 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0258 : Tree := (.split [o19x5715, o19x5302, o19x5118,
    o19x5981, o19x5919, o19x5316, o19x5449, o19x5886,
   o19x5640, o19x5526] q19x8f4_part_0254 q19x8f4_part_0255 q19x8f4_part_0256 q19x8f4_part_0257)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0259 : Tree := (.leaf [o19x5959, o19x5152, o19x5449,
    o19x5886])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0260 : Tree := (.leaf [o19x5959,o19x5152])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0261 : Tree := (.leaf [o19x5118,o19x5981,o19x5449])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0263 : Tree := (.split [o19x5715, o19x5919, o19x5316,
    o19x5646, o19x5640, o19x5826, o19x5954, o19x5526] q19x8f4_part_0259 q19x8f4_part_0260
    q19x8f4_part_0261 q19x8f4_part_0262)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0264 : Tree := (.split [o19x5189, o19x5657, o19x5660,
    o19x5157, o19x5768, o19x5648, o19x5475, o19x5900,
   o19x5690, o19x5398, o19x5901, o19x5399, o19x5903, o19x5160, o19x5499, o19x5481, o19x5356,
   o19x5293, o19x5791, o19x5500, o19x5924, o19x5200, o19x5832, o19x5757] q19x8f4_part_0248
    q19x8f4_part_0253 q19x8f4_part_0258 q19x8f4_part_0263)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0267 : Tree := (.leaf [o19x5283])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0269 : Tree := (.split [o19x5118, o19x5665, o19x5568]
    q19x8f4_part_0265 q19x8f4_part_0266 q19x8f4_part_0267 q19x8f4_part_0268)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0270 : Tree := (.leaf [o19x5398,o19x5118,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0271 : Tree := (.leaf [o19x5715,o19x5398,o19x5118,o19x5495])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0272 : Tree := (.leaf [o19x5118])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0273 : Tree := (.leaf [o19x5715,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0274 : Tree := (.split [o19x5648] q19x8f4_part_0270
    q19x8f4_part_0271 q19x8f4_part_0272 q19x8f4_part_0273)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0275 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0277 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0278 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0279 : Tree := (.split [o19x5648,o19x5283,o19x5665]
    q19x8f4_part_0275 q19x8f4_part_0276 q19x8f4_part_0277 q19x8f4_part_0278)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0281 : Tree := (.leaf [o19x5715,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0282 : Tree := (.leaf [o19x5749,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0283 : Tree := (.leaf [o19x5715,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0284 : Tree := (.split [o19x5648] q19x8f4_part_0280
    q19x8f4_part_0281 q19x8f4_part_0282 q19x8f4_part_0283)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0285 : Tree := (.split [o19x5263, o19x5605, o19x5660,
    o19x5306, o19x5246, o19x5251, o19x5722, o19x5253,
   o19x5316, o19x5980, o19x5449, o19x5646, o19x5640, o19x5392, o19x5502, o19x5519] q19x8f4_part_0269
    q19x8f4_part_0274 q19x8f4_part_0279 q19x8f4_part_0284)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0286 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0287 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0288 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0289 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0290 : Tree := (.split [o19x5263, o19x5189, o19x5660,
    o19x5903,
   o19x5449] q19x8f4_part_0286 q19x8f4_part_0287 q19x8f4_part_0288 q19x8f4_part_0289)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0291 : Tree := (.leaf [o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0292 : Tree := (.leaf [o19x5474,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0293 : Tree := (.leaf
    [o19x5702,o19x5474,o19x5764,o19x5820,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0294 : Tree := (.leaf
    [o19x5702,o19x5248,o19x5474,o19x5764,o19x5820,o19x5765])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0295 : Tree := (.split [o19x5189, o19x5660, o19x5901,
    o19x5903, o19x5449, o19x5924, o19x5826, o19x5757] q19x8f4_part_0291 q19x8f4_part_0292
    q19x8f4_part_0293 q19x8f4_part_0294)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0296 : Tree := (.leaf [o19x5605])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0297 : Tree := (.leaf [o19x5189,o19x5903])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0298 : Tree := (.leaf [o19x5605])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0299 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0300 : Tree := (.split [o19x5263,o19x5660,o19x5722,o19x5449]
    q19x8f4_part_0296 q19x8f4_part_0297 q19x8f4_part_0298 q19x8f4_part_0299)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0301 : Tree := (.leaf [o19x5821, o19x5903])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0302 : Tree := (.leaf [o19x5903,o19x5474])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0303 : Tree := (.leaf [o19x5663,o19x5248,o19x5833])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0304 : Tree := (.leaf [o19x5903,o19x5474])
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0305 : Tree := (.split [o19x5189, o19x5702, o19x5901,
    o19x5449, o19x5198, o19x5764, o19x5826, o19x5394,
   o19x5820, o19x5765, o19x5757] q19x8f4_part_0301 q19x8f4_part_0302 q19x8f4_part_0303
    q19x8f4_part_0304)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0306 : Tree := (.split [o19x5657, o19x5715, o19x5157,
    o19x5768, o19x5648, o19x5900, o19x5398, o19x5245,
   o19x5246, o19x5399, o19x5829, o19x5815, o19x5919, o19x5499, o19x5481, o19x5816, o19x5316,
   o19x5646, o19x5293, o19x5791, o19x5893, o19x5640, o19x5527, o19x5519, o19x5326, o19x5684,
   o19x5388, o19x5832, o19x5526, o19x5262] q19x8f4_part_0290 q19x8f4_part_0295 q19x8f4_part_0300
    q19x8f4_part_0305)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0307 : Tree := (.split [o19x5714, o19x5824, o19x5622,
    o19x5113, o19x5687, o19x5264, o19x5238, o19x5281,
   o19x5591, o19x5720, o19x5505, o19x5217, o19x5155, o19x5270, o19x5825, o19x5804, o19x5174,
   o19x5454, o19x5205, o19x5736, o19x5695, o19x5957, o19x5294, o19x5747, o19x5314, o19x5748,
   o19x5707, o19x5979, o19x5818, o19x5524, o19x5507, o19x5396, o19x5508, o19x5923, o19x5834,
   o19x5517] q19x8f4_part_0243 q19x8f4_part_0264 q19x8f4_part_0285 q19x8f4_part_0306)
/-- Generated certificate helper. -/
noncomputable def q19x8f4_part_0308 : Tree := (.split [] q19x8f4_part_0072 q19x8f4_part_0145
    q19x8f4_part_0226 q19x8f4_part_0307)

/-- Generated certificate tree. -/
noncomputable def q19x8f4 : Tree := q19x8f4_part_0308
theorem okq19x8f4 : (covered 19 dirs19 (4, 0, 4) (0, 0, 1) (1, 1, 0) q19x8f4 |||
  (sunMask% [
      "403003z15/20000000081z31/8z31/4z51/1cz14/c8z13/4z44/8z13/1z26/100000102cz16/bz",
      "13/30208z46/280002000400040102z30/8z213/2z104/e50032a004004z53/a00000001z15/40",
      "000000020408z13/40000500000008z12/30000000002z75/1z12/82040000000004z29/240000",
      "001z68/4z31/b000000000408601103010088z20/4z37/1z142/4z82/5001z33/4z13/4z55/400",
      "00a00002z15/8z59/1z151/4z46/1z10/1002z16/8z16/4z15/82z47/8z120/2z47/8z13/80200",
      "008z72/1z35/1z58/1z10/62z225/4z23/2001z14/4000008z753/11000008z31/1z94/1068810",
      "0004z42/4z22/80140005z32/1z61/508z30/10801002z99/1014800000000014800001z14/480",
      "10009z166/4z22/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
