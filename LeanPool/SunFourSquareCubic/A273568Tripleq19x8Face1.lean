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


/-- Subdivision tree `q19x8f1` for the tripleq19x8face1 case. -/
noncomputable def q19x8f1Part0000 : Tree := (.leaf [o19x5464, o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0001 : Tree := (.leaf [o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0002 : Tree := (.leaf [o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0003 : Tree := (.leaf [o19x5464,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0004 : Tree := (.split [o19x5702, o19x5561, o19x5273,
    o19x5703, o19x5704, o19x5311, o19x5705, o19x5706,
    o19x5519, o19x5707] q19x8f1Part0000 q19x8f1Part0001 q19x8f1Part0002 q19x8f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0005 : Tree := (.leaf [o19x5561,
   o19x5273, o19x5705])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0006 : Tree := (.leaf [o19x5705,o19x5709,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0007 : Tree := (.leaf [o19x5561,o19x5705,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0008 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0009 : Tree := (.split [o19x5280, o19x5702, o19x5708,
    o19x5274, o19x5311, o19x5276, o19x5294] q19x8f1Part0005 q19x8f1Part0006 q19x8f1Part0007
    q19x8f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0010 : Tree := (.leaf [o19x5274,
   o19x5704, o19x5706, o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0011 : Tree := (.leaf
    [o19x5280,o19x5708,o19x5274,o19x5704,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0012 : Tree := (.leaf [o19x5280,o19x5708,o19x5704,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0013 : Tree := (.leaf [o19x5280,o19x5708,o19x5274,o19x5704])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0014 : Tree := (.split [o19x5278, o19x5561, o19x5711,
    o19x5703, o19x5311, o19x5705, o19x5276] q19x8f1Part0010 q19x8f1Part0011 q19x8f1Part0012
    q19x8f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0015 : Tree := (.leaf [o19x5714, o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0016 : Tree := (.leaf [o19x5714,o19x5715,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0017 : Tree := (.leaf [o19x5561,o19x5703,o19x5705,o19x5706])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0018 : Tree := (.leaf [o19x5714,o19x5281,o19x5360])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0019 : Tree := (.split [o19x5273, o19x5708, o19x5472,
    o19x5491, o19x5712, o19x5464, o19x5713, o19x5294,
   o19x5519] q19x8f1Part0015 q19x8f1Part0016 q19x8f1Part0017 q19x8f1Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0020 : Tree := (.split [o19x5263, o19x5209, o19x5154,
    o19x5687, o19x5688, o19x5265,
    o19x5309, o19x5689, o19x5266, o19x5690, o19x5691, o19x5593, o19x5692, o19x5693, o19x5419,
    o19x5268, o19x5269, o19x5270, o19x5694, o19x5695, o19x5696, o19x5697, o19x5698, o19x5391,
    o19x5428, o19x5699, o19x5636, o19x5700, o19x5417, o19x5701, o19x5272, o19x5418, o19x5502]
    q19x8f1Part0004 q19x8f1Part0009 q19x8f1Part0014 q19x8f1Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0021 : Tree := (.leaf [o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0022 : Tree := (.leaf [o19x5472])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0024 : Tree := (.leaf [o19x5472])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0025 : Tree := (.split [o19x5263, o19x5687, o19x5264,
    o19x5593, o19x5722, o19x5311, o19x5391, o19x5276, o19x5636,
   o19x5294, o19x5417, o19x5701] q19x8f1Part0021 q19x8f1Part0022 q19x8f1Part0023
    q19x8f1Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0026 : Tree := (.leaf [o19x5727,
   o19x5311, o19x5391, o19x5701])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0027 : Tree := (.leaf
    [o19x5728,o19x5238,o19x5306,o19x5729,o19x5730,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0028 : Tree := (.leaf
    [o19x5731,o19x5300,o19x5391,o19x5732,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0029 : Tree := (.leaf
    [o19x5728,o19x5238,o19x5727,o19x5306,o19x5729,o19x5311,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0030 : Tree := (.split [o19x5723, o19x5724, o19x5292,
    o19x5725, o19x5726, o19x5294, o19x5388] q19x8f1Part0026 q19x8f1Part0027 q19x8f1Part0028
    q19x8f1Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0031 : Tree := (.leaf [o19x5731, o19x5154, o19x5292,
    o19x5636, o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0032 : Tree := (.leaf [o19x5731,o19x5723,o19x5292,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0033 : Tree := (.leaf [o19x5731,o19x5723,o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0034 : Tree := (.leaf [o19x5723,o19x5727,o19x5292,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0035 : Tree := (.split [o19x5724, o19x5300, o19x5733,
    o19x5593, o19x5311, o19x5391, o19x5382, o19x5726,
   o19x5732, o19x5701, o19x5418] q19x8f1Part0031 q19x8f1Part0032 q19x8f1Part0033
    q19x8f1Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0036 : Tree := (.leaf [o19x5263, o19x5697, o19x5276,
    o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0037 : Tree := (.leaf
    [o19x5238,o19x5306,o19x5726,o19x5734,o19x5735])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0038 : Tree := (.leaf
    [o19x5302,o19x5311,o19x5276,o19x5726,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0039 : Tree := (.leaf [o19x5263,o19x5238,o19x5306,o19x5736])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0040 : Tree := (.split [o19x5724, o19x5687, o19x5264,
    o19x5292, o19x5472, o19x5722, o19x5391, o19x5294,
   o19x5701, o19x5388] q19x8f1Part0036 q19x8f1Part0037 q19x8f1Part0038 q19x8f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0041 : Tree := (.split [o19x5280, o19x5278, o19x5702,
    o19x5132, o19x5281, o19x5715, o19x5708, o19x5265,
   o19x5319, o19x5716, o19x5360, o19x5717, o19x5718, o19x5689, o19x5719, o19x5512, o19x5284,
   o19x5720, o19x5268, o19x5286, o19x5721, o19x5332, o19x5694, o19x5695, o19x5709] q19x8f1Part0025
    q19x8f1Part0030 q19x8f1Part0035 q19x8f1Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0042 : Tree := (.leaf [o19x5561, o19x5704, o19x5738,
    o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0043 : Tree := (.leaf [o19x5561,o19x5738,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0044 : Tree := (.leaf
    [o19x5561,o19x5739,o19x5704,o19x5738,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0045 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0046 : Tree := (.split [o19x5263, o19x5731, o19x5688,
    o19x5596, o19x5695, o19x5705, o19x5636,
   o19x5417, o19x5426] q19x8f1Part0042 q19x8f1Part0043 q19x8f1Part0044 q19x8f1Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0047 : Tree := (.leaf [o19x5263, o19x5705, o19x5636,
    o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0048 : Tree := (.leaf
    [o19x5723,o19x5281,o19x5319,o19x5740,o19x5431])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0049 : Tree := (.leaf
    [o19x5723,o19x5281,o19x5740,o19x5741,o19x5352])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0050 : Tree := (.leaf
    [o19x5281,o19x5319,o19x5720,o19x5636,o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0051 : Tree := (.split [o19x5731, o19x5301, o19x5719,
    o19x5512, o19x5695, o19x5738, o19x5726, o19x5312,
   o19x5732, o19x5709, o19x5492] q19x8f1Part0047 q19x8f1Part0048 q19x8f1Part0049
    q19x8f1Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0052 : Tree := (.leaf [o19x5263, o19x5368, o19x5739,
    o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0053 : Tree := (.leaf
    [o19x5728,o19x5719,o19x5742,o19x5726,o19x5709,o19x5556,o19x5492])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0054 : Tree := (.leaf [o19x5263,o19x5728,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0055 : Tree := (.leaf [o19x5263,o19x5636,o19x5709])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0056 : Tree := (.split [o19x5731, o19x5301, o19x5740,
    o19x5741, o19x5596, o19x5352, o19x5705, o19x5738,
   o19x5312, o19x5732, o19x5417, o19x5426] q19x8f1Part0052 q19x8f1Part0053 q19x8f1Part0054
    q19x8f1Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0057 : Tree := (.leaf [o19x5561, o19x5705, o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0058 : Tree := (.leaf [o19x5731,o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0059 : Tree := (.leaf [o19x5731,o19x5705,o19x5312,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0060 : Tree := (.leaf [o19x5281,o19x5705,o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0061 : Tree := (.split [o19x5263, o19x5687, o19x5688,
    o19x5274, o19x5743, o19x5695, o19x5636, o19x5417,
   o19x5709] q19x8f1Part0057 q19x8f1Part0058 q19x8f1Part0059 q19x8f1Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0062 : Tree := (.split [o19x5280, o19x5278, o19x5702,
    o19x5132, o19x5154, o19x5715, o19x5708, o19x5265,
   o19x5737, o19x5308, o19x5309, o19x5718, o19x5733, o19x5689, o19x5593, o19x5606, o19x5268,
   o19x5694, o19x5144, o19x5311, o19x5391, o19x5382, o19x5276, o19x5699, o19x5701, o19x5710,
   o19x5418] q19x8f1Part0046 q19x8f1Part0051 q19x8f1Part0056 q19x8f1Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0063 : Tree := (.leaf [o19x5281, o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0064 : Tree := (.leaf [o19x5280,o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0065 : Tree := (.leaf [o19x5749,o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0066 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0067 : Tree := (.split [o19x5714, o19x5360, o19x5286,
    o19x5747,
   o19x5748] q19x8f1Part0063 q19x8f1Part0064 q19x8f1Part0065 q19x8f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0069 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0070 : Tree := (.leaf [o19x5721])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0071 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0072 : Tree := (.split
    [o19x5714,o19x5281,o19x5749,o19x5360,o19x5286,o19x5747,o19x5709] q19x8f1Part0068
    q19x8f1Part0069 q19x8f1Part0070 q19x8f1Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0073 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0074 : Tree := (.leaf [o19x5622,o19x5319,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0075 : Tree := (.leaf [o19x5273,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0076 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0077 : Tree := (.split
    [o19x5280,o19x5281,o19x5265,o19x5593,o19x5268,o19x5286] q19x8f1Part0073 q19x8f1Part0074
    q19x8f1Part0075 q19x8f1Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0079 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0081 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0082 : Tree := (.split
    [o19x5714,o19x5281,o19x5749,o19x5360,o19x5316,o19x5747,o19x5748] q19x8f1Part0078
    q19x8f1Part0079 q19x8f1Part0080 q19x8f1Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0083 : Tree := (.split [o19x5263, o19x5209, o19x5702,
    o19x5687, o19x5688, o19x5708, o19x5716, o19x5274,
   o19x5283, o19x5744, o19x5472, o19x5691, o19x5745, o19x5720, o19x5746, o19x5491, o19x5505,
   o19x5722, o19x5270, o19x5695, o19x5697, o19x5698, o19x5391, o19x5699, o19x5636, o19x5294,
   o19x5701, o19x5418, o19x5502, o19x5519] q19x8f1Part0067 q19x8f1Part0072 q19x8f1Part0077
    q19x8f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0084 : Tree := (.split [o19x5239, o19x5659, o19x5660,
    o19x5661, o19x5662, o19x5425, o19x5240,
    o19x5241, o19x5242, o19x5243, o19x5244, o19x5663, o19x5246, o19x5247, o19x5664, o19x5248,
    o19x5665, o19x5666, o19x5667, o19x5250, o19x5251, o19x5668, o19x5669, o19x5670, o19x5254,
    o19x5511, o19x5671, o19x5672, o19x5258, o19x5673, o19x5259, o19x5674, o19x5675, o19x5676,
    o19x5677, o19x5678, o19x5679, o19x5680, o19x5681, o19x5682, o19x5683, o19x5684, o19x5685,
    o19x5261, o19x5686] q19x8f1Part0020 q19x8f1Part0041 q19x8f1Part0062 q19x8f1Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0085 : Tree := (.leaf [o19x5659, o19x5244, o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0086 : Tree := (.leaf
    [o19x5731,o19x5758,o19x5398,o19x5340,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0087 : Tree := (.leaf
    [o19x5731,o19x5291,o19x5244,o19x5759,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0088 : Tree := (.leaf [o19x5759,o19x5375,o19x5391,o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0089 : Tree := (.split [o19x5280, o19x5708, o19x5716,
    o19x5240, o19x5719, o19x5663, o19x5247, o19x5672] q19x8f1Part0085 q19x8f1Part0086
    q19x8f1Part0087 q19x8f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0090 : Tree := (.leaf [o19x5731, o19x5708, o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0091 : Tree := (.leaf [o19x5731,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0092 : Tree := (.leaf [o19x5731,o19x5708,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0093 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0094 : Tree := (.split [o19x5280, o19x5657, o19x5758,
    o19x5295, o19x5398, o19x5340, o19x5759, o19x5760] q19x8f1Part0090 q19x8f1Part0091
    q19x8f1Part0092 q19x8f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0095 : Tree := (.leaf [o19x5244, o19x5247, o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0096 : Tree := (.leaf [o19x5763,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0097 : Tree := (.leaf [o19x5244,o19x5763,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0098 : Tree := (.leaf [o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0099 : Tree := (.split [o19x5280, o19x5731, o19x5708,
    o19x5758, o19x5295, o19x5759, o19x5375, o19x5761] q19x8f1Part0095 q19x8f1Part0096
    q19x8f1Part0097 q19x8f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0100 : Tree := (.leaf [o19x5716, o19x5766, o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0101 : Tree := (.leaf [o19x5280,o19x5657,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0102 : Tree := (.leaf [o19x5280,o19x5657,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0103 : Tree := (.leaf [o19x5657,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0104 : Tree := (.split [o19x5645, o19x5708, o19x5719,
    o19x5398, o19x5663, o19x5340, o19x5764, o19x5765] q19x8f1Part0100 q19x8f1Part0101
    q19x8f1Part0102 q19x8f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0105 : Tree := (.split [o19x5239, o19x5278, o19x5702,
    o19x5755, o19x5281, o19x5660, o19x5711, o19x5282,
   o19x5360, o19x5292, o19x5725, o19x5756, o19x5399, o19x5729, o19x5670, o19x5348, o19x5268,
   o19x5286, o19x5333, o19x5452, o19x5709, o19x5682, o19x5519, o19x5441, o19x5757] q19x8f1Part0089
    q19x8f1Part0094 q19x8f1Part0099 q19x8f1Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0106 : Tree := (.leaf [o19x5242, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0107 : Tree := (.leaf [o19x5777,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0109 : Tree := (.leaf [o19x5242,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0110 : Tree := (.split [o19x5278, o19x5731,
   o19x5758, o19x5711, o19x5274, o19x5360, o19x5344, o19x5774, o19x5295, o19x5329, o19x5775,
   o19x5487, o19x5776] q19x8f1Part0106 q19x8f1Part0107 q19x8f1Part0108 q19x8f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0114 : Tree := (.leaf [o19x5242])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0115 : Tree := (.split [o19x5278, o19x5731, o19x5213,
    o19x5758, o19x5777, o19x5344, o19x5486, o19x5295,
   o19x5778, o19x5776, o19x5779, o19x5764] q19x8f1Part0111 q19x8f1Part0112 q19x8f1Part0113
    q19x8f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0116 : Tree := (.leaf [o19x5329])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0117 : Tree := (.leaf [o19x5778,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0119 : Tree := (.leaf [o19x5329,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0120 : Tree := (.split [o19x5278, o19x5731, o19x5758,
    o19x5711, o19x5777, o19x5351, o19x5344, o19x5345,
   o19x5486, o19x5295] q19x8f1Part0116 q19x8f1Part0117 q19x8f1Part0118 q19x8f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0121 : Tree := (.leaf [o19x5278, o19x5711, o19x5344,
    o19x5353, o19x5268,
   o19x5474, o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0122 : Tree := (.leaf
    [o19x5731,o19x5213,o19x5758,o19x5777,o19x5344,o19x5353,o19x5474,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0123 : Tree := (.leaf
    [o19x5278,o19x5758,o19x5711,o19x5777,o19x5344,o19x5353,o19x5295,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0124 : Tree := (.leaf [o19x5353,o19x5404,o19x5474])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0125 : Tree := (.split [o19x5203, o19x5282, o19x5780,
    o19x5274, o19x5781, o19x5486, o19x5774, o19x5242,
   o19x5398, o19x5775, o19x5764] q19x8f1Part0121 q19x8f1Part0122 q19x8f1Part0123
    q19x8f1Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0126 : Tree := (.split [o19x5280, o19x5239, o19x5755,
    o19x5657, o19x5767, o19x5768, o19x5769, o19x5770,
   o19x5355, o19x5336, o19x5771, o19x5246, o19x5399, o19x5340, o19x5759, o19x5215, o19x5375,
   o19x5357, o19x5257, o19x5772, o19x5760, o19x5773, o19x5681] q19x8f1Part0110 q19x8f1Part0115
    q19x8f1Part0120 q19x8f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0127 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0130 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0131 : Tree := (.split [o19x5239,
   o19x5708, o19x5662, o19x5351, o19x5292, o19x5763, o19x5331, o19x5762] q19x8f1Part0127
    q19x8f1Part0128 q19x8f1Part0129 q19x8f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0132 : Tree := (.leaf [o19x5239, o19x5763, o19x5329])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0133 : Tree := (.leaf [o19x5239,o19x5777,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0134 : Tree := (.leaf [o19x5777,o19x5763,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0135 : Tree := (.leaf [o19x5239,o19x5777,o19x5329,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0136 : Tree := (.split [o19x5755, o19x5227, o19x5351,
    o19x5345, o19x5486, o19x5246, o19x5399, o19x5664] q19x8f1Part0132 q19x8f1Part0133
    q19x8f1Part0134 q19x8f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0137 : Tree := (.leaf [o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0138 : Tree := (.leaf
    [o19x5755,o19x5227,o19x5784,o19x5486,o19x5246])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0139 : Tree := (.leaf [o19x5784,o19x5486])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0140 : Tree := (.leaf [o19x5239,o19x5292,o19x5486,o19x5246])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0141 : Tree := (.split
    [o19x5662,o19x5351,o19x5345,o19x5763,o19x5762] q19x8f1Part0137 q19x8f1Part0138
    q19x8f1Part0139 q19x8f1Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0142 : Tree := (.leaf [o19x5660,o19x5708,o19x5763,o19x5729])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0143 : Tree := (.leaf
    [o19x5351,o19x5345,o19x5486,o19x5340,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0144 : Tree := (.leaf [o19x5351,o19x5345,o19x5763,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0145 : Tree := (.leaf [o19x5729,o19x5340,o19x5785,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0146 : Tree := (.split [o19x5239,o19x5657,o19x5246,o19x5329]
    q19x8f1Part0142 q19x8f1Part0143 q19x8f1Part0144 q19x8f1Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0147 : Tree := (.split [o19x5280, o19x5278, o19x5731,
    o19x5758, o19x5782, o19x5767, o19x5711, o19x5360,
   o19x5344, o19x5769, o19x5336, o19x5295, o19x5759, o19x5783, o19x5670, o19x5348, o19x5268,
   o19x5286, o19x5375, o19x5337, o19x5761, o19x5349, o19x5534, o19x5350] q19x8f1Part0131
    q19x8f1Part0136 q19x8f1Part0141 q19x8f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0148 : Tree := (.leaf [o19x5278, o19x5719, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0149 : Tree := (.leaf [o19x5774,o19x5471,o19x5760,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0150 : Tree := (.leaf [o19x5278,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0151 : Tree := (.leaf [o19x5471,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0152 : Tree := (.split [o19x5702, o19x5660,
   o19x5711, o19x5648, o19x5788, o19x5663, o19x5268, o19x5286, o19x5789, o19x5333] q19x8f1Part0148
    q19x8f1Part0149 q19x8f1Part0150 q19x8f1Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0153 : Tree := (.leaf [o19x5281, o19x5660, o19x5360,
    o19x5333, o19x5392, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0154 : Tree := (.leaf [o19x5781,o19x5486,o19x5404])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0155 : Tree := (.leaf
    [o19x5711,o19x5781,o19x5360,o19x5344,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0156 : Tree := (.leaf
    [o19x5781,o19x5360,o19x5404,o19x5790,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0157 : Tree := (.split [o19x5203, o19x5774, o19x5353,
    o19x5355, o19x5215, o19x5357, o19x5775, o19x5474,
   o19x5760, o19x5773] q19x8f1Part0153 q19x8f1Part0154 q19x8f1Part0155 q19x8f1Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0158 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0159 : Tree := (.leaf [o19x5774,o19x5775,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0160 : Tree := (.leaf
    [o19x5731,o19x5758,o19x5774,o19x5295,o19x5775])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0161 : Tree := (.leaf [o19x5774,o19x5775,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0162 : Tree := (.split [o19x5278, o19x5281, o19x5660,
    o19x5711, o19x5360, o19x5353, o19x5759, o19x5286,
   o19x5760] q19x8f1Part0158 q19x8f1Part0159 q19x8f1Part0160 q19x8f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0163 : Tree := (.leaf [o19x5702, o19x5737, o19x5512,
   o19x5286, o19x5792])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0164 : Tree := (.leaf [o19x5203,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0165 : Tree := (.leaf [o19x5203,o19x5702,o19x5215,o19x5333])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0166 : Tree := (.leaf [o19x5203,o19x5702,o19x5737,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0167 : Tree := (.split [o19x5281, o19x5360, o19x5648,
    o19x5353, o19x5471, o19x5663, o19x5404, o19x5268,
   o19x5293, o19x5791, o19x5474, o19x5773, o19x5684] q19x8f1Part0163 q19x8f1Part0164
    q19x8f1Part0165 q19x8f1Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0168 : Tree := (.split [o19x5280, o19x5239, o19x5755,
    o19x5657, o19x5768, o19x5282, o19x5274, o19x5769,
   o19x5336, o19x5242, o19x5771, o19x5398, o19x5246, o19x5399, o19x5729, o19x5340, o19x5303,
   o19x5786, o19x5787, o19x5390, o19x5772, o19x5681, o19x5764] q19x8f1Part0152 q19x8f1Part0157
    q19x8f1Part0162 q19x8f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0169 : Tree := (.split [o19x5728, o19x5317, o19x5318,
    o19x5724, o19x5715, o19x5265, o19x5319, o19x5661,
   o19x5320, o19x5306, o19x5717, o19x5750, o19x5691, o19x5321, o19x5751, o19x5297, o19x5376,
   o19x5324, o19x5726, o19x5325, o19x5290, o19x5752, o19x5753, o19x5326, o19x5327, o19x5754]
    q19x8f1Part0105 q19x8f1Part0126 q19x8f1Part0147 q19x8f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0170 : Tree := (.leaf [o19x5239, o19x5582, o19x5308,
    o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0171 : Tree := (.leaf [o19x5239,o19x5582,o19x5798,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0172 : Tree := (.leaf [o19x5582,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0173 : Tree := (.leaf
    [o19x5239,o19x5308,o19x5719,o19x5709,o19x5492])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0174 : Tree := (.split [o19x5660, o19x5661,
   o19x5425, o19x5740, o19x5246, o19x5742, o19x5606, o19x5596, o19x5380, o19x5607, o19x5369,
   o19x5391, o19x5726] q19x8f1Part0170 q19x8f1Part0171 q19x8f1Part0172 q19x8f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0175 : Tree := (.leaf [o19x5800, o19x5380, o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0176 : Tree := (.leaf
    [o19x5318,o19x5800,o19x5320,o19x5750,o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0177 : Tree := (.leaf [o19x5800,o19x5380,o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0178 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0179 : Tree := (.split [o19x5724, o19x5281, o19x5660,
    o19x5661, o19x5373, o19x5606, o19x5798, o19x5709,
   o19x5762] q19x8f1Part0175 q19x8f1Part0176 q19x8f1Part0177 q19x8f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0180 : Tree := (.leaf [o19x5661, o19x5539, o19x5742,
    o19x5391, o19x5424])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0181 : Tree := (.leaf
    [o19x5661,o19x5767,o19x5373,o19x5539,o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0182 : Tree := (.leaf [o19x5784,o19x5539,o19x5742])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0183 : Tree := (.leaf
    [o19x5281,o19x5660,o19x5661,o19x5804,o19x5391,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0184 : Tree := (.split [o19x5582, o19x5800, o19x5606,
    o19x5801, o19x5432, o19x5596, o19x5380, o19x5798,
   o19x5600, o19x5802] q19x8f1Part0180 q19x8f1Part0181 q19x8f1Part0182 q19x8f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0185 : Tree := (.leaf [o19x5740, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0186 : Tree := (.leaf [o19x5724,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0187 : Tree := (.leaf [o19x5800,o19x5740,o19x5798,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0188 : Tree := (.leaf [o19x5724,o19x5512,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0189 : Tree := (.split [o19x5239, o19x5281, o19x5425,
    o19x5373, o19x5246, o19x5606, o19x5726, o19x5680,
   o19x5709, o19x5799] q19x8f1Part0185 q19x8f1Part0186 q19x8f1Part0187 q19x8f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0190 : Tree := (.split [o19x5728, o19x5702, o19x5291,
    o19x5154, o19x5301, o19x5309, o19x5718, o19x5795,
   o19x5689, o19x5244, o19x5796, o19x5431, o19x5593, o19x5663, o19x5763, o19x5664, o19x5797,
   o19x5311, o19x5556, o19x5701, o19x5327, o19x5261, o19x5686] q19x8f1Part0174 q19x8f1Part0179
    q19x8f1Part0184 q19x8f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0191 : Tree := (.leaf [o19x5244, o19x5796, o19x5803,
    o19x5809])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0192 : Tree := (.leaf [o19x5782,o19x5810,o19x5336,o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0193 : Tree := (.leaf
    [o19x5782,o19x5810,o19x5784,o19x5796,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0194 : Tree := (.leaf [o19x5281,o19x5319,o19x5336,o19x5244])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0195 : Tree := (.split [o19x5702,
   o19x5154, o19x5663, o19x5808] q19x8f1Part0191 q19x8f1Part0192 q19x8f1Part0193
    q19x8f1Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0196 : Tree := (.leaf [o19x5702, o19x5716, o19x5784,
   o19x5663])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0197 : Tree := (.leaf [o19x5784,o19x5486])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0198 : Tree := (.leaf
    [o19x5291,o19x5811,o19x5784,o19x5486,o19x5663])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0199 : Tree := (.leaf [o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0200 : Tree := (.split [o19x5782, o19x5810, o19x5306,
    o19x5336, o19x5759] q19x8f1Part0196 q19x8f1Part0197 q19x8f1Part0198 q19x8f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0201 : Tree := (.leaf [o19x5702, o19x5151, o19x5380,
    o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0202 : Tree := (.leaf [o19x5151,o19x5336,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0203 : Tree := (.leaf [o19x5702,o19x5151,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0204 : Tree := (.leaf [o19x5702,o19x5336,o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0205 : Tree := (.split [o19x5291, o19x5811, o19x5782,
    o19x5810, o19x5784, o19x5689, o19x5242, o19x5663] q19x8f1Part0201 q19x8f1Part0202
    q19x8f1Part0203 q19x8f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0206 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0209 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0210 : Tree := (.split [o19x5702, o19x5319, o19x5782,
    o19x5716, o19x5306, o19x5336, o19x5759, o19x5812] q19x8f1Part0206 q19x8f1Part0207
    q19x8f1Part0208 q19x8f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0211 : Tree := (.split [o19x5728, o19x5318, o19x5724,
    o19x5661, o19x5767, o19x5301, o19x5351, o19x5320,
   o19x5344, o19x5373, o19x5750, o19x5763, o19x5783, o19x5805, o19x5806, o19x5798, o19x5375,
   o19x5726, o19x5761, o19x5349, o19x5762, o19x5290, o19x5752, o19x5807] q19x8f1Part0195
    q19x8f1Part0200 q19x8f1Part0205 q19x8f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0212 : Tree := (.leaf [o19x5742, o19x5606, o19x5596])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0213 : Tree := (.leaf
    [o19x5318,o19x5767,o19x5320,o19x5151,o19x5373,o19x5750,o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0214 : Tree := (.leaf
    [o19x5318,o19x5586,o19x5767,o19x5320,o19x5151,o19x5606,o19x5596,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0215 : Tree := (.leaf
    [o19x5724,o19x5767,o19x5373,o19x5606,o19x5596,o19x5375,o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0216 : Tree := (.split [o19x5582, o19x5784,
   o19x5800, o19x5180, o19x5718, o19x5795, o19x5539, o19x5593, o19x5664, o19x5385, o19x5311]
    q19x8f1Part0212 q19x8f1Part0213 q19x8f1Part0214 q19x8f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0217 : Tree := (.leaf [o19x5385, o19x5145, o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0219 : Tree := (.leaf [o19x5385,o19x5145,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0220 : Tree := (.leaf [o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0221 : Tree := (.split [o19x5318, o19x5724, o19x5782,
    o19x5767, o19x5810, o19x5784, o19x5320, o19x5151,
   o19x5750] q19x8f1Part0217 q19x8f1Part0218 q19x8f1Part0219 q19x8f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0222 : Tree := (.leaf [o19x5664])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0226 : Tree := (.split [o19x5318, o19x5724, o19x5586,
    o19x5767, o19x5784, o19x5320, o19x5151, o19x5750,
   o19x5385, o19x5145, o19x5311, o19x5426] q19x8f1Part0222 q19x8f1Part0223 q19x8f1Part0224
    q19x8f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0227 : Tree := (.leaf [o19x5664, o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0229 : Tree := (.leaf [o19x5151,o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0230 : Tree := (.leaf [o19x5664,o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0231 : Tree := (.split [o19x5318, o19x5724, o19x5661,
    o19x5767, o19x5800, o19x5320, o19x5373, o19x5750,
   o19x5385, o19x5803, o19x5808, o19x5383] q19x8f1Part0227 q19x8f1Part0228 q19x8f1Part0229
    q19x8f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0232 : Tree := (.split [o19x5728, o19x5702, o19x5291,
    o19x5154, o19x5136, o19x5301, o19x5344, o19x5309,
   o19x5689, o19x5796, o19x5741, o19x5663, o19x5763, o19x5801, o19x5797, o19x5783, o19x5380,
   o19x5798, o19x5600, o19x5761, o19x5762, o19x5327, o19x5802] q19x8f1Part0216 q19x8f1Part0221
    q19x8f1Part0226 q19x8f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0233 : Tree := (.leaf [o19x5154, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0234 : Tree := (.leaf [o19x5728,o19x5154,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0235 : Tree := (.leaf [o19x5728,o19x5154,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0236 : Tree := (.leaf [o19x5292,o19x5300,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0237 : Tree := (.split [o19x5132, o19x5319, o19x5796,
    o19x5512, o19x5593, o19x5246, o19x5311, o19x5259] q19x8f1Part0233 q19x8f1Part0234
    q19x8f1Part0235 q19x8f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0238 : Tree := (.leaf [o19x5725])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0239 : Tree := (.leaf [o19x5336,o19x5729,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0240 : Tree := (.leaf [o19x5336,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0241 : Tree := (.leaf [o19x5725,o19x5729,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0242 : Tree := (.split [o19x5728, o19x5318, o19x5319,
    o19x5320, o19x5750, o19x5375, o19x5761, o19x5762] q19x8f1Part0238 q19x8f1Part0239
    q19x8f1Part0240 q19x8f1Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0243 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0244 : Tree := (.leaf [o19x5318,o19x5319,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0245 : Tree := (.leaf [o19x5318,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0246 : Tree := (.leaf [o19x5318,o19x5319,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0247 : Tree := (.split [o19x5728, o19x5154, o19x5320,
    o19x5796, o19x5750, o19x5593, o19x5798, o19x5762] q19x8f1Part0243 q19x8f1Part0244
    q19x8f1Part0245 q19x8f1Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0248 : Tree := (.leaf [o19x5721, o19x5311, o19x5761,
    o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0249 : Tree := (.leaf
    [o19x5318,o19x5755,o19x5729,o19x5375,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0250 : Tree := (.leaf
    [o19x5318,o19x5320,o19x5796,o19x5593,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0251 : Tree := (.leaf [o19x5238,o19x5729,o19x5721])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0252 : Tree := (.split [o19x5728, o19x5319, o19x5717,
    o19x5292, o19x5725, o19x5512, o19x5246, o19x5388] q19x8f1Part0248 q19x8f1Part0249
    q19x8f1Part0250 q19x8f1Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0253 : Tree := (.split [o19x5239, o19x5702, o19x5724,
    o19x5291, o19x5281, o19x5660, o19x5661, o19x5716,
   o19x5373, o19x5718, o19x5689, o19x5244, o19x5363, o19x5247, o19x5286, o19x5332, o19x5695,
   o19x5813, o19x5276, o19x5726, o19x5709, o19x5290, o19x5752, o19x5799, o19x5814] q19x8f1Part0237
    q19x8f1Part0242 q19x8f1Part0247 q19x8f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0254 : Tree := (.split [o19x5280, o19x5278, o19x5731,
    o19x5723, o19x5715, o19x5708, o19x5265, o19x5758,
   o19x5662, o19x5240, o19x5360, o19x5295, o19x5245, o19x5669, o19x5670, o19x5348, o19x5268,
   o19x5694, o19x5287, o19x5256, o19x5772, o19x5312, o19x5732, o19x5710, o19x5793, o19x5794]
    q19x8f1Part0190 q19x8f1Part0211 q19x8f1Part0232 q19x8f1Part0253)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0255 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0257 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0259 : Tree := (.split [o19x5263, o19x5660, o19x5661,
   o19x5241, o19x5270, o19x5316, o19x5748] q19x8f1Part0255 q19x8f1Part0256 q19x8f1Part0257
    q19x8f1Part0258)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0260 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0261 : Tree := (.leaf [o19x5824,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0262 : Tree := (.leaf [o19x5209,o19x5708,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0263 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0264 : Tree := (.split
    [o19x5728,o19x5660,o19x5715,o19x5398,o19x5726,o19x5709] q19x8f1Part0260 q19x8f1Part0261
    q19x8f1Part0262 q19x8f1Part0263)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0265 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0266 : Tree := (.leaf [o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0267 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0269 : Tree := (.split
    [o19x5263,o19x5660,o19x5661,o19x5241,o19x5270,o19x5286,o19x5709] q19x8f1Part0265
    q19x8f1Part0266 q19x8f1Part0267 q19x8f1Part0268)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0270 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0271 : Tree := (.leaf [o19x5241,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0272 : Tree := (.leaf [o19x5728,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0273 : Tree := (.leaf [o19x5660,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0274 : Tree := (.split
    [o19x5263,o19x5661,o19x5270,o19x5316,o19x5709] q19x8f1Part0270 q19x8f1Part0271
    q19x8f1Part0272 q19x8f1Part0273)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0275 : Tree := (.split [o19x5714, o19x5239, o19x5622,
    o19x5687, o19x5264, o19x5319, o19x5292,
   o19x5795, o19x5243, o19x5395, o19x5283, o19x5744, o19x5821, o19x5245, o19x5822, o19x5823,
   o19x5665, o19x5670, o19x5155, o19x5722, o19x5252, o19x5736, o19x5695, o19x5646, o19x5294,
   o19x5747, o19x5519, o19x5684, o19x5507, o19x5396] q19x8f1Part0259 q19x8f1Part0264
    q19x8f1Part0269 q19x8f1Part0274)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0276 : Tree := (.leaf [o19x5660, o19x5826, o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0277 : Tree := (.leaf [o19x5318,o19x5751,o19x5778,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0278 : Tree := (.leaf [o19x5318,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0279 : Tree := (.leaf [o19x5189,o19x5826,o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0280 : Tree := (.split [o19x5714, o19x5687, o19x5264,
    o19x5795, o19x5155, o19x5825, o19x5286,
   o19x5447, o19x5519] q19x8f1Part0276 q19x8f1Part0277 q19x8f1Part0278 q19x8f1Part0279)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0281 : Tree := (.leaf [o19x5714, o19x5155, o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0282 : Tree := (.leaf [o19x5714,o19x5280,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0283 : Tree := (.leaf
    [o19x5280,o19x5512,o19x5404,o19x5268,o19x5286,o19x5786,o19x5792])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0284 : Tree := (.leaf [o19x5714,o19x5643,o19x5543,o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0285 : Tree := (.split [o19x5318, o19x5769, o19x5471,
    o19x5771, o19x5751, o19x5297, o19x5825, o19x5778,
   o19x5474, o19x5827, o19x5826, o19x5548] q19x8f1Part0281 q19x8f1Part0282 q19x8f1Part0283
    q19x8f1Part0284)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0286 : Tree := (.leaf [o19x5660, o19x5708, o19x5243,
    o19x5155, o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0287 : Tree := (.leaf
    [o19x5317,o19x5660,o19x5471,o19x5771,o19x5827])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0288 : Tree := (.leaf
    [o19x5317,o19x5660,o19x5708,o19x5471,o19x5771])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0289 : Tree := (.leaf [o19x5714,o19x5155,o19x5825,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0290 : Tree := (.split [o19x5318, o19x5769, o19x5719,
    o19x5512, o19x5268, o19x5751, o19x5297, o19x5286,
   o19x5792, o19x5519, o19x5548] q19x8f1Part0286 q19x8f1Part0287 q19x8f1Part0288
    q19x8f1Part0289)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0291 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0292 : Tree := (.leaf [o19x5189,o19x5543,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0293 : Tree := (.leaf [o19x5189,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0294 : Tree := (.leaf [o19x5189,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0295 : Tree := (.split [o19x5714, o19x5318, o19x5687,
    o19x5155, o19x5825, o19x5778, o19x5519, o19x5826] q19x8f1Part0291 q19x8f1Part0292
    q19x8f1Part0293 q19x8f1Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0296 : Tree := (.split [o19x5728, o19x5239, o19x5645,
    o19x5724, o19x5657, o19x5715, o19x5265, o19x5319,
   o19x5737, o19x5768, o19x5282, o19x5308, o19x5353, o19x5398, o19x5399, o19x5401, o19x5303,
   o19x5321, o19x5252, o19x5646, o19x5726, o19x5326, o19x5684, o19x5764, o19x5641, o19x5647,
   o19x5757] q19x8f1Part0280 q19x8f1Part0285 q19x8f1Part0290 q19x8f1Part0295)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0297 : Tree := (.leaf [o19x5714, o19x5659, o19x5662,
    o19x5502])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0298 : Tree := (.leaf
    [o19x5828,o19x5155,o19x5268,o19x5764,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0299 : Tree := (.leaf
    [o19x5659,o19x5662,o19x5268,o19x5721,o19x5440])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0300 : Tree := (.leaf [o19x5714,o19x5155,o19x5507,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0301 : Tree := (.split [o19x5278, o19x5687, o19x5264,
    o19x5716, o19x5821, o19x5670, o19x5722, o19x5672, o19x5294,
   o19x5684] q19x8f1Part0297 q19x8f1Part0298 q19x8f1Part0299 q19x8f1Part0300)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0302 : Tree := (.leaf [o19x5317, o19x5716, o19x5305,
    o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0303 : Tree := (.leaf [o19x5317,o19x5318,o19x5657])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0304 : Tree := (.leaf [o19x5317,o19x5318,o19x5716,o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0305 : Tree := (.leaf
    [o19x5318,o19x5657,o19x5716,o19x5155,o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0306 : Tree := (.split [o19x5278, o19x5398, o19x5401,
    o19x5766, o19x5303, o19x5268, o19x5297, o19x5646,
   o19x5684, o19x5764, o19x5647] q19x8f1Part0302 q19x8f1Part0303 q19x8f1Part0304
    q19x8f1Part0305)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0307 : Tree := (.leaf [o19x5280,
   o19x5659, o19x5662, o19x5305, o19x5244, o19x5670, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0308 : Tree := (.leaf
    [o19x5318,o19x5401,o19x5670,o19x5297,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0309 : Tree := (.leaf
    [o19x5280,o19x5659,o19x5662,o19x5244,o19x5670,o19x5376])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0310 : Tree := (.leaf [o19x5305,o19x5670,o19x5684,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0311 : Tree := (.split [o19x5317, o19x5278, o19x5716,
    o19x5247, o19x5722, o19x5268, o19x5672] q19x8f1Part0307 q19x8f1Part0308 q19x8f1Part0309
    q19x8f1Part0310)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0312 : Tree := (.leaf [o19x5821])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0314 : Tree := (.leaf [o19x5821])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0315 : Tree := (.leaf [o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0316 : Tree := (.split [o19x5714, o19x5687, o19x5264,
    o19x5398, o19x5303, o19x5155, o19x5722, o19x5825,
   o19x5294, o19x5684, o19x5764, o19x5757] q19x8f1Part0312 q19x8f1Part0313 q19x8f1Part0314
    q19x8f1Part0315)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0317 : Tree := (.split [o19x5728, o19x5239, o19x5645,
    o19x5724, o19x5660, o19x5715, o19x5708, o19x5265,
   o19x5319, o19x5661, o19x5282, o19x5240, o19x5292, o19x5788, o19x5243, o19x5719, o19x5512,
   o19x5399, o19x5286, o19x5726, o19x5709, o19x5734, o19x5682, o19x5519, o19x5326] q19x8f1Part0301
    q19x8f1Part0306 q19x8f1Part0311 q19x8f1Part0316)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0318 : Tree := (.leaf [o19x5263, o19x5660, o19x5661])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0319 : Tree := (.leaf [o19x5189,o19x5248,o19x5499,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0320 : Tree := (.leaf [o19x5263,o19x5265,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0321 : Tree := (.leaf [o19x5263,o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0322 : Tree := (.split [o19x5824,
   o19x5319, o19x5821, o19x5822, o19x5722, o19x5695, o19x5508, o19x5833, o19x5834] q19x8f1Part0318
    q19x8f1Part0319 q19x8f1Part0320 q19x8f1Part0321)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0323 : Tree := (.leaf [o19x5728,
   o19x5319, o19x5795, o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0324 : Tree := (.leaf [o19x5728,o19x5319,o19x5321,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0325 : Tree := (.leaf
    [o19x5728,o19x5319,o19x5795,o19x5321,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0326 : Tree := (.leaf [o19x5795,o19x5321,o19x5499,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0327 : Tree := (.split [o19x5189, o19x5239, o19x5373,
    o19x5248, o19x5764, o19x5826, o19x5757] q19x8f1Part0323 q19x8f1Part0324 q19x8f1Part0325
    q19x8f1Part0326)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0328 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0329 : Tree := (.leaf [o19x5189,o19x5321,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0330 : Tree := (.leaf [o19x5321,o19x5286,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0331 : Tree := (.leaf [o19x5824,o19x5189,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0332 : Tree := (.split
    [o19x5728,o19x5239,o19x5319,o19x5795,o19x5821,o19x5722,o19x5757] q19x8f1Part0328
    q19x8f1Part0329 q19x8f1Part0330 q19x8f1Part0331)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0333 : Tree := (.leaf [o19x5757, o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0334 : Tree := (.leaf [o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0335 : Tree := (.leaf [o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0336 : Tree := (.leaf [o19x5757,o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0337 : Tree := (.split [o19x5824, o19x5189, o19x5239,
    o19x5248, o19x5499, o19x5695, o19x5449, o19x5198,
   o19x5764, o19x5826] q19x8f1Part0333 q19x8f1Part0334 q19x8f1Part0335 q19x8f1Part0336)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0338 : Tree := (.split [o19x5714, o19x5622, o19x5687,
    o19x5264, o19x5657, o19x5715, o19x5768, o19x5398,
   o19x5245, o19x5408, o19x5399, o19x5829, o19x5275, o19x5830, o19x5558, o19x5303, o19x5831,
   o19x5155, o19x5252, o19x5481, o19x5825, o19x5736, o19x5646, o19x5726, o19x5747, o19x5640,
   o19x5314, o19x5519, o19x5326, o19x5684, o19x5507, o19x5396, o19x5832] q19x8f1Part0322
    q19x8f1Part0327 q19x8f1Part0332 q19x8f1Part0337)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0339 : Tree := (.split [o19x5702, o19x5238, o19x5281,
    o19x5749, o19x5360, o19x5648, o19x5306, o19x5717,
   o19x5725, o19x5242, o19x5663, o19x5246, o19x5729, o19x5664, o19x5720, o19x5815, o19x5666,
   o19x5703, o19x5505, o19x5217, o19x5251, o19x5797, o19x5296, o19x5789, o19x5816, o19x5332,
   o19x5787, o19x5390, o19x5366, o19x5257, o19x5391, o19x5339, o19x5325, o19x5290, o19x5817,
   o19x5818, o19x5819, o19x5388, o19x5393, o19x5394, o19x5820, o19x5765, o19x5526, o19x5525,
   o19x5262] q19x8f1Part0275 q19x8f1Part0296 q19x8f1Part0317 q19x8f1Part0338)
/-- Generated certificate helper. -/
noncomputable def q19x8f1Part0340 : Tree := (.split [] q19x8f1Part0084 q19x8f1Part0169
    q19x8f1Part0254 q19x8f1Part0339)

/-- Generated certificate tree. -/
noncomputable def q19x8f1 : Tree := q19x8f1Part0340
theorem okq19x8f1 : (covered 19 dirs19 (4, 0, 4) (-1, 0, 0) (0, 1, 1) q19x8f1 |||
  (sunMask% [
      "8z10/4z180/108000000010016000030000b80002200000001416z15/182c02c058z10/c08z22/",
      "2z71/8z58/1z230/2000000804z19/2z27/102100000018z21/8z14/40880000044z118/203000",
      "0800000004000004800408400000c6002a00004z21/4400000080000000002z32/800000000800",
      "00002z23/1z19/11z24/10280000005z16/1z31/10000020000000820400000002z31/24400000",
      "1z110/400000002z31/180002z28/203400008a00004000000001z85/4z88/8000284z17/a0680",
      "010200021a0008000022az88/180002z16/43z22/704000c8z11/8z21/28z12/2z87/800002z13",
      "6/708000c8z66/1z18/c000001z151/80c00000006c00000000580000000c0002c1881z29/2800",
      "8040160000062z27/94z10/50800014801z43/5002z23/8000008z54/100000002z94/2z31/8z5",
      "4/14200004200408z20/4z22/188z225/2z24/2z29/2800008z379/2095200148z19/a9000000a",
      "4004801z195/2000284z13/9z11/c68002028z92/1z21/1z47/20004z94/8z170/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
