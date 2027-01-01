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
noncomputable def q19x8f1_part_0000 : Tree := (.leaf [o19x5464, o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0001 : Tree := (.leaf [o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0002 : Tree := (.leaf [o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0003 : Tree := (.leaf [o19x5464,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0004 : Tree := (.split [o19x5702, o19x5561, o19x5273,
    o19x5703, o19x5704, o19x5311, o19x5705, o19x5706,
    o19x5519, o19x5707] q19x8f1_part_0000 q19x8f1_part_0001 q19x8f1_part_0002 q19x8f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0005 : Tree := (.leaf [o19x5561,
   o19x5273, o19x5705])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0006 : Tree := (.leaf [o19x5705,o19x5709,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0007 : Tree := (.leaf [o19x5561,o19x5705,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0008 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0009 : Tree := (.split [o19x5280, o19x5702, o19x5708,
    o19x5274, o19x5311, o19x5276, o19x5294] q19x8f1_part_0005 q19x8f1_part_0006 q19x8f1_part_0007
    q19x8f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0010 : Tree := (.leaf [o19x5274,
   o19x5704, o19x5706, o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0011 : Tree := (.leaf
    [o19x5280,o19x5708,o19x5274,o19x5704,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0012 : Tree := (.leaf [o19x5280,o19x5708,o19x5704,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0013 : Tree := (.leaf [o19x5280,o19x5708,o19x5274,o19x5704])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0014 : Tree := (.split [o19x5278, o19x5561, o19x5711,
    o19x5703, o19x5311, o19x5705, o19x5276] q19x8f1_part_0010 q19x8f1_part_0011 q19x8f1_part_0012
    q19x8f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0015 : Tree := (.leaf [o19x5714, o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0016 : Tree := (.leaf [o19x5714,o19x5715,o19x5505])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0017 : Tree := (.leaf [o19x5561,o19x5703,o19x5705,o19x5706])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0018 : Tree := (.leaf [o19x5714,o19x5281,o19x5360])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0019 : Tree := (.split [o19x5273, o19x5708, o19x5472,
    o19x5491, o19x5712, o19x5464, o19x5713, o19x5294,
   o19x5519] q19x8f1_part_0015 q19x8f1_part_0016 q19x8f1_part_0017 q19x8f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0020 : Tree := (.split [o19x5263, o19x5209, o19x5154,
    o19x5687, o19x5688, o19x5265,
    o19x5309, o19x5689, o19x5266, o19x5690, o19x5691, o19x5593, o19x5692, o19x5693, o19x5419,
    o19x5268, o19x5269, o19x5270, o19x5694, o19x5695, o19x5696, o19x5697, o19x5698, o19x5391,
    o19x5428, o19x5699, o19x5636, o19x5700, o19x5417, o19x5701, o19x5272, o19x5418, o19x5502]
    q19x8f1_part_0004 q19x8f1_part_0009 q19x8f1_part_0014 q19x8f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0021 : Tree := (.leaf [o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0022 : Tree := (.leaf [o19x5472])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0024 : Tree := (.leaf [o19x5472])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0025 : Tree := (.split [o19x5263, o19x5687, o19x5264,
    o19x5593, o19x5722, o19x5311, o19x5391, o19x5276, o19x5636,
   o19x5294, o19x5417, o19x5701] q19x8f1_part_0021 q19x8f1_part_0022 q19x8f1_part_0023
    q19x8f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0026 : Tree := (.leaf [o19x5727,
   o19x5311, o19x5391, o19x5701])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0027 : Tree := (.leaf
    [o19x5728,o19x5238,o19x5306,o19x5729,o19x5730,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0028 : Tree := (.leaf
    [o19x5731,o19x5300,o19x5391,o19x5732,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0029 : Tree := (.leaf
    [o19x5728,o19x5238,o19x5727,o19x5306,o19x5729,o19x5311,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0030 : Tree := (.split [o19x5723, o19x5724, o19x5292,
    o19x5725, o19x5726, o19x5294, o19x5388] q19x8f1_part_0026 q19x8f1_part_0027 q19x8f1_part_0028
    q19x8f1_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0031 : Tree := (.leaf [o19x5731, o19x5154, o19x5292,
    o19x5636, o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0032 : Tree := (.leaf [o19x5731,o19x5723,o19x5292,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0033 : Tree := (.leaf [o19x5731,o19x5723,o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0034 : Tree := (.leaf [o19x5723,o19x5727,o19x5292,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0035 : Tree := (.split [o19x5724, o19x5300, o19x5733,
    o19x5593, o19x5311, o19x5391, o19x5382, o19x5726,
   o19x5732, o19x5701, o19x5418] q19x8f1_part_0031 q19x8f1_part_0032 q19x8f1_part_0033
    q19x8f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0036 : Tree := (.leaf [o19x5263, o19x5697, o19x5276,
    o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0037 : Tree := (.leaf
    [o19x5238,o19x5306,o19x5726,o19x5734,o19x5735])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0038 : Tree := (.leaf
    [o19x5302,o19x5311,o19x5276,o19x5726,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0039 : Tree := (.leaf [o19x5263,o19x5238,o19x5306,o19x5736])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0040 : Tree := (.split [o19x5724, o19x5687, o19x5264,
    o19x5292, o19x5472, o19x5722, o19x5391, o19x5294,
   o19x5701, o19x5388] q19x8f1_part_0036 q19x8f1_part_0037 q19x8f1_part_0038 q19x8f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0041 : Tree := (.split [o19x5280, o19x5278, o19x5702,
    o19x5132, o19x5281, o19x5715, o19x5708, o19x5265,
   o19x5319, o19x5716, o19x5360, o19x5717, o19x5718, o19x5689, o19x5719, o19x5512, o19x5284,
   o19x5720, o19x5268, o19x5286, o19x5721, o19x5332, o19x5694, o19x5695, o19x5709] q19x8f1_part_0025
    q19x8f1_part_0030 q19x8f1_part_0035 q19x8f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0042 : Tree := (.leaf [o19x5561, o19x5704, o19x5738,
    o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0043 : Tree := (.leaf [o19x5561,o19x5738,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0044 : Tree := (.leaf
    [o19x5561,o19x5739,o19x5704,o19x5738,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0045 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0046 : Tree := (.split [o19x5263, o19x5731, o19x5688,
    o19x5596, o19x5695, o19x5705, o19x5636,
   o19x5417, o19x5426] q19x8f1_part_0042 q19x8f1_part_0043 q19x8f1_part_0044 q19x8f1_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0047 : Tree := (.leaf [o19x5263, o19x5705, o19x5636,
    o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0048 : Tree := (.leaf
    [o19x5723,o19x5281,o19x5319,o19x5740,o19x5431])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0049 : Tree := (.leaf
    [o19x5723,o19x5281,o19x5740,o19x5741,o19x5352])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0050 : Tree := (.leaf
    [o19x5281,o19x5319,o19x5720,o19x5636,o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0051 : Tree := (.split [o19x5731, o19x5301, o19x5719,
    o19x5512, o19x5695, o19x5738, o19x5726, o19x5312,
   o19x5732, o19x5709, o19x5492] q19x8f1_part_0047 q19x8f1_part_0048 q19x8f1_part_0049
    q19x8f1_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0052 : Tree := (.leaf [o19x5263, o19x5368, o19x5739,
    o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0053 : Tree := (.leaf
    [o19x5728,o19x5719,o19x5742,o19x5726,o19x5709,o19x5556,o19x5492])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0054 : Tree := (.leaf [o19x5263,o19x5728,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0055 : Tree := (.leaf [o19x5263,o19x5636,o19x5709])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0056 : Tree := (.split [o19x5731, o19x5301, o19x5740,
    o19x5741, o19x5596, o19x5352, o19x5705, o19x5738,
   o19x5312, o19x5732, o19x5417, o19x5426] q19x8f1_part_0052 q19x8f1_part_0053 q19x8f1_part_0054
    q19x8f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0057 : Tree := (.leaf [o19x5561, o19x5705, o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0058 : Tree := (.leaf [o19x5731,o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0059 : Tree := (.leaf [o19x5731,o19x5705,o19x5312,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0060 : Tree := (.leaf [o19x5281,o19x5705,o19x5698])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0061 : Tree := (.split [o19x5263, o19x5687, o19x5688,
    o19x5274, o19x5743, o19x5695, o19x5636, o19x5417,
   o19x5709] q19x8f1_part_0057 q19x8f1_part_0058 q19x8f1_part_0059 q19x8f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0062 : Tree := (.split [o19x5280, o19x5278, o19x5702,
    o19x5132, o19x5154, o19x5715, o19x5708, o19x5265,
   o19x5737, o19x5308, o19x5309, o19x5718, o19x5733, o19x5689, o19x5593, o19x5606, o19x5268,
   o19x5694, o19x5144, o19x5311, o19x5391, o19x5382, o19x5276, o19x5699, o19x5701, o19x5710,
   o19x5418] q19x8f1_part_0046 q19x8f1_part_0051 q19x8f1_part_0056 q19x8f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0063 : Tree := (.leaf [o19x5281, o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0064 : Tree := (.leaf [o19x5280,o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0065 : Tree := (.leaf [o19x5749,o19x5593])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0066 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0067 : Tree := (.split [o19x5714, o19x5360, o19x5286,
    o19x5747,
   o19x5748] q19x8f1_part_0063 q19x8f1_part_0064 q19x8f1_part_0065 q19x8f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0069 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0070 : Tree := (.leaf [o19x5721])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0071 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0072 : Tree := (.split
    [o19x5714,o19x5281,o19x5749,o19x5360,o19x5286,o19x5747,o19x5709] q19x8f1_part_0068
    q19x8f1_part_0069 q19x8f1_part_0070 q19x8f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0073 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0074 : Tree := (.leaf [o19x5622,o19x5319,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0075 : Tree := (.leaf [o19x5273,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0076 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0077 : Tree := (.split
    [o19x5280,o19x5281,o19x5265,o19x5593,o19x5268,o19x5286] q19x8f1_part_0073 q19x8f1_part_0074
    q19x8f1_part_0075 q19x8f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0079 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0081 : Tree := (.leaf [o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0082 : Tree := (.split
    [o19x5714,o19x5281,o19x5749,o19x5360,o19x5316,o19x5747,o19x5748] q19x8f1_part_0078
    q19x8f1_part_0079 q19x8f1_part_0080 q19x8f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0083 : Tree := (.split [o19x5263, o19x5209, o19x5702,
    o19x5687, o19x5688, o19x5708, o19x5716, o19x5274,
   o19x5283, o19x5744, o19x5472, o19x5691, o19x5745, o19x5720, o19x5746, o19x5491, o19x5505,
   o19x5722, o19x5270, o19x5695, o19x5697, o19x5698, o19x5391, o19x5699, o19x5636, o19x5294,
   o19x5701, o19x5418, o19x5502, o19x5519] q19x8f1_part_0067 q19x8f1_part_0072 q19x8f1_part_0077
    q19x8f1_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0084 : Tree := (.split [o19x5239, o19x5659, o19x5660,
    o19x5661, o19x5662, o19x5425, o19x5240,
    o19x5241, o19x5242, o19x5243, o19x5244, o19x5663, o19x5246, o19x5247, o19x5664, o19x5248,
    o19x5665, o19x5666, o19x5667, o19x5250, o19x5251, o19x5668, o19x5669, o19x5670, o19x5254,
    o19x5511, o19x5671, o19x5672, o19x5258, o19x5673, o19x5259, o19x5674, o19x5675, o19x5676,
    o19x5677, o19x5678, o19x5679, o19x5680, o19x5681, o19x5682, o19x5683, o19x5684, o19x5685,
    o19x5261, o19x5686] q19x8f1_part_0020 q19x8f1_part_0041 q19x8f1_part_0062 q19x8f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0085 : Tree := (.leaf [o19x5659, o19x5244, o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0086 : Tree := (.leaf
    [o19x5731,o19x5758,o19x5398,o19x5340,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0087 : Tree := (.leaf
    [o19x5731,o19x5291,o19x5244,o19x5759,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0088 : Tree := (.leaf [o19x5759,o19x5375,o19x5391,o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0089 : Tree := (.split [o19x5280, o19x5708, o19x5716,
    o19x5240, o19x5719, o19x5663, o19x5247, o19x5672] q19x8f1_part_0085 q19x8f1_part_0086
    q19x8f1_part_0087 q19x8f1_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0090 : Tree := (.leaf [o19x5731, o19x5708, o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0091 : Tree := (.leaf [o19x5731,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0092 : Tree := (.leaf [o19x5731,o19x5708,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0093 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0094 : Tree := (.split [o19x5280, o19x5657, o19x5758,
    o19x5295, o19x5398, o19x5340, o19x5759, o19x5760] q19x8f1_part_0090 q19x8f1_part_0091
    q19x8f1_part_0092 q19x8f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0095 : Tree := (.leaf [o19x5244, o19x5247, o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0096 : Tree := (.leaf [o19x5763,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0097 : Tree := (.leaf [o19x5244,o19x5763,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0098 : Tree := (.leaf [o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0099 : Tree := (.split [o19x5280, o19x5731, o19x5708,
    o19x5758, o19x5295, o19x5759, o19x5375, o19x5761] q19x8f1_part_0095 q19x8f1_part_0096
    q19x8f1_part_0097 q19x8f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0100 : Tree := (.leaf [o19x5716, o19x5766, o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0101 : Tree := (.leaf [o19x5280,o19x5657,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0102 : Tree := (.leaf [o19x5280,o19x5657,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0103 : Tree := (.leaf [o19x5657,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0104 : Tree := (.split [o19x5645, o19x5708, o19x5719,
    o19x5398, o19x5663, o19x5340, o19x5764, o19x5765] q19x8f1_part_0100 q19x8f1_part_0101
    q19x8f1_part_0102 q19x8f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0105 : Tree := (.split [o19x5239, o19x5278, o19x5702,
    o19x5755, o19x5281, o19x5660, o19x5711, o19x5282,
   o19x5360, o19x5292, o19x5725, o19x5756, o19x5399, o19x5729, o19x5670, o19x5348, o19x5268,
   o19x5286, o19x5333, o19x5452, o19x5709, o19x5682, o19x5519, o19x5441, o19x5757] q19x8f1_part_0089
    q19x8f1_part_0094 q19x8f1_part_0099 q19x8f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0106 : Tree := (.leaf [o19x5242, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0107 : Tree := (.leaf [o19x5777,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0109 : Tree := (.leaf [o19x5242,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0110 : Tree := (.split [o19x5278, o19x5731,
   o19x5758, o19x5711, o19x5274, o19x5360, o19x5344, o19x5774, o19x5295, o19x5329, o19x5775,
   o19x5487, o19x5776] q19x8f1_part_0106 q19x8f1_part_0107 q19x8f1_part_0108 q19x8f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0114 : Tree := (.leaf [o19x5242])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0115 : Tree := (.split [o19x5278, o19x5731, o19x5213,
    o19x5758, o19x5777, o19x5344, o19x5486, o19x5295,
   o19x5778, o19x5776, o19x5779, o19x5764] q19x8f1_part_0111 q19x8f1_part_0112 q19x8f1_part_0113
    q19x8f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0116 : Tree := (.leaf [o19x5329])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0117 : Tree := (.leaf [o19x5778,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0119 : Tree := (.leaf [o19x5329,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0120 : Tree := (.split [o19x5278, o19x5731, o19x5758,
    o19x5711, o19x5777, o19x5351, o19x5344, o19x5345,
   o19x5486, o19x5295] q19x8f1_part_0116 q19x8f1_part_0117 q19x8f1_part_0118 q19x8f1_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0121 : Tree := (.leaf [o19x5278, o19x5711, o19x5344,
    o19x5353, o19x5268,
   o19x5474, o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0122 : Tree := (.leaf
    [o19x5731,o19x5213,o19x5758,o19x5777,o19x5344,o19x5353,o19x5474,o19x5761])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0123 : Tree := (.leaf
    [o19x5278,o19x5758,o19x5711,o19x5777,o19x5344,o19x5353,o19x5295,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0124 : Tree := (.leaf [o19x5353,o19x5404,o19x5474])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0125 : Tree := (.split [o19x5203, o19x5282, o19x5780,
    o19x5274, o19x5781, o19x5486, o19x5774, o19x5242,
   o19x5398, o19x5775, o19x5764] q19x8f1_part_0121 q19x8f1_part_0122 q19x8f1_part_0123
    q19x8f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0126 : Tree := (.split [o19x5280, o19x5239, o19x5755,
    o19x5657, o19x5767, o19x5768, o19x5769, o19x5770,
   o19x5355, o19x5336, o19x5771, o19x5246, o19x5399, o19x5340, o19x5759, o19x5215, o19x5375,
   o19x5357, o19x5257, o19x5772, o19x5760, o19x5773, o19x5681] q19x8f1_part_0110 q19x8f1_part_0115
    q19x8f1_part_0120 q19x8f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0127 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0130 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0131 : Tree := (.split [o19x5239,
   o19x5708, o19x5662, o19x5351, o19x5292, o19x5763, o19x5331, o19x5762] q19x8f1_part_0127
    q19x8f1_part_0128 q19x8f1_part_0129 q19x8f1_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0132 : Tree := (.leaf [o19x5239, o19x5763, o19x5329])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0133 : Tree := (.leaf [o19x5239,o19x5777,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0134 : Tree := (.leaf [o19x5777,o19x5763,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0135 : Tree := (.leaf [o19x5239,o19x5777,o19x5329,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0136 : Tree := (.split [o19x5755, o19x5227, o19x5351,
    o19x5345, o19x5486, o19x5246, o19x5399, o19x5664] q19x8f1_part_0132 q19x8f1_part_0133
    q19x8f1_part_0134 q19x8f1_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0137 : Tree := (.leaf [o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0138 : Tree := (.leaf
    [o19x5755,o19x5227,o19x5784,o19x5486,o19x5246])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0139 : Tree := (.leaf [o19x5784,o19x5486])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0140 : Tree := (.leaf [o19x5239,o19x5292,o19x5486,o19x5246])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0141 : Tree := (.split
    [o19x5662,o19x5351,o19x5345,o19x5763,o19x5762] q19x8f1_part_0137 q19x8f1_part_0138
    q19x8f1_part_0139 q19x8f1_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0142 : Tree := (.leaf [o19x5660,o19x5708,o19x5763,o19x5729])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0143 : Tree := (.leaf
    [o19x5351,o19x5345,o19x5486,o19x5340,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0144 : Tree := (.leaf [o19x5351,o19x5345,o19x5763,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0145 : Tree := (.leaf [o19x5729,o19x5340,o19x5785,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0146 : Tree := (.split [o19x5239,o19x5657,o19x5246,o19x5329]
    q19x8f1_part_0142 q19x8f1_part_0143 q19x8f1_part_0144 q19x8f1_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0147 : Tree := (.split [o19x5280, o19x5278, o19x5731,
    o19x5758, o19x5782, o19x5767, o19x5711, o19x5360,
   o19x5344, o19x5769, o19x5336, o19x5295, o19x5759, o19x5783, o19x5670, o19x5348, o19x5268,
   o19x5286, o19x5375, o19x5337, o19x5761, o19x5349, o19x5534, o19x5350] q19x8f1_part_0131
    q19x8f1_part_0136 q19x8f1_part_0141 q19x8f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0148 : Tree := (.leaf [o19x5278, o19x5719, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0149 : Tree := (.leaf [o19x5774,o19x5471,o19x5760,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0150 : Tree := (.leaf [o19x5278,o19x5760])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0151 : Tree := (.leaf [o19x5471,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0152 : Tree := (.split [o19x5702, o19x5660,
   o19x5711, o19x5648, o19x5788, o19x5663, o19x5268, o19x5286, o19x5789, o19x5333] q19x8f1_part_0148
    q19x8f1_part_0149 q19x8f1_part_0150 q19x8f1_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0153 : Tree := (.leaf [o19x5281, o19x5660, o19x5360,
    o19x5333, o19x5392, o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0154 : Tree := (.leaf [o19x5781,o19x5486,o19x5404])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0155 : Tree := (.leaf
    [o19x5711,o19x5781,o19x5360,o19x5344,o19x5487])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0156 : Tree := (.leaf
    [o19x5781,o19x5360,o19x5404,o19x5790,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0157 : Tree := (.split [o19x5203, o19x5774, o19x5353,
    o19x5355, o19x5215, o19x5357, o19x5775, o19x5474,
   o19x5760, o19x5773] q19x8f1_part_0153 q19x8f1_part_0154 q19x8f1_part_0155 q19x8f1_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0158 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0159 : Tree := (.leaf [o19x5774,o19x5775,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0160 : Tree := (.leaf
    [o19x5731,o19x5758,o19x5774,o19x5295,o19x5775])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0161 : Tree := (.leaf [o19x5774,o19x5775,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0162 : Tree := (.split [o19x5278, o19x5281, o19x5660,
    o19x5711, o19x5360, o19x5353, o19x5759, o19x5286,
   o19x5760] q19x8f1_part_0158 q19x8f1_part_0159 q19x8f1_part_0160 q19x8f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0163 : Tree := (.leaf [o19x5702, o19x5737, o19x5512,
   o19x5286, o19x5792])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0164 : Tree := (.leaf [o19x5203,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0165 : Tree := (.leaf [o19x5203,o19x5702,o19x5215,o19x5333])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0166 : Tree := (.leaf [o19x5203,o19x5702,o19x5737,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0167 : Tree := (.split [o19x5281, o19x5360, o19x5648,
    o19x5353, o19x5471, o19x5663, o19x5404, o19x5268,
   o19x5293, o19x5791, o19x5474, o19x5773, o19x5684] q19x8f1_part_0163 q19x8f1_part_0164
    q19x8f1_part_0165 q19x8f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0168 : Tree := (.split [o19x5280, o19x5239, o19x5755,
    o19x5657, o19x5768, o19x5282, o19x5274, o19x5769,
   o19x5336, o19x5242, o19x5771, o19x5398, o19x5246, o19x5399, o19x5729, o19x5340, o19x5303,
   o19x5786, o19x5787, o19x5390, o19x5772, o19x5681, o19x5764] q19x8f1_part_0152 q19x8f1_part_0157
    q19x8f1_part_0162 q19x8f1_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0169 : Tree := (.split [o19x5728, o19x5317, o19x5318,
    o19x5724, o19x5715, o19x5265, o19x5319, o19x5661,
   o19x5320, o19x5306, o19x5717, o19x5750, o19x5691, o19x5321, o19x5751, o19x5297, o19x5376,
   o19x5324, o19x5726, o19x5325, o19x5290, o19x5752, o19x5753, o19x5326, o19x5327, o19x5754]
    q19x8f1_part_0105 q19x8f1_part_0126 q19x8f1_part_0147 q19x8f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0170 : Tree := (.leaf [o19x5239, o19x5582, o19x5308,
    o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0171 : Tree := (.leaf [o19x5239,o19x5582,o19x5798,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0172 : Tree := (.leaf [o19x5582,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0173 : Tree := (.leaf
    [o19x5239,o19x5308,o19x5719,o19x5709,o19x5492])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0174 : Tree := (.split [o19x5660, o19x5661,
   o19x5425, o19x5740, o19x5246, o19x5742, o19x5606, o19x5596, o19x5380, o19x5607, o19x5369,
   o19x5391, o19x5726] q19x8f1_part_0170 q19x8f1_part_0171 q19x8f1_part_0172 q19x8f1_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0175 : Tree := (.leaf [o19x5800, o19x5380, o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0176 : Tree := (.leaf
    [o19x5318,o19x5800,o19x5320,o19x5750,o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0177 : Tree := (.leaf [o19x5800,o19x5380,o19x5383])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0178 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0179 : Tree := (.split [o19x5724, o19x5281, o19x5660,
    o19x5661, o19x5373, o19x5606, o19x5798, o19x5709,
   o19x5762] q19x8f1_part_0175 q19x8f1_part_0176 q19x8f1_part_0177 q19x8f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0180 : Tree := (.leaf [o19x5661, o19x5539, o19x5742,
    o19x5391, o19x5424])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0181 : Tree := (.leaf
    [o19x5661,o19x5767,o19x5373,o19x5539,o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0182 : Tree := (.leaf [o19x5784,o19x5539,o19x5742])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0183 : Tree := (.leaf
    [o19x5281,o19x5660,o19x5661,o19x5804,o19x5391,o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0184 : Tree := (.split [o19x5582, o19x5800, o19x5606,
    o19x5801, o19x5432, o19x5596, o19x5380, o19x5798,
   o19x5600, o19x5802] q19x8f1_part_0180 q19x8f1_part_0181 q19x8f1_part_0182 q19x8f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0185 : Tree := (.leaf [o19x5740, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0186 : Tree := (.leaf [o19x5724,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0187 : Tree := (.leaf [o19x5800,o19x5740,o19x5798,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0188 : Tree := (.leaf [o19x5724,o19x5512,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0189 : Tree := (.split [o19x5239, o19x5281, o19x5425,
    o19x5373, o19x5246, o19x5606, o19x5726, o19x5680,
   o19x5709, o19x5799] q19x8f1_part_0185 q19x8f1_part_0186 q19x8f1_part_0187 q19x8f1_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0190 : Tree := (.split [o19x5728, o19x5702, o19x5291,
    o19x5154, o19x5301, o19x5309, o19x5718, o19x5795,
   o19x5689, o19x5244, o19x5796, o19x5431, o19x5593, o19x5663, o19x5763, o19x5664, o19x5797,
   o19x5311, o19x5556, o19x5701, o19x5327, o19x5261, o19x5686] q19x8f1_part_0174 q19x8f1_part_0179
    q19x8f1_part_0184 q19x8f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0191 : Tree := (.leaf [o19x5244, o19x5796, o19x5803,
    o19x5809])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0192 : Tree := (.leaf [o19x5782,o19x5810,o19x5336,o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0193 : Tree := (.leaf
    [o19x5782,o19x5810,o19x5784,o19x5796,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0194 : Tree := (.leaf [o19x5281,o19x5319,o19x5336,o19x5244])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0195 : Tree := (.split [o19x5702,
   o19x5154, o19x5663, o19x5808] q19x8f1_part_0191 q19x8f1_part_0192 q19x8f1_part_0193
    q19x8f1_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0196 : Tree := (.leaf [o19x5702, o19x5716, o19x5784,
   o19x5663])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0197 : Tree := (.leaf [o19x5784,o19x5486])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0198 : Tree := (.leaf
    [o19x5291,o19x5811,o19x5784,o19x5486,o19x5663])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0199 : Tree := (.leaf [o19x5803])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0200 : Tree := (.split [o19x5782, o19x5810, o19x5306,
    o19x5336, o19x5759] q19x8f1_part_0196 q19x8f1_part_0197 q19x8f1_part_0198 q19x8f1_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0201 : Tree := (.leaf [o19x5702, o19x5151, o19x5380,
    o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0202 : Tree := (.leaf [o19x5151,o19x5336,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0203 : Tree := (.leaf [o19x5702,o19x5151,o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0204 : Tree := (.leaf [o19x5702,o19x5336,o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0205 : Tree := (.split [o19x5291, o19x5811, o19x5782,
    o19x5810, o19x5784, o19x5689, o19x5242, o19x5663] q19x8f1_part_0201 q19x8f1_part_0202
    q19x8f1_part_0203 q19x8f1_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0206 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0209 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0210 : Tree := (.split [o19x5702, o19x5319, o19x5782,
    o19x5716, o19x5306, o19x5336, o19x5759, o19x5812] q19x8f1_part_0206 q19x8f1_part_0207
    q19x8f1_part_0208 q19x8f1_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0211 : Tree := (.split [o19x5728, o19x5318, o19x5724,
    o19x5661, o19x5767, o19x5301, o19x5351, o19x5320,
   o19x5344, o19x5373, o19x5750, o19x5763, o19x5783, o19x5805, o19x5806, o19x5798, o19x5375,
   o19x5726, o19x5761, o19x5349, o19x5762, o19x5290, o19x5752, o19x5807] q19x8f1_part_0195
    q19x8f1_part_0200 q19x8f1_part_0205 q19x8f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0212 : Tree := (.leaf [o19x5742, o19x5606, o19x5596])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0213 : Tree := (.leaf
    [o19x5318,o19x5767,o19x5320,o19x5151,o19x5373,o19x5750,o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0214 : Tree := (.leaf
    [o19x5318,o19x5586,o19x5767,o19x5320,o19x5151,o19x5606,o19x5596,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0215 : Tree := (.leaf
    [o19x5724,o19x5767,o19x5373,o19x5606,o19x5596,o19x5375,o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0216 : Tree := (.split [o19x5582, o19x5784,
   o19x5800, o19x5180, o19x5718, o19x5795, o19x5539, o19x5593, o19x5664, o19x5385, o19x5311]
    q19x8f1_part_0212 q19x8f1_part_0213 q19x8f1_part_0214 q19x8f1_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0217 : Tree := (.leaf [o19x5385, o19x5145, o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0219 : Tree := (.leaf [o19x5385,o19x5145,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0220 : Tree := (.leaf [o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0221 : Tree := (.split [o19x5318, o19x5724, o19x5782,
    o19x5767, o19x5810, o19x5784, o19x5320, o19x5151,
   o19x5750] q19x8f1_part_0217 q19x8f1_part_0218 q19x8f1_part_0219 q19x8f1_part_0220)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0222 : Tree := (.leaf [o19x5664])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0226 : Tree := (.split [o19x5318, o19x5724, o19x5586,
    o19x5767, o19x5784, o19x5320, o19x5151, o19x5750,
   o19x5385, o19x5145, o19x5311, o19x5426] q19x8f1_part_0222 q19x8f1_part_0223 q19x8f1_part_0224
    q19x8f1_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0227 : Tree := (.leaf [o19x5664, o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0229 : Tree := (.leaf [o19x5151,o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0230 : Tree := (.leaf [o19x5664,o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0231 : Tree := (.split [o19x5318, o19x5724, o19x5661,
    o19x5767, o19x5800, o19x5320, o19x5373, o19x5750,
   o19x5385, o19x5803, o19x5808, o19x5383] q19x8f1_part_0227 q19x8f1_part_0228 q19x8f1_part_0229
    q19x8f1_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0232 : Tree := (.split [o19x5728, o19x5702, o19x5291,
    o19x5154, o19x5136, o19x5301, o19x5344, o19x5309,
   o19x5689, o19x5796, o19x5741, o19x5663, o19x5763, o19x5801, o19x5797, o19x5783, o19x5380,
   o19x5798, o19x5600, o19x5761, o19x5762, o19x5327, o19x5802] q19x8f1_part_0216 q19x8f1_part_0221
    q19x8f1_part_0226 q19x8f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0233 : Tree := (.leaf [o19x5154, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0234 : Tree := (.leaf [o19x5728,o19x5154,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0235 : Tree := (.leaf [o19x5728,o19x5154,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0236 : Tree := (.leaf [o19x5292,o19x5300,o19x5388])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0237 : Tree := (.split [o19x5132, o19x5319, o19x5796,
    o19x5512, o19x5593, o19x5246, o19x5311, o19x5259] q19x8f1_part_0233 q19x8f1_part_0234
    q19x8f1_part_0235 q19x8f1_part_0236)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0238 : Tree := (.leaf [o19x5725])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0239 : Tree := (.leaf [o19x5336,o19x5729,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0240 : Tree := (.leaf [o19x5336,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0241 : Tree := (.leaf [o19x5725,o19x5729,o19x5759])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0242 : Tree := (.split [o19x5728, o19x5318, o19x5319,
    o19x5320, o19x5750, o19x5375, o19x5761, o19x5762] q19x8f1_part_0238 q19x8f1_part_0239
    q19x8f1_part_0240 q19x8f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0243 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0244 : Tree := (.leaf [o19x5318,o19x5319,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0245 : Tree := (.leaf [o19x5318,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0246 : Tree := (.leaf [o19x5318,o19x5319,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0247 : Tree := (.split [o19x5728, o19x5154, o19x5320,
    o19x5796, o19x5750, o19x5593, o19x5798, o19x5762] q19x8f1_part_0243 q19x8f1_part_0244
    q19x8f1_part_0245 q19x8f1_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0248 : Tree := (.leaf [o19x5721, o19x5311, o19x5761,
    o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0249 : Tree := (.leaf
    [o19x5318,o19x5755,o19x5729,o19x5375,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0250 : Tree := (.leaf
    [o19x5318,o19x5320,o19x5796,o19x5593,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0251 : Tree := (.leaf [o19x5238,o19x5729,o19x5721])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0252 : Tree := (.split [o19x5728, o19x5319, o19x5717,
    o19x5292, o19x5725, o19x5512, o19x5246, o19x5388] q19x8f1_part_0248 q19x8f1_part_0249
    q19x8f1_part_0250 q19x8f1_part_0251)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0253 : Tree := (.split [o19x5239, o19x5702, o19x5724,
    o19x5291, o19x5281, o19x5660, o19x5661, o19x5716,
   o19x5373, o19x5718, o19x5689, o19x5244, o19x5363, o19x5247, o19x5286, o19x5332, o19x5695,
   o19x5813, o19x5276, o19x5726, o19x5709, o19x5290, o19x5752, o19x5799, o19x5814] q19x8f1_part_0237
    q19x8f1_part_0242 q19x8f1_part_0247 q19x8f1_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0254 : Tree := (.split [o19x5280, o19x5278, o19x5731,
    o19x5723, o19x5715, o19x5708, o19x5265, o19x5758,
   o19x5662, o19x5240, o19x5360, o19x5295, o19x5245, o19x5669, o19x5670, o19x5348, o19x5268,
   o19x5694, o19x5287, o19x5256, o19x5772, o19x5312, o19x5732, o19x5710, o19x5793, o19x5794]
    q19x8f1_part_0190 q19x8f1_part_0211 q19x8f1_part_0232 q19x8f1_part_0253)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0255 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0257 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0259 : Tree := (.split [o19x5263, o19x5660, o19x5661,
   o19x5241, o19x5270, o19x5316, o19x5748] q19x8f1_part_0255 q19x8f1_part_0256 q19x8f1_part_0257
    q19x8f1_part_0258)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0260 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0261 : Tree := (.leaf [o19x5824,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0262 : Tree := (.leaf [o19x5209,o19x5708,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0263 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0264 : Tree := (.split
    [o19x5728,o19x5660,o19x5715,o19x5398,o19x5726,o19x5709] q19x8f1_part_0260 q19x8f1_part_0261
    q19x8f1_part_0262 q19x8f1_part_0263)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0265 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0266 : Tree := (.leaf [o19x5734])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0267 : Tree := (.leaf [o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0269 : Tree := (.split
    [o19x5263,o19x5660,o19x5661,o19x5241,o19x5270,o19x5286,o19x5709] q19x8f1_part_0265
    q19x8f1_part_0266 q19x8f1_part_0267 q19x8f1_part_0268)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0270 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0271 : Tree := (.leaf [o19x5241,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0272 : Tree := (.leaf [o19x5728,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0273 : Tree := (.leaf [o19x5660,o19x5398])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0274 : Tree := (.split
    [o19x5263,o19x5661,o19x5270,o19x5316,o19x5709] q19x8f1_part_0270 q19x8f1_part_0271
    q19x8f1_part_0272 q19x8f1_part_0273)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0275 : Tree := (.split [o19x5714, o19x5239, o19x5622,
    o19x5687, o19x5264, o19x5319, o19x5292,
   o19x5795, o19x5243, o19x5395, o19x5283, o19x5744, o19x5821, o19x5245, o19x5822, o19x5823,
   o19x5665, o19x5670, o19x5155, o19x5722, o19x5252, o19x5736, o19x5695, o19x5646, o19x5294,
   o19x5747, o19x5519, o19x5684, o19x5507, o19x5396] q19x8f1_part_0259 q19x8f1_part_0264
    q19x8f1_part_0269 q19x8f1_part_0274)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0276 : Tree := (.leaf [o19x5660, o19x5826, o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0277 : Tree := (.leaf [o19x5318,o19x5751,o19x5778,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0278 : Tree := (.leaf [o19x5318,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0279 : Tree := (.leaf [o19x5189,o19x5826,o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0280 : Tree := (.split [o19x5714, o19x5687, o19x5264,
    o19x5795, o19x5155, o19x5825, o19x5286,
   o19x5447, o19x5519] q19x8f1_part_0276 q19x8f1_part_0277 q19x8f1_part_0278 q19x8f1_part_0279)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0281 : Tree := (.leaf [o19x5714, o19x5155, o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0282 : Tree := (.leaf [o19x5714,o19x5280,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0283 : Tree := (.leaf
    [o19x5280,o19x5512,o19x5404,o19x5268,o19x5286,o19x5786,o19x5792])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0284 : Tree := (.leaf [o19x5714,o19x5643,o19x5543,o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0285 : Tree := (.split [o19x5318, o19x5769, o19x5471,
    o19x5771, o19x5751, o19x5297, o19x5825, o19x5778,
   o19x5474, o19x5827, o19x5826, o19x5548] q19x8f1_part_0281 q19x8f1_part_0282 q19x8f1_part_0283
    q19x8f1_part_0284)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0286 : Tree := (.leaf [o19x5660, o19x5708, o19x5243,
    o19x5155, o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0287 : Tree := (.leaf
    [o19x5317,o19x5660,o19x5471,o19x5771,o19x5827])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0288 : Tree := (.leaf
    [o19x5317,o19x5660,o19x5708,o19x5471,o19x5771])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0289 : Tree := (.leaf [o19x5714,o19x5155,o19x5825,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0290 : Tree := (.split [o19x5318, o19x5769, o19x5719,
    o19x5512, o19x5268, o19x5751, o19x5297, o19x5286,
   o19x5792, o19x5519, o19x5548] q19x8f1_part_0286 q19x8f1_part_0287 q19x8f1_part_0288
    q19x8f1_part_0289)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0291 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0292 : Tree := (.leaf [o19x5189,o19x5543,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0293 : Tree := (.leaf [o19x5189,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0294 : Tree := (.leaf [o19x5189,o19x5751,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0295 : Tree := (.split [o19x5714, o19x5318, o19x5687,
    o19x5155, o19x5825, o19x5778, o19x5519, o19x5826] q19x8f1_part_0291 q19x8f1_part_0292
    q19x8f1_part_0293 q19x8f1_part_0294)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0296 : Tree := (.split [o19x5728, o19x5239, o19x5645,
    o19x5724, o19x5657, o19x5715, o19x5265, o19x5319,
   o19x5737, o19x5768, o19x5282, o19x5308, o19x5353, o19x5398, o19x5399, o19x5401, o19x5303,
   o19x5321, o19x5252, o19x5646, o19x5726, o19x5326, o19x5684, o19x5764, o19x5641, o19x5647,
   o19x5757] q19x8f1_part_0280 q19x8f1_part_0285 q19x8f1_part_0290 q19x8f1_part_0295)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0297 : Tree := (.leaf [o19x5714, o19x5659, o19x5662,
    o19x5502])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0298 : Tree := (.leaf
    [o19x5828,o19x5155,o19x5268,o19x5764,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0299 : Tree := (.leaf
    [o19x5659,o19x5662,o19x5268,o19x5721,o19x5440])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0300 : Tree := (.leaf [o19x5714,o19x5155,o19x5507,o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0301 : Tree := (.split [o19x5278, o19x5687, o19x5264,
    o19x5716, o19x5821, o19x5670, o19x5722, o19x5672, o19x5294,
   o19x5684] q19x8f1_part_0297 q19x8f1_part_0298 q19x8f1_part_0299 q19x8f1_part_0300)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0302 : Tree := (.leaf [o19x5317, o19x5716, o19x5305,
    o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0303 : Tree := (.leaf [o19x5317,o19x5318,o19x5657])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0304 : Tree := (.leaf [o19x5317,o19x5318,o19x5716,o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0305 : Tree := (.leaf
    [o19x5318,o19x5657,o19x5716,o19x5155,o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0306 : Tree := (.split [o19x5278, o19x5398, o19x5401,
    o19x5766, o19x5303, o19x5268, o19x5297, o19x5646,
   o19x5684, o19x5764, o19x5647] q19x8f1_part_0302 q19x8f1_part_0303 q19x8f1_part_0304
    q19x8f1_part_0305)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0307 : Tree := (.leaf [o19x5280,
   o19x5659, o19x5662, o19x5305, o19x5244, o19x5670, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0308 : Tree := (.leaf
    [o19x5318,o19x5401,o19x5670,o19x5297,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0309 : Tree := (.leaf
    [o19x5280,o19x5659,o19x5662,o19x5244,o19x5670,o19x5376])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0310 : Tree := (.leaf [o19x5305,o19x5670,o19x5684,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0311 : Tree := (.split [o19x5317, o19x5278, o19x5716,
    o19x5247, o19x5722, o19x5268, o19x5672] q19x8f1_part_0307 q19x8f1_part_0308 q19x8f1_part_0309
    q19x8f1_part_0310)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0312 : Tree := (.leaf [o19x5821])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0314 : Tree := (.leaf [o19x5821])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0315 : Tree := (.leaf [o19x5396])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0316 : Tree := (.split [o19x5714, o19x5687, o19x5264,
    o19x5398, o19x5303, o19x5155, o19x5722, o19x5825,
   o19x5294, o19x5684, o19x5764, o19x5757] q19x8f1_part_0312 q19x8f1_part_0313 q19x8f1_part_0314
    q19x8f1_part_0315)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0317 : Tree := (.split [o19x5728, o19x5239, o19x5645,
    o19x5724, o19x5660, o19x5715, o19x5708, o19x5265,
   o19x5319, o19x5661, o19x5282, o19x5240, o19x5292, o19x5788, o19x5243, o19x5719, o19x5512,
   o19x5399, o19x5286, o19x5726, o19x5709, o19x5734, o19x5682, o19x5519, o19x5326] q19x8f1_part_0301
    q19x8f1_part_0306 q19x8f1_part_0311 q19x8f1_part_0316)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0318 : Tree := (.leaf [o19x5263, o19x5660, o19x5661])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0319 : Tree := (.leaf [o19x5189,o19x5248,o19x5499,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0320 : Tree := (.leaf [o19x5263,o19x5265,o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0321 : Tree := (.leaf [o19x5263,o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0322 : Tree := (.split [o19x5824,
   o19x5319, o19x5821, o19x5822, o19x5722, o19x5695, o19x5508, o19x5833, o19x5834] q19x8f1_part_0318
    q19x8f1_part_0319 q19x8f1_part_0320 q19x8f1_part_0321)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0323 : Tree := (.leaf [o19x5728,
   o19x5319, o19x5795, o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0324 : Tree := (.leaf [o19x5728,o19x5319,o19x5321,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0325 : Tree := (.leaf
    [o19x5728,o19x5319,o19x5795,o19x5321,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0326 : Tree := (.leaf [o19x5795,o19x5321,o19x5499,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0327 : Tree := (.split [o19x5189, o19x5239, o19x5373,
    o19x5248, o19x5764, o19x5826, o19x5757] q19x8f1_part_0323 q19x8f1_part_0324 q19x8f1_part_0325
    q19x8f1_part_0326)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0328 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0329 : Tree := (.leaf [o19x5189,o19x5321,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0330 : Tree := (.leaf [o19x5321,o19x5286,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0331 : Tree := (.leaf [o19x5824,o19x5189,o19x5826])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0332 : Tree := (.split
    [o19x5728,o19x5239,o19x5319,o19x5795,o19x5821,o19x5722,o19x5757] q19x8f1_part_0328
    q19x8f1_part_0329 q19x8f1_part_0330 q19x8f1_part_0331)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0333 : Tree := (.leaf [o19x5757, o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0334 : Tree := (.leaf [o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0335 : Tree := (.leaf [o19x5757])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0336 : Tree := (.leaf [o19x5757,o19x5834])
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0337 : Tree := (.split [o19x5824, o19x5189, o19x5239,
    o19x5248, o19x5499, o19x5695, o19x5449, o19x5198,
   o19x5764, o19x5826] q19x8f1_part_0333 q19x8f1_part_0334 q19x8f1_part_0335 q19x8f1_part_0336)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0338 : Tree := (.split [o19x5714, o19x5622, o19x5687,
    o19x5264, o19x5657, o19x5715, o19x5768, o19x5398,
   o19x5245, o19x5408, o19x5399, o19x5829, o19x5275, o19x5830, o19x5558, o19x5303, o19x5831,
   o19x5155, o19x5252, o19x5481, o19x5825, o19x5736, o19x5646, o19x5726, o19x5747, o19x5640,
   o19x5314, o19x5519, o19x5326, o19x5684, o19x5507, o19x5396, o19x5832] q19x8f1_part_0322
    q19x8f1_part_0327 q19x8f1_part_0332 q19x8f1_part_0337)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0339 : Tree := (.split [o19x5702, o19x5238, o19x5281,
    o19x5749, o19x5360, o19x5648, o19x5306, o19x5717,
   o19x5725, o19x5242, o19x5663, o19x5246, o19x5729, o19x5664, o19x5720, o19x5815, o19x5666,
   o19x5703, o19x5505, o19x5217, o19x5251, o19x5797, o19x5296, o19x5789, o19x5816, o19x5332,
   o19x5787, o19x5390, o19x5366, o19x5257, o19x5391, o19x5339, o19x5325, o19x5290, o19x5817,
   o19x5818, o19x5819, o19x5388, o19x5393, o19x5394, o19x5820, o19x5765, o19x5526, o19x5525,
   o19x5262] q19x8f1_part_0275 q19x8f1_part_0296 q19x8f1_part_0317 q19x8f1_part_0338)
/-- Generated certificate helper. -/
noncomputable def q19x8f1_part_0340 : Tree := (.split [] q19x8f1_part_0084 q19x8f1_part_0169
    q19x8f1_part_0254 q19x8f1_part_0339)

/-- Generated certificate tree. -/
noncomputable def q19x8f1 : Tree := q19x8f1_part_0340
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
