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


/-- Subdivision tree `q19x8f2` for the tripleq19x8face2 case. -/
noncomputable def q19x8f2Part0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0001 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0002 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0004 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0005 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0007 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0008 : Tree := (.leaf [o19x5687,o19x5270,o19x5850])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0009 : Tree := (.split [o19x5561, o19x5134, o19x5708,
    o19x5309, o19x5689, o19x5244, o19x5744, o19x5763,
   o19x5249, o19x5596, o19x5233, o19x5671, o19x5276, o19x5849] q19x8f2Part0005 q19x8f2Part0006
    q19x8f2Part0007 q19x8f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0010 : Tree := (.split [o19x5824, o19x5291, o19x5154,
    o19x5586, o19x5137, o19x5740, o19x5419, o19x5269,
   o19x5443, o19x5607, o19x5369, o19x5704, o19x5420, o19x5697, o19x5846, o19x5371, o19x5423,
   o19x5424, o19x5304, o19x5847, o19x5848] q19x8f2Part0002 q19x8f2Part0003 q19x8f2Part0004
    q19x8f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0011 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0012 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0013 : Tree := (.leaf [o19x5592,o19x5847,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0014 : Tree := (.leaf [o19x5592,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0015 : Tree := (.split [o19x5687, o19x5605, o19x5563,
    o19x5585, o19x5135, o19x5114, o19x5229, o19x5588,
   o19x5854, o19x5568, o19x5509, o19x5371] q19x8f2Part0011 q19x8f2Part0012 q19x8f2Part0013
    q19x8f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0016 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0017 : Tree := (.leaf [o19x5563, o19x5585,
   o19x5114, o19x5854, o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0018 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0019 : Tree := (.leaf
    [o19x5856,o19x5854,o19x5596,o19x5304,o19x5847])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0020 : Tree := (.leaf [o19x5854,o19x5665,o19x5521,o19x5847])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0021 : Tree := (.split [o19x5687, o19x5270, o19x5671,
    o19x5371, o19x5855, o19x5849] q19x8f2Part0017 q19x8f2Part0018 q19x8f2Part0019
    q19x8f2Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0022 : Tree := (.leaf [o19x5273, o19x5563, o19x5585,
    o19x5135, o19x5588])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0023 : Tree := (.leaf [o19x5563,o19x5585,o19x5135,o19x5588])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0024 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0025 : Tree := (.leaf [o19x5273,o19x5281,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0026 : Tree := (.split [o19x5687, o19x5605, o19x5114,
    o19x5854, o19x5665, o19x5270, o19x5568, o19x5671,
   o19x5521, o19x5855, o19x5849] q19x8f2Part0022 q19x8f2Part0023 q19x8f2Part0024
    q19x8f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0027 : Tree := (.split [o19x5824, o19x5561, o19x5659,
    o19x5154, o19x5134, o19x5425, o19x5137, o19x5309,
   o19x5689, o19x5427, o19x5594, o19x5851, o19x5667, o19x5152, o19x5269, o19x5607, o19x5852,
   o19x5369, o19x5704, o19x5254, o19x5420, o19x5598, o19x5206, o19x5697, o19x5276, o19x5853]
    q19x8f2Part0015 q19x8f2Part0016 q19x8f2Part0021 q19x8f2Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0028 : Tree := (.split [o19x5263, o19x5688, o19x5133,
    o19x5835, o19x5587, o19x5836, o19x5136,
    o19x5800, o19x5138, o19x5589, o19x5837, o19x5838, o19x5362, o19x5839, o19x5593, o19x5412,
    o19x5413, o19x5176, o19x5595, o19x5840, o19x5414, o19x5841, o19x5365, o19x5204, o19x5316,
    o19x5415, o19x5842, o19x5843, o19x5844, o19x5600, o19x5845, o19x5416, o19x5417, o19x5289,
    o19x5418, o19x5502] q19x8f2Part0000 q19x8f2Part0001 q19x8f2Part0010 q19x8f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0029 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0030 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0031 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0032 : Tree := (.leaf
    [o19x5167,o19x5731,o19x5784,o19x5689,o19x5428])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0033 : Tree := (.leaf [o19x5295,o19x5664,o19x5269,o19x5607])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0034 : Tree := (.split [o19x5864, o19x5561, o19x5688,
    o19x5836, o19x5138, o19x5158, o19x5593, o19x5412, o19x5159,
   o19x5414, o19x5865, o19x5866, o19x5867, o19x5868] q19x8f2Part0030 q19x8f2Part0031
    q19x8f2Part0032 q19x8f2Part0033)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0035 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0036 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0037 : Tree := (.leaf [o19x5317,o19x5689])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0038 : Tree := (.leaf [o19x5689,o19x5412])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0039 : Tree := (.split
    [o19x5167,o19x5864,o19x5731,o19x5115,o19x5836,o19x5784,o19x5867] q19x8f2Part0035
    q19x8f2Part0036 q19x8f2Part0037 q19x8f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0040 : Tree := (.leaf [o19x5864, o19x5561, o19x5115,
    o19x5836, o19x5178])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0041 : Tree := (.leaf [o19x5167,o19x5864,o19x5115,o19x5836])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0042 : Tree := (.leaf
    [o19x5280,o19x5374,o19x5606,o19x5872,o19x5798])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0043 : Tree := (.leaf
    [o19x5864,o19x5561,o19x5606,o19x5840,o19x5865])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0044 : Tree := (.split [o19x5317, o19x5731, o19x5662,
    o19x5784, o19x5138, o19x5241, o19x5180, o19x5733,
   o19x5689, o19x5295, o19x5869, o19x5593, o19x5664, o19x5870, o19x5803, o19x5871, o19x5327,
   o19x5441] q19x8f2Part0040 q19x8f2Part0041 q19x8f2Part0042 q19x8f2Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0045 : Tree := (.leaf [o19x5138, o19x5829,
   o19x5412, o19x5867])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0046 : Tree := (.leaf [o19x5138,o19x5870,o19x5867])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0047 : Tree := (.leaf [o19x5280])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0048 : Tree := (.leaf [o19x5829,o19x5269])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0049 : Tree := (.split [o19x5864, o19x5731, o19x5561,
    o19x5688, o19x5836, o19x5689, o19x5295, o19x5158,
   o19x5664, o19x5865, o19x5873, o19x5428, o19x5312, o19x5868] q19x8f2Part0045 q19x8f2Part0046
    q19x8f2Part0047 q19x8f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0050 : Tree := (.split [o19x5702, o19x5291, o19x5586,
    o19x5727, o19x5835, o19x5856, o19x5589,
   o19x5590, o19x5539, o19x5838, o19x5244, o19x5740, o19x5861, o19x5862, o19x5596, o19x5365,
   o19x5443, o19x5599, o19x5145, o19x5337, o19x5863, o19x5674, o19x5371, o19x5276, o19x5576,
   o19x5146, o19x5732, o19x5556, o19x5424, o19x5847, o19x5848, o19x5849, o19x5438] q19x8f2Part0034
    q19x8f2Part0039 q19x8f2Part0044 q19x8f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0051 : Tree := (.leaf [o19x5864, o19x5782, o19x5836,
    o19x5880])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0052 : Tree := (.leaf [o19x5864,o19x5111,o19x5148,o19x5317])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0053 : Tree := (.leaf [o19x5111,o19x5317,o19x5731,o19x5880])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0054 : Tree := (.leaf
    [o19x5864,o19x5317,o19x5731,o19x5836,o19x5689])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0055 : Tree := (.split [o19x5167,
   o19x5727, o19x5115, o19x5612, o19x5740, o19x5877, o19x5878, o19x5529, o19x5879] q19x8f2Part0051
    q19x8f2Part0052 q19x8f2Part0053 q19x8f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0056 : Tree := (.leaf [o19x5178])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0057 : Tree := (.leaf [o19x5750])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0058 : Tree := (.leaf [o19x5317,o19x5750])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0059 : Tree := (.leaf [o19x5317])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0060 : Tree := (.split [o19x5167, o19x5111, o19x5148,
    o19x5115, o19x5612, o19x5486, o19x5881, o19x5740,
   o19x5185] q19x8f2Part0056 q19x8f2Part0057 q19x8f2Part0058 q19x8f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0061 : Tree := (.leaf [o19x5167, o19x5740, o19x5664])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0062 : Tree := (.leaf [o19x5167,o19x5486,o19x5881,o19x5740])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0063 : Tree := (.leaf [o19x5589,o19x5486,o19x5740])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0064 : Tree := (.leaf [o19x5167,o19x5740,o19x5664])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0065 : Tree := (.split [o19x5111, o19x5317, o19x5731,
    o19x5654, o19x5112, o19x5318, o19x5612, o19x5320,
   o19x5750] q19x8f2Part0061 q19x8f2Part0062 q19x8f2Part0063 q19x8f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0066 : Tree := (.leaf [o19x5167, o19x5115,
   o19x5867])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0067 : Tree := (.leaf [o19x5167,o19x5111,o19x5612])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0068 : Tree := (.leaf [o19x5278,o19x5612,o19x5395,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0070 : Tree := (.split [o19x5317, o19x5731, o19x5702,
    o19x5727, o19x5662, o19x5138, o19x5589, o19x5689,
   o19x5740, o19x5295, o19x5593, o19x5664, o19x5365, o19x5882] q19x8f2Part0066 q19x8f2Part0067
    q19x8f2Part0068 q19x8f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0071 : Tree := (.split [o19x5728, o19x5291, o19x5586,
    o19x5835, o19x5784, o19x5301, o19x5856, o19x5344,
   o19x5151, o19x5180, o19x5539, o19x5374, o19x5244, o19x5869, o19x5872, o19x5870, o19x5596,
   o19x5874, o19x5798, o19x5443, o19x5184, o19x5599, o19x5145, o19x5146, o19x5732, o19x5875,
   o19x5871, o19x5848, o19x5327, o19x5799, o19x5370, o19x5441, o19x5876] q19x8f2Part0055
    q19x8f2Part0060 q19x8f2Part0065 q19x8f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0072 : Tree := (.leaf [o19x5606, o19x5882])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0073 : Tree := (.leaf [o19x5318,o19x5669,o19x5874])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0074 : Tree := (.leaf [o19x5318,o19x5669,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0075 : Tree := (.leaf [o19x5606,o19x5669])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0076 : Tree := (.split [o19x5733, o19x5740, o19x5664,
    o19x5596, o19x5751, o19x5443,
   o19x5883, o19x5799] q19x8f2Part0072 q19x8f2Part0073 q19x8f2Part0074 q19x8f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0077 : Tree := (.leaf [o19x5612, o19x5797])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0078 : Tree := (.leaf [o19x5612,o19x5348,o19x5443])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0079 : Tree := (.leaf [o19x5612,o19x5797,o19x5348])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0080 : Tree := (.leaf [o19x5797])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0081 : Tree := (.split [o19x5278, o19x5318, o19x5835,
    o19x5320, o19x5750, o19x5669, o19x5874, o19x5751] q19x8f2Part0077 q19x8f2Part0078
    q19x8f2Part0079 q19x8f2Part0080)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0082 : Tree := (.leaf [o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0084 : Tree := (.leaf [o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0085 : Tree := (.leaf [o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0086 : Tree := (.split [o19x5278, o19x5318, o19x5360,
    o19x5320, o19x5750, o19x5664, o19x5797, o19x5669,
   o19x5348, o19x5751] q19x8f2Part0082 q19x8f2Part0083 q19x8f2Part0084 q19x8f2Part0085)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0087 : Tree := (.leaf [o19x5799])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0088 : Tree := (.leaf [o19x5318,o19x5751,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0089 : Tree := (.leaf [o19x5278,o19x5318,o19x5751,o19x5375])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0090 : Tree := (.leaf [o19x5278,o19x5718])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0091 : Tree := (.split
    [o19x5606,o19x5664,o19x5797,o19x5669,o19x5348,o19x5268,o19x5596] q19x8f2Part0087
    q19x8f2Part0088 q19x8f2Part0089 q19x8f2Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0092 : Tree := (.split [o19x5728, o19x5280, o19x5731,
    o19x5702, o19x5291, o19x5662, o19x5749, o19x5784,
   o19x5800, o19x5589, o19x5241, o19x5180, o19x5539, o19x5689, o19x5395, o19x5295, o19x5245,
   o19x5593, o19x5872, o19x5803, o19x5798, o19x5145, o19x5772, o19x5732, o19x5556, o19x5871,
   o19x5327, o19x5793] q19x8f2Part0076 q19x8f2Part0081 q19x8f2Part0086 q19x8f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0093 : Tree := (.leaf [o19x5561, o19x5425, o19x5829,
   o19x5669, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0094 : Tree := (.leaf
    [o19x5561,o19x5586,o19x5169,o19x5865,o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0095 : Tree := (.leaf [o19x5800,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0096 : Tree := (.leaf
    [o19x5561,o19x5425,o19x5829,o19x5669,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0097 : Tree := (.split [o19x5180, o19x5718, o19x5590,
   o19x5795, o19x5539, o19x5443, o19x5607, o19x5679] q19x8f2Part0093 q19x8f2Part0094
    q19x8f2Part0095 q19x8f2Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0098 : Tree := (.leaf [o19x5727, o19x5718, o19x5590,
    o19x5795])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0099 : Tree := (.leaf [o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0100 : Tree := (.leaf [o19x5669,o19x5686])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0101 : Tree := (.leaf [o19x5718,o19x5590,o19x5795])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0102 : Tree := (.split [o19x5586, o19x5784, o19x5180,
    o19x5539, o19x5798, o19x5443, o19x5145, o19x5871] q19x8f2Part0098 q19x8f2Part0099
    q19x8f2Part0100 q19x8f2Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0103 : Tree := (.leaf [o19x5784, o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0104 : Tree := (.leaf [o19x5784,o19x5145,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0105 : Tree := (.leaf [o19x5278,o19x5784,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0106 : Tree := (.leaf [o19x5278,o19x5391])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0107 : Tree := (.split [o19x5800, o19x5360, o19x5180,
    o19x5718, o19x5795, o19x5539, o19x5669, o19x5348,
   o19x5798, o19x5686] q19x8f2Part0103 q19x8f2Part0104 q19x8f2Part0105 q19x8f2Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0108 : Tree := (.leaf [o19x5263,
   o19x5688, o19x5425])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0109 : Tree := (.leaf [o19x5800,o19x5590,o19x5539])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0110 : Tree := (.leaf [o19x5425,o19x5539])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0111 : Tree := (.leaf [o19x5425,o19x5308])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0112 : Tree := (.split [o19x5360, o19x5180, o19x5718,
    o19x5829, o19x5669, o19x5607, o19x5391] q19x8f2Part0108 q19x8f2Part0109 q19x8f2Part0110
    q19x8f2Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0113 : Tree := (.split [o19x5728, o19x5280, o19x5731,
    o19x5702, o19x5291, o19x5715, o19x5265, o19x5662,
   o19x5733, o19x5689, o19x5244, o19x5740, o19x5295, o19x5245, o19x5593, o19x5606, o19x5664,
   o19x5797, o19x5596, o19x5312, o19x5556, o19x5327] q19x8f2Part0097 q19x8f2Part0102
    q19x8f2Part0107 q19x8f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0114 : Tree := (.split [o19x5368, o19x5582, o19x5583,
    o19x5154, o19x5708, o19x5240, o19x5136, o19x5309,
   o19x5362, o19x5796, o19x5430, o19x5744, o19x5741, o19x5663, o19x5742, o19x5763, o19x5801,
   o19x5249, o19x5419, o19x5432, o19x5385, o19x5380, o19x5857, o19x5420, o19x5434, o19x5415,
   o19x5311, o19x5792, o19x5858, o19x5258, o19x5843, o19x5738, o19x5540, o19x5859, o19x5600,
   o19x5422, o19x5426, o19x5349, o19x5710, o19x5608, o19x5313, o19x5304, o19x5860, o19x5435,
   o19x5436] q19x8f2Part0050 q19x8f2Part0071 q19x8f2Part0092 q19x8f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0115 : Tree := (.leaf [o19x5605, o19x5281, o19x5137,
    o19x5141, o19x5568,
   o19x5853])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0116 : Tree := (.leaf
    [o19x5605,o19x5281,o19x5137,o19x5141,o19x5192,o19x5674,o19x5853])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0117 : Tree := (.leaf [o19x5703,o19x5894,o19x5674])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0118 : Tree := (.leaf [o19x5605,o19x5281,o19x5141,o19x5674])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0119 : Tree := (.split [o19x5273, o19x5243,
   o19x5839, o19x5851, o19x5854, o19x5665, o19x5595, o19x5414, o19x5451, o19x5509, o19x5521,
   o19x5891, o19x5892, o19x5893] q19x8f2Part0115 q19x8f2Part0116 q19x8f2Part0117
    q19x8f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0120 : Tree := (.leaf [o19x5273, o19x5835, o19x5137,
    o19x5521,
   o19x5853, o19x5892])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0121 : Tree := (.leaf
    [o19x5835,o19x5137,o19x5800,o19x5371,o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0122 : Tree := (.leaf
    [o19x5137,o19x5664,o19x5665,o19x5703,o19x5311,o19x5894,o19x5892])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0123 : Tree := (.leaf
    [o19x5273,o19x5665,o19x5693,o19x5703,o19x5894,o19x5892])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0124 : Tree := (.split [o19x5702, o19x5856, o19x5839,
    o19x5851, o19x5596, o19x5414, o19x5443, o19x5895,
   o19x5843, o19x5674, o19x5847, o19x5896] q19x8f2Part0120 q19x8f2Part0121 q19x8f2Part0122
    q19x8f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0125 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0126 : Tree := (.leaf [o19x5851,o19x5443])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0127 : Tree := (.leaf [o19x5248,o19x5250,o19x5816])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0128 : Tree := (.leaf [o19x5661,o19x5851,o19x5250])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0129 : Tree := (.split [o19x5702, o19x5265, o19x5664,
    o19x5665, o19x5693, o19x5703, o19x5252, o19x5596,
   o19x5414, o19x5311, o19x5894, o19x5391, o19x5674, o19x5892, o19x5681, o19x5896] q19x8f2Part0125
    q19x8f2Part0126 q19x8f2Part0127 q19x8f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0130 : Tree := (.leaf [o19x5281, o19x5839, o19x5854,
    o19x5894, o19x5521])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0131 : Tree := (.leaf
    [o19x5854,o19x5703,o19x5596,o19x5414,o19x5311,o19x5894,o19x5521])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0132 : Tree := (.leaf
    [o19x5703,o19x5250,o19x5596,o19x5311,o19x5894])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0133 : Tree := (.leaf
    [o19x5703,o19x5250,o19x5596,o19x5311,o19x5894,o19x5521])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0134 : Tree := (.split [o19x5273, o19x5265, o19x5661,
    o19x5243, o19x5851, o19x5665, o19x5693, o19x5451,
   o19x5674, o19x5892, o19x5893] q19x8f2Part0130 q19x8f2Part0131 q19x8f2Part0132
    q19x8f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0135 : Tree := (.split [o19x5824, o19x5561, o19x5659,
    o19x5687,
   o19x5584, o19x5587, o19x5425, o19x5138, o19x5309, o19x5158, o19x5692, o19x5829, o19x5412,
   o19x5413, o19x5815, o19x5176, o19x5667, o19x5152, o19x5159, o19x5268, o19x5270, o19x5841,
   o19x5204, o19x5369, o19x5889, o19x5696, o19x5712, o19x5697, o19x5890, o19x5844, o19x5855,
   o19x5699, o19x5636, o19x5600, o19x5845, o19x5706, o19x5502] q19x8f2Part0119 q19x8f2Part0124
    q19x8f2Part0129 q19x8f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0136 : Tree := (.leaf [o19x5687, o19x5137,
   o19x5839, o19x5419, o19x5270, o19x5808])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0137 : Tree := (.leaf
    [o19x5708,o19x5839,o19x5741,o19x5664,o19x5419,o19x5270,o19x5540])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0138 : Tree := (.leaf
    [o19x5687,o19x5708,o19x5741,o19x5664,o19x5703,o19x5270,o19x5894,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0139 : Tree := (.leaf
    [o19x5687,o19x5137,o19x5664,o19x5703,o19x5270,o19x5894,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0140 : Tree := (.split [o19x5584, o19x5835, o19x5425,
    o19x5138, o19x5851, o19x5413, o19x5815, o19x5176,
   o19x5414, o19x5204, o19x5697, o19x5843, o19x5371, o19x5850] q19x8f2Part0136 q19x8f2Part0137
    q19x8f2Part0138 q19x8f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0141 : Tree := (.leaf [o19x5134, o19x5815, o19x5204,
   o19x5842, o19x5697, o19x5866, o19x5846, o19x5859, o19x5867])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0142 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0143 : Tree := (.leaf [o19x5301, o19x5663, o19x5664,
    o19x5861, o19x5815, o19x5866, o19x5738, o19x5859,
   o19x5867, o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0144 : Tree := (.leaf
    [o19x5301,o19x5663,o19x5664,o19x5815,o19x5204,o19x5850])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0145 : Tree := (.split [o19x5708, o19x5586, o19x5835,
    o19x5138, o19x5741, o19x5413, o19x5176, o19x5419,
   o19x5414, o19x5145, o19x5843, o19x5371, o19x5540] q19x8f2Part0141 q19x8f2Part0142
    q19x8f2Part0143 q19x8f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0146 : Tree := (.leaf [o19x5662, o19x5835, o19x5138,
    o19x5413, o19x5414, o19x5204])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0147 : Tree := (.leaf
    [o19x5368,o19x5835,o19x5138,o19x5414,o19x5859,o19x5678,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0148 : Tree := (.leaf
    [o19x5728,o19x5731,o19x5662,o19x5240,o19x5295,o19x5391,o19x5859,o19x5312,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0149 : Tree := (.leaf
    [o19x5728,o19x5687,o19x5662,o19x5152,o19x5414,o19x5204,o19x5391,o19x5312,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0150 : Tree := (.split [o19x5708, o19x5425, o19x5301,
    o19x5741, o19x5663, o19x5664, o19x5861, o19x5815,
   o19x5667, o19x5703, o19x5419, o19x5672, o19x5843, o19x5371, o19x5738, o19x5636] q19x8f2Part0146
    q19x8f2Part0147 q19x8f2Part0148 q19x8f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0151 : Tree := (.leaf [o19x5584, o19x5252, o19x5892])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0152 : Tree := (.leaf [o19x5708,o19x5741,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0153 : Tree := (.leaf
    [o19x5708,o19x5741,o19x5419,o19x5250,o19x5672,o19x5259])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0154 : Tree := (.leaf
    [o19x5584,o19x5711,o19x5741,o19x5250,o19x5259,o19x5681])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0155 : Tree := (.split [o19x5687, o19x5662, o19x5425,
    o19x5301, o19x5663, o19x5664, o19x5413, o19x5815,
   o19x5176, o19x5693, o19x5667, o19x5703, o19x5152, o19x5270, o19x5414, o19x5204, o19x5391,
   o19x5636] q19x8f2Part0151 q19x8f2Part0152 q19x8f2Part0153 q19x8f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0156 : Tree := (.split [o19x5824, o19x5702, o19x5561,
    o19x5372, o19x5587, o19x5136, o19x5856, o19x5589,
   o19x5309, o19x5740, o19x5158, o19x5692, o19x5742, o19x5739, o19x5159, o19x5596, o19x5443,
   o19x5369, o19x5857, o19x5895, o19x5889, o19x5420, o19x5311, o19x5674, o19x5452, o19x5421,
   o19x5600, o19x5422, o19x5706, o19x5424, o19x5304, o19x5847, o19x5896, o19x5502, o19x5848]
    q19x8f2Part0140 q19x8f2Part0145 q19x8f2Part0150 q19x8f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0157 : Tree := (.leaf [o19x5660, o19x5413, o19x5204])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0158 : Tree := (.leaf [o19x5136,o19x5738])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0159 : Tree := (.leaf [o19x5660,o19x5136,o19x5738,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0160 : Tree := (.leaf [o19x5239,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0161 : Tree := (.split [o19x5824,
   o19x5561, o19x5687, o19x5152, o19x5250, o19x5252, o19x5270, o19x5260, o19x5636, o19x5845,
   o19x5706, o19x5681, o19x5502, o19x5848] q19x8f2Part0157 q19x8f2Part0158 q19x8f2Part0159
    q19x8f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0162 : Tree := (.leaf [o19x5824, o19x5250, o19x5252,
    o19x5270])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0163 : Tree := (.leaf [o19x5280,o19x5731,o19x5240])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0164 : Tree := (.leaf [o19x5280,o19x5731,o19x5240])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0165 : Tree := (.leaf [o19x5280,o19x5731])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0166 : Tree := (.split [o19x5728, o19x5561, o19x5708,
    o19x5443, o19x5636, o19x5312, o19x5422, o19x5732,
   o19x5424, o19x5868, o19x5848] q19x8f2Part0162 q19x8f2Part0163 q19x8f2Part0164
    q19x8f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0167 : Tree := (.leaf [o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0168 : Tree := (.leaf [o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0170 : Tree := (.leaf [o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0171 : Tree := (.split [o19x5728, o19x5280, o19x5239,
    o19x5731, o19x5561, o19x5708, o19x5240, o19x5312] q19x8f2Part0167 q19x8f2Part0168
    q19x8f2Part0169 q19x8f2Part0170)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0172 : Tree := (.leaf [o19x5845, o19x5706])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0173 : Tree := (.leaf [o19x5280,o19x5731,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0174 : Tree := (.leaf
    [o19x5280,o19x5731,o19x5708,o19x5695,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0175 : Tree := (.leaf [o19x5280,o19x5691,o19x5695,o19x5675])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0176 : Tree := (.split [o19x5239, o19x5561, o19x5687,
    o19x5660, o19x5661, o19x5240, o19x5250, o19x5270,
   o19x5738, o19x5677, o19x5636, o19x5681, o19x5502] q19x8f2Part0172 q19x8f2Part0173
    q19x8f2Part0174 q19x8f2Part0175)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0177 : Tree := (.split [o19x5702, o19x5659, o19x5715,
    o19x5265, o19x5662, o19x5711, o19x5425, o19x5301,
   o19x5309, o19x5689, o19x5244, o19x5796, o19x5740, o19x5741, o19x5245, o19x5663, o19x5692,
   o19x5742, o19x5829, o19x5664, o19x5248, o19x5815, o19x5693, o19x5667, o19x5739, o19x5703,
   o19x5419, o19x5797, o19x5669, o19x5596, o19x5696, o19x5311, o19x5672, o19x5391, o19x5259,
   o19x5674, o19x5452, o19x5897, o19x5678, o19x5679, o19x5710, o19x5304] q19x8f2Part0161
    q19x8f2Part0166 q19x8f2Part0171 q19x8f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0178 : Tree := (.leaf [o19x5739, o19x5521])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0179 : Tree := (.leaf [o19x5739])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0180 : Tree := (.leaf [o19x5239,o19x5259,o19x5260])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0181 : Tree := (.leaf [o19x5239,o19x5259,o19x5260])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0182 : Tree := (.split [o19x5273, o19x5584, o19x5691,
    o19x5413, o19x5176, o19x5204, o19x5454] q19x8f2Part0178 q19x8f2Part0179 q19x8f2Part0180
    q19x8f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0183 : Tree := (.leaf [o19x5584, o19x5138, o19x5691,
    o19x5176,
   o19x5204, o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0184 : Tree := (.leaf
    [o19x5584,o19x5138,o19x5691,o19x5176,o19x5204,o19x5260,o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0185 : Tree := (.leaf
    [o19x5239,o19x5711,o19x5691,o19x5419,o19x5672,o19x5677,o19x5845])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0186 : Tree := (.leaf
    [o19x5239,o19x5584,o19x5240,o19x5691,o19x5675,o19x5260])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0187 : Tree := (.split [o19x5413, o19x5739, o19x5259,
    o19x5896] q19x8f2Part0183 q19x8f2Part0184 q19x8f2Part0185 q19x8f2Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0188 : Tree := (.leaf [o19x5739])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0189 : Tree := (.leaf [o19x5739,o19x5897,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0190 : Tree := (.leaf [o19x5739,o19x5897,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0192 : Tree := (.split [o19x5239, o19x5711, o19x5240,
    o19x5691, o19x5419, o19x5695, o19x5672, o19x5259,
   o19x5675, o19x5677] q19x8f2Part0188 q19x8f2Part0189 q19x8f2Part0190 q19x8f2Part0191)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0193 : Tree := (.leaf [o19x5584,
   o19x5413, o19x5672, o19x5464, o19x5707])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0194 : Tree := (.leaf [o19x5584,o19x5413])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0195 : Tree := (.leaf [o19x5711,o19x5419,o19x5672])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0196 : Tree := (.leaf
    [o19x5584,o19x5672,o19x5464,o19x5294,o19x5707])
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0197 : Tree := (.split [o19x5239, o19x5273, o19x5691,
    o19x5695, o19x5259, o19x5675, o19x5260] q19x8f2Part0193 q19x8f2Part0194 q19x8f2Part0195
    q19x8f2Part0196)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0198 : Tree := (.split [o19x5209, o19x5702, o19x5561,
    o19x5659, o19x5687, o19x5660, o19x5265, o19x5661,
   o19x5662, o19x5425, o19x5589, o19x5309, o19x5663, o19x5692, o19x5664, o19x5665, o19x5693,
   o19x5667, o19x5703, o19x5152, o19x5250, o19x5268, o19x5596, o19x5270, o19x5369, o19x5696,
   o19x5311, o19x5697, o19x5698, o19x5391, o19x5674, o19x5699, o19x5636, o19x5706, o19x5681,
   o19x5502] q19x8f2Part0182 q19x8f2Part0187 q19x8f2Part0192 q19x8f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0199 : Tree := (.split [o19x5263, o19x5154, o19x5688,
    o19x5884, o19x5169, o19x5553, o19x5362, o19x5821,
   o19x5593, o19x5763, o19x5822, o19x5249, o19x5862, o19x5528, o19x5269, o19x5365, o19x5607,
   o19x5865, o19x5704, o19x5694, o19x5449, o19x5885, o19x5671, o19x5705, o19x5256, o19x5276,
   o19x5428, o19x5886, o19x5887, o19x5700, o19x5450, o19x5417, o19x5875, o19x5426, o19x5701,
   o19x5504, o19x5418, o19x5888, o19x5849] q19x8f2Part0135 q19x8f2Part0156 q19x8f2Part0177
    q19x8f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x8f2Part0200 : Tree := (.split [] q19x8f2Part0028 q19x8f2Part0029
    q19x8f2Part0114 q19x8f2Part0199)

/-- Generated certificate tree. -/
noncomputable def q19x8f2 : Tree := q19x8f2Part0200
theorem okq19x8f2 : (covered 19 dirs19 (4, 0, 4) (0, 1, 0) (1, 0, 1) q19x8f2 |||
  (sunMask% [
      "4z76/288z14/4400008z89/4z32/60180004020020060000000080002z13/90000000800c00000",
      "000c8000000004844z19/41080004z50/8181580000003240cc8z10/a804000040080002010000",
      "02z23/290000001800000108z30/102cz16/bz11/80102z10/2800000010000000004z31/14z18",
      "/12000000001011z309/8z39/8000400000004z35/200000000010000000004z26/c0008000000",
      "0010620c430080000002z153/120002z45/402z28/1z38/1z90/201004z42/4400008z319/2010",
      "00002z554/112000022280004d0000000200001z26/8000001000000001z31/202000004000000",
      "050062z154/288z12/260000040000000002z15/az14/899000410000200008001z26/20000000",
      "0142000042004z134/8z94/8z426/6c000163z492/82z100/4z93/400002z69/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
