/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x7f4` for the tripleq19x7face4 case. -/
noncomputable def q19x7f4_part_0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0005 : Tree := (.split [o19x5149, o19x5157, o19x766,
    o19x5136, o19x5117, o19x5155, o19x5123, o19x1574,
   o19x5503] q19x7f4_part_0001 q19x7f4_part_0002 q19x7f4_part_0003 q19x7f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0007 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0008 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0009 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0010 : Tree := (.split
    [o19x5263,o19x5136,o19x1428,o19x1574,o19x5437,o19x1233] q19x7f4_part_0006 q19x7f4_part_0007
    q19x7f4_part_0008 q19x7f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0011 : Tree := (.leaf [o19x766,o19x5117,o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0012 : Tree := (.leaf [o19x5273,o19x766])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0013 : Tree := (.leaf [o19x5273,o19x1422,o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0014 : Tree := (.leaf [o19x5273,o19x1422])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0015 : Tree := (.split
    [o19x5149,o19x5157,o19x1180,o19x5155,o19x1574] q19x7f4_part_0011 q19x7f4_part_0012
    q19x7f4_part_0013 q19x7f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0016 : Tree := (.split [o19x811, o19x814,
    o19x5154, o19x5113, o19x888, o19x5133, o19x763, o19x5135, o19x1440, o19x5425, o19x5138,
    o19x768, o19x823, o19x5140, o19x1060, o19x1035, o19x775, o19x1064, o19x5176, o19x5501,
    o19x5126, o19x1589, o19x1606, o19x5502, o19x1463, o19x1577] q19x7f4_part_0000 q19x7f4_part_0005
    q19x7f4_part_0010 q19x7f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0017 : Tree := (.leaf [o19x5176, o19x831])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0018 : Tree := (.leaf [o19x891,o19x831,o19x1180])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0019 : Tree := (.leaf
    [o19x5273,o19x5154,o19x5176,o19x1180,o19x5503])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0020 : Tree := (.leaf [o19x5273,o19x5176,o19x1180])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0021 : Tree := (.split [o19x5111, o19x814, o19x763, o19x766,
   o19x1440, o19x5117, o19x823, o19x1463] q19x7f4_part_0017 q19x7f4_part_0018 q19x7f4_part_0019
    q19x7f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0022 : Tree := (.leaf [o19x814, o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0023 : Tree := (.leaf [o19x814,o19x1058,o19x5177])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0024 : Tree := (.leaf [o19x814,o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0025 : Tree := (.leaf [o19x1058])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0026 : Tree := (.split [o19x811, o19x969, o19x763, o19x766,
    o19x5150, o19x1180, o19x5146, o19x1053] q19x7f4_part_0022 q19x7f4_part_0023 q19x7f4_part_0024
    q19x7f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0027 : Tree := (.leaf [o19x5154,o19x766,o19x1463])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0028 : Tree := (.leaf [o19x766,o19x891])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0029 : Tree := (.leaf [o19x5154,o19x1422,o19x1463])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0030 : Tree := (.leaf [o19x5154,o19x891])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0031 : Tree := (.split
    [o19x811,o19x5273,o19x814,o19x1440,o19x5176,o19x1180] q19x7f4_part_0027 q19x7f4_part_0028
    q19x7f4_part_0029 q19x7f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0032 : Tree := (.leaf [o19x811, o19x814, o19x5176])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0033 : Tree := (.leaf [o19x811,o19x763,o19x1058,o19x5217])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0034 : Tree := (.leaf [o19x811,o19x814,o19x1058,o19x5176])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0035 : Tree := (.leaf
    [o19x814,o19x1058,o19x5176,o19x5217,o19x5482])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0036 : Tree := (.split [o19x969, o19x5190, o19x1440,
    o19x5150, o19x1405, o19x5117, o19x5243, o19x5505,
   o19x1530] q19x7f4_part_0032 q19x7f4_part_0033 q19x7f4_part_0034 q19x7f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0037 : Tree := (.split [o19x5113, o19x888, o19x5133,
    o19x5149, o19x5157, o19x5135, o19x971, o19x818, o19x5137,
   o19x768, o19x5140, o19x770, o19x1060, o19x1061, o19x775, o19x1064, o19x5224, o19x5155,
   o19x5501, o19x892, o19x5123, o19x1574, o19x1526, o19x858, o19x5206, o19x1068, o19x1446,
   o19x1589, o19x1606, o19x5504, o19x1485] q19x7f4_part_0021 q19x7f4_part_0026 q19x7f4_part_0031
    q19x7f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0038 : Tree := (.leaf [o19x5263, o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0039 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0040 : Tree := (.leaf [o19x1463])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0041 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0042 : Tree := (.leaf [o19x1584])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0043 : Tree := (.split
    [o19x768,o19x5302,o19x5155,o19x1050,o19x5501] q19x7f4_part_0039 q19x7f4_part_0040
    q19x7f4_part_0041 q19x7f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0044 : Tree := (.leaf [o19x5263,o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0045 : Tree := (.leaf
    [o19x1005,o19x1362,o19x1318,o19x5270,o19x5507,o19x5508])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0046 : Tree := (.split [o19x811, o19x1188, o19x5273, o19x814,
    o19x5154, o19x5264, o19x5135, o19x1169, o19x5115,
   o19x1440, o19x5425, o19x1174, o19x1035, o19x5176, o19x5269, o19x1574, o19x5428, o19x5502,
   o19x1577, o19x5506] q19x7f4_part_0038 q19x7f4_part_0043 q19x7f4_part_0044 q19x7f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0049 : Tree := (.leaf [o19x1188])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0050 : Tree := (.leaf [o19x1188])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0051 : Tree := (.split [o19x811, o19x5154,
   o19x5133, o19x5157, o19x971, o19x1060, o19x1061, o19x775, o19x1064, o19x5501, o19x1422,
   o19x5502] q19x7f4_part_0047 q19x7f4_part_0048 q19x7f4_part_0049 q19x7f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0052 : Tree := (.leaf [o19x811, o19x5149])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0053 : Tree := (.leaf
    [o19x5149,o19x5190,o19x5150,o19x5117,o19x1551])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0054 : Tree := (.leaf [o19x5154,o19x1600])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0055 : Tree := (.leaf [o19x5117,o19x1600,o19x1596,o19x1551])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0056 : Tree := (.split [o19x5133, o19x5157, o19x971,
    o19x1058, o19x5137, o19x5140, o19x851, o19x1060, o19x1061,
   o19x775, o19x5217, o19x905, o19x1270, o19x1526, o19x5510, o19x1530, o19x1446, o19x1485]
    q19x7f4_part_0052 q19x7f4_part_0053 q19x7f4_part_0054 q19x7f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0057 : Tree := (.leaf [o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0058 : Tree := (.leaf [o19x811,o19x1061])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0059 : Tree := (.leaf [o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0060 : Tree := (.leaf [o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0061 : Tree := (.split [o19x1188, o19x5154, o19x5264,
    o19x5115, o19x1362, o19x5137, o19x1174, o19x1035,
   o19x1600, o19x1050, o19x5507] q19x7f4_part_0057 q19x7f4_part_0058 q19x7f4_part_0059
    q19x7f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0062 : Tree := (.leaf [o19x5137])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0063 : Tree := (.leaf [o19x5137])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0066 : Tree := (.split [o19x5263, o19x1188, o19x5157,
    o19x1362, o19x851, o19x1061, o19x5217, o19x5316,
   o19x5511, o19x1526, o19x1545] q19x7f4_part_0062 q19x7f4_part_0063 q19x7f4_part_0064
    q19x7f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0067 : Tree := (.split [o19x5273, o19x814, o19x888, o19x5135,
    o19x1440, o19x5425, o19x5138, o19x1405, o19x5302,
   o19x5243, o19x5412, o19x5505, o19x5224, o19x5155, o19x1574, o19x1581, o19x5509, o19x1068,
   o19x5464, o19x1605, o19x5197, o19x1418, o19x1584, o19x5506] q19x7f4_part_0051 q19x7f4_part_0056
    q19x7f4_part_0061 q19x7f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0068 : Tree := (.split [o19x840, o19x5209, o19x841, o19x5132,
    o19x5156, o19x5134, o19x5114,
    o19x5229, o19x5116, o19x821, o19x5221, o19x5427, o19x5284, o19x828, o19x5413, o19x5142,
    o19x5152, o19x781, o19x1568, o19x834, o19x1509, o19x5124, o19x5382, o19x1432, o19x793,
    o19x5463, o19x1433, o19x1571, o19x5500, o19x1087, o19x1073] q19x7f4_part_0016 q19x7f4_part_0037
    q19x7f4_part_0046 q19x7f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0069 : Tree := (.leaf [o19x5132])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0071 : Tree := (.leaf [o19x5132])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0072 : Tree := (.leaf [o19x5217])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0073 : Tree := (.split [o19x5203, o19x5210, o19x762,
    o19x5133, o19x830,
   o19x1180, o19x858, o19x5206] q19x7f4_part_0069 q19x7f4_part_0070 q19x7f4_part_0071
    q19x7f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0074 : Tree := (.leaf [o19x762,
   o19x830, o19x858])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0075 : Tree := (.leaf
    [o19x762,o19x830,o19x5215,o19x858,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0076 : Tree := (.leaf [o19x5505,o19x858,o19x1485])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0077 : Tree := (.leaf [o19x830,o19x5505,o19x5215,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0078 : Tree := (.split [o19x5203, o19x5210, o19x5133,
    o19x1080, o19x5182, o19x5217, o19x5206] q19x7f4_part_0074 q19x7f4_part_0075 q19x7f4_part_0076
    q19x7f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0079 : Tree := (.leaf [o19x5132])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0080 : Tree := (.leaf [o19x5203])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0081 : Tree := (.leaf [o19x814,o19x1440,o19x1405])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0082 : Tree := (.leaf [o19x1405,o19x1596,o19x5354])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0083 : Tree := (.split
    [o19x5210,o19x5156,o19x5133,o19x830,o19x5177,o19x5206,o19x1485] q19x7f4_part_0079
    q19x7f4_part_0080 q19x7f4_part_0081 q19x7f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0084 : Tree := (.leaf [o19x5133,
   o19x830, o19x5206])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0085 : Tree := (.leaf [o19x5238,o19x5215,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0086 : Tree := (.leaf
    [o19x5156,o19x5238,o19x5133,o19x1596,o19x830,o19x5499,o19x5206,o19x5354,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0087 : Tree := (.leaf
    [o19x5238,o19x1395,o19x1440,o19x5274,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0088 : Tree := (.split [o19x5203, o19x5210, o19x1080,
    o19x5505, o19x5217, o19x5177, o19x5507] q19x7f4_part_0084 q19x7f4_part_0085 q19x7f4_part_0086
    q19x7f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0089 : Tree := (.split [o19x840, o19x5209, o19x888, o19x5149,
    o19x766, o19x5114, o19x818, o19x5137,
   o19x5150, o19x5117, o19x821, o19x846, o19x5140, o19x1060, o19x5211, o19x1064, o19x1065,
   o19x1048, o19x781, o19x5224, o19x5122, o19x5123, o19x1446, o19x1433, o19x5482, o19x928,
   o19x1056, o19x5500, o19x1087] q19x7f4_part_0073 q19x7f4_part_0078 q19x7f4_part_0083
    q19x7f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0090 : Tree := (.leaf [o19x762, o19x5213, o19x5140,
   o19x781])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0091 : Tree := (.leaf [o19x762,o19x5238,o19x5213,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0092 : Tree := (.leaf
    [o19x5238,o19x5213,o19x5140,o19x5505,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0093 : Tree := (.leaf [o19x5238,o19x5213,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0094 : Tree := (.split [o19x840, o19x5182,
   o19x5212, o19x5122, o19x1433, o19x5198, o19x1097] q19x7f4_part_0090 q19x7f4_part_0091
    q19x7f4_part_0092 q19x7f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0095 : Tree := (.leaf [o19x840, o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0096 : Tree := (.leaf [o19x5465,o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0097 : Tree := (.leaf [o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0098 : Tree := (.leaf [o19x5264,o19x5464,o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0099 : Tree := (.split [o19x5238, o19x5213, o19x5182,
    o19x5212, o19x1433, o19x1544, o19x5198, o19x1097] q19x7f4_part_0095 q19x7f4_part_0096
    q19x7f4_part_0097 q19x7f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0100 : Tree := (.leaf [o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0101 : Tree := (.leaf [o19x5213,o19x1233])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0102 : Tree := (.leaf
    [o19x1395,o19x5274,o19x5410,o19x1233,o19x1595,o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0103 : Tree := (.leaf
    [o19x5218,o19x5264,o19x933,o19x5410,o19x1233,o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0104 : Tree := (.split [o19x840, o19x5238, o19x1440,
    o19x5182, o19x5505, o19x5212, o19x1433, o19x1544,
   o19x1097] q19x7f4_part_0100 q19x7f4_part_0101 q19x7f4_part_0102 q19x7f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0106 : Tree := (.leaf [o19x5218,o19x1537,o19x5198])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0107 : Tree := (.leaf
    [o19x5218,o19x1420,o19x5505,o19x5410,o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0108 : Tree := (.leaf
    [o19x5218,o19x1420,o19x1537,o19x5505,o19x5410])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0109 : Tree := (.split [o19x840, o19x5264, o19x5238,
    o19x5213, o19x5182, o19x5212, o19x5464, o19x1433,
   o19x1233, o19x1097] q19x7f4_part_0105 q19x7f4_part_0106 q19x7f4_part_0107 q19x7f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0110 : Tree := (.split [o19x5189, o19x5203, o19x876,
    o19x5210, o19x888, o19x766, o19x5462, o19x818, o19x5137,
   o19x5456, o19x5117, o19x5191, o19x846, o19x1080, o19x1060, o19x5211, o19x5398, o19x889,
   o19x1064, o19x1065, o19x1048, o19x5217, o19x5237, o19x5215, o19x5177, o19x907, o19x5515,
   o19x5463, o19x869, o19x928, o19x1056, o19x802, o19x1535, o19x5507] q19x7f4_part_0094
    q19x7f4_part_0099 q19x7f4_part_0104 q19x7f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0111 : Tree := (.leaf [o19x5132, o19x5133, o19x971,
    o19x1485])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0112 : Tree := (.leaf
    [o19x5238,o19x5133,o19x971,o19x5211,o19x1621])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0113 : Tree := (.leaf [o19x5132,o19x5133,o19x971,o19x5387])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0114 : Tree := (.leaf
    [o19x5238,o19x971,o19x5211,o19x1545,o19x1621])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0115 : Tree := (.split [o19x5156, o19x5281,
   o19x1440, o19x5425, o19x5137, o19x5150, o19x821, o19x5140, o19x5243, o19x1060, o19x5413,
   o19x1065, o19x781, o19x1446] q19x7f4_part_0111 q19x7f4_part_0112 q19x7f4_part_0113
    q19x7f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0116 : Tree := (.leaf [o19x5156, o19x5425,
   o19x5150, o19x5413, o19x1048])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0117 : Tree := (.leaf [o19x5203,o19x818,o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0118 : Tree := (.leaf [o19x5156,o19x5150,o19x1420,o19x5413])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0119 : Tree := (.leaf [o19x5218,o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0120 : Tree := (.split [o19x5210, o19x5238, o19x5114,
    o19x1440, o19x5137, o19x5191, o19x5140, o19x1060,
   o19x5211, o19x1065, o19x5515, o19x1545, o19x5507, o19x1621] q19x7f4_part_0116 q19x7f4_part_0117
    q19x7f4_part_0118 q19x7f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0121 : Tree := (.leaf [o19x5425,
   o19x5137, o19x5138, o19x781])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0122 : Tree := (.leaf [o19x5218,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0123 : Tree := (.leaf [o19x1188,o19x5425,o19x781])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0124 : Tree := (.leaf [o19x5218,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0125 : Tree := (.split [o19x5263, o19x1440, o19x1420,
    o19x5296, o19x1147, o19x5518, o19x1545] q19x7f4_part_0121 q19x7f4_part_0122 q19x7f4_part_0123
    q19x7f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0126 : Tree := (.leaf
    [o19x5218,o19x5263,o19x5238,o19x1440,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0127 : Tree := (.split [o19x840, o19x5209, o19x814, o19x888,
    o19x5274, o19x1405, o19x5117, o19x846, o19x1596,
   o19x5505, o19x5224, o19x5217, o19x5155, o19x5410, o19x1270, o19x5124, o19x793, o19x5516,
   o19x1433, o19x5354, o19x1571, o19x1551, o19x1087, o19x5517] q19x7f4_part_0115 q19x7f4_part_0120
    q19x7f4_part_0125 q19x7f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0128 : Tree := (.leaf [o19x814,
   o19x818, o19x5177, o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0129 : Tree := (.leaf
    [o19x933,o19x5462,o19x5191,o19x5177,o19x928,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0130 : Tree := (.leaf [o19x5209,o19x814,o19x1405])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0131 : Tree := (.leaf [o19x814,o19x1388,o19x5517])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0132 : Tree := (.split [o19x840, o19x5215, o19x907, o19x1433,
    o19x1056] q19x7f4_part_0128 q19x7f4_part_0129 q19x7f4_part_0130 q19x7f4_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0133 : Tree := (.leaf [o19x5462, o19x5182, o19x1433])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0134 : Tree := (.leaf [o19x1405,o19x5266,o19x5182])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0135 : Tree := (.leaf [o19x1388,o19x1405,o19x5266,o19x1433])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0136 : Tree := (.leaf [o19x1387,o19x1388,o19x1405])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0137 : Tree := (.split [o19x840, o19x933, o19x1537, o19x5215,
    o19x5389, o19x928, o19x1056, o19x1097] q19x7f4_part_0133 q19x7f4_part_0134 q19x7f4_part_0135
    q19x7f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0138 : Tree := (.leaf [o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0139 : Tree := (.leaf [o19x5266,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0140 : Tree := (.leaf [o19x5209,o19x1387])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0141 : Tree := (.leaf [o19x1387,o19x5252])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0142 : Tree := (.split
    [o19x840,o19x814,o19x1388,o19x1405,o19x1017,o19x1433,o19x5517] q19x7f4_part_0138
    q19x7f4_part_0139 q19x7f4_part_0140 q19x7f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0145 : Tree := (.leaf [o19x1287])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0146 : Tree := (.leaf [o19x1287])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0147 : Tree := (.split
    [o19x814,o19x1387,o19x1388,o19x933,o19x1405,o19x1375,o19x5517] q19x7f4_part_0143
    q19x7f4_part_0144 q19x7f4_part_0145 q19x7f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0148 : Tree := (.split [o19x5218, o19x5189, o19x5264,
    o19x5238, o19x1440, o19x5305, o19x5456, o19x5117,
   o19x1080, o19x1420, o19x5211, o19x5398, o19x1064, o19x1065, o19x5505, o19x5217, o19x5237,
   o19x5410, o19x1623, o19x1270, o19x5293, o19x1233, o19x1595, o19x802, o19x1545, o19x1535,
   o19x5507, o19x1621] q19x7f4_part_0132 q19x7f4_part_0137 q19x7f4_part_0142 q19x7f4_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0149 : Tree := (.split [o19x969, o19x5113, o19x5134,
    o19x5157, o19x5135, o19x1058, o19x1074, o19x5234, o19x962,
   o19x5302, o19x5353, o19x851, o19x770, o19x1061, o19x1421, o19x1114, o19x5512, o19x963,
   o19x5152, o19x1067, o19x5270, o19x5205, o19x837, o19x5513, o19x1526, o19x1581, o19x1068,
   o19x1402, o19x1530, o19x1542, o19x1053, o19x1589, o19x5235, o19x1590, o19x999, o19x5514,
   o19x5129] q19x7f4_part_0089 q19x7f4_part_0110 q19x7f4_part_0127 q19x7f4_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0151 : Tree := (.leaf [o19x5135])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0153 : Tree := (.leaf [o19x1172])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0154 : Tree := (.split [o19x5429] q19x7f4_part_0150
    q19x7f4_part_0151 q19x7f4_part_0152 q19x7f4_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0155 : Tree := (.leaf [o19x5229])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0156 : Tree := (.leaf [o19x5229])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0157 : Tree := (.leaf [o19x5267])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0158 : Tree := (.leaf [o19x5229])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0159 : Tree := (.split [o19x1172] q19x7f4_part_0155
    q19x7f4_part_0156 q19x7f4_part_0157 q19x7f4_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0160 : Tree := (.leaf [o19x1172,o19x5267])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0161 : Tree := (.leaf [o19x1172,o19x5267])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0162 : Tree := (.split [o19x840,
   o19x841, o19x1005, o19x5281, o19x1136, o19x781, o19x834, o19x1574, o19x5428] q19x7f4_part_0154
    q19x7f4_part_0159 q19x7f4_part_0160 q19x7f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0163 : Tree := (.leaf [o19x840, o19x841, o19x1005, o19x5116])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0166 : Tree := (.leaf [o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0167 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0168 : Tree := (.split [o19x840, o19x841, o19x5157, o19x5135,
    o19x5299, o19x5116, o19x1061, o19x1420, o19x781,
   o19x1545] q19x7f4_part_0164 q19x7f4_part_0165 q19x7f4_part_0166 q19x7f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0169 : Tree := (.leaf [o19x840,o19x841,o19x1005,o19x781])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0170 : Tree := (.leaf
    [o19x840,o19x1005,o19x1058,o19x5491,o19x834,o19x5522])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0171 : Tree := (.split [o19x5113, o19x5281, o19x1169,
    o19x1172, o19x5118, o19x5412, o19x891, o19x5413,
   o19x5152, o19x1180, o19x5120, o19x5155, o19x1438, o19x1609, o19x1610, o19x1574, o19x5520,
   o19x5338, o19x5521, o19x1530, o19x5428] q19x7f4_part_0163 q19x7f4_part_0168 q19x7f4_part_0169
    q19x7f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0172 : Tree := (.leaf [o19x841])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0173 : Tree := (.leaf [o19x841])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0174 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0175 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0176 : Tree := (.split [o19x5281] q19x7f4_part_0172
    q19x7f4_part_0173 q19x7f4_part_0174 q19x7f4_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0177 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0178 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0179 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0180 : Tree := (.split [o19x840, o19x1005, o19x5154,
    o19x5265, o19x1172, o19x1318, o19x5412, o19x891, o19x5267,
   o19x1135, o19x5248, o19x5249, o19x5152, o19x5250, o19x5120, o19x5378, o19x834, o19x5420]
    q19x7f4_part_0176 q19x7f4_part_0177 q19x7f4_part_0178 q19x7f4_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0181 : Tree := (.leaf [o19x5240])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0182 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0183 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0184 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0185 : Tree := (.split [o19x840, o19x5239, o19x1005,
    o19x5113, o19x5281, o19x1172, o19x1137, o19x5249,
   o19x5491, o19x5523] q19x7f4_part_0181 q19x7f4_part_0182 q19x7f4_part_0183 q19x7f4_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0186 : Tree := (.split [o19x5263, o19x5209, o19x1188,
    o19x5273, o19x814, o19x5264, o19x1362, o19x1440, o19x818,
   o19x5169, o19x5138, o19x5243, o19x5427, o19x1600, o19x828, o19x1379, o19x5270, o19x1503,
   o19x5451, o19x5316, o19x5175, o19x1509, o19x1147, o19x5509, o19x1205, o19x5464, o19x1605,
   o19x1576, o19x5279, o19x5417, o19x1512, o19x869, o19x5502, o19x5519] q19x7f4_part_0162
    q19x7f4_part_0171 q19x7f4_part_0180 q19x7f4_part_0185)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0187 : Tree := (.leaf [o19x5135, o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0188 : Tree := (.leaf [o19x5218,o19x5135])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0189 : Tree := (.leaf [o19x5502])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0190 : Tree := (.leaf [o19x1263,o19x5160])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0191 : Tree := (.split [o19x840, o19x5116, o19x5138,
    o19x5224] q19x7f4_part_0187 q19x7f4_part_0188 q19x7f4_part_0189 q19x7f4_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0192 : Tree := (.leaf [o19x5218,o19x5189,o19x5160])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0193 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0195 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0196 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0197 : Tree := (.split [o19x1263, o19x5138, o19x5245,
    o19x5331, o19x5356, o19x1205, o19x5293, o19x999, o19x869] q19x7f4_part_0193 q19x7f4_part_0194
    q19x7f4_part_0195 q19x7f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0198 : Tree := (.leaf [o19x5218,
   o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0199 : Tree := (.leaf [o19x5218,o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0200 : Tree := (.leaf [o19x1191,o19x5336,o19x5331,o19x1155])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0201 : Tree := (.leaf [o19x5218,o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0202 : Tree := (.split [o19x1263, o19x1287, o19x5245,
    o19x1526, o19x1359, o19x5392, o19x5326] q19x7f4_part_0198 q19x7f4_part_0199 q19x7f4_part_0200
    q19x7f4_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0203 : Tree := (.split [o19x5263, o19x5209, o19x1188,
    o19x5273, o19x814, o19x5157, o19x1421,
   o19x5118, o19x5496, o19x1618, o19x5449, o19x5509, o19x5400, o19x5338, o19x1605, o19x1545]
    q19x7f4_part_0191 q19x7f4_part_0192 q19x7f4_part_0197 q19x7f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0204 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0205 : Tree := (.leaf [o19x5456,o19x5117])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0206 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0207 : Tree := (.leaf [o19x5456,o19x5392,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0208 : Tree := (.split [o19x1080, o19x5152,
   o19x5513, o19x1576, o19x999] q19x7f4_part_0204 q19x7f4_part_0205 q19x7f4_part_0206
    q19x7f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0210 : Tree := (.leaf [o19x933])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0211 : Tree := (.leaf [o19x5392,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0212 : Tree := (.leaf [o19x933,o19x5526])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0213 : Tree := (.split [o19x5456,o19x1080,o19x5152,o19x5513]
    q19x7f4_part_0209 q19x7f4_part_0210 q19x7f4_part_0211 q19x7f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0214 : Tree := (.leaf [o19x5263,o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0215 : Tree := (.leaf [o19x5513,o19x1576,o19x999])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0216 : Tree := (.leaf [o19x5263,o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0217 : Tree := (.leaf [o19x1191,o19x5243])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0218 : Tree := (.split [o19x5292,o19x5392,o19x5526]
    q19x7f4_part_0214 q19x7f4_part_0215 q19x7f4_part_0216 q19x7f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0219 : Tree := (.leaf [o19x5456,o19x5152])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0220 : Tree := (.leaf [o19x5456,o19x5152])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0221 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0222 : Tree := (.leaf [o19x1191,o19x5456])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0223 : Tree := (.split [o19x1080,o19x5513,o19x5392,o19x5526]
    q19x7f4_part_0219 q19x7f4_part_0220 q19x7f4_part_0221 q19x7f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0224 : Tree := (.split [o19x5218, o19x969, o19x5189,
    o19x1387, o19x1388, o19x5157, o19x1287, o19x5475,
   o19x1421, o19x1375, o19x1537, o19x5160, o19x5237, o19x5356, o19x1623, o19x5293, o19x1100,
   o19x1545, o19x5198, o19x1535, o19x1101, o19x5200, o19x5525] q19x7f4_part_0208 q19x7f4_part_0213
    q19x7f4_part_0218 q19x7f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0225 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0226 : Tree := (.leaf [o19x5400])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0227 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0228 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0229 : Tree := (.split [o19x5273, o19x5118, o19x1438,
    o19x1149,
   o19x1205, o19x1381] q19x7f4_part_0225 q19x7f4_part_0226 q19x7f4_part_0227 q19x7f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0230 : Tree := (.leaf
    [o19x1102,o19x1287,o19x5282,o19x5336,o19x5399,o19x5400])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0231 : Tree := (.leaf [o19x840,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0232 : Tree := (.leaf
    [o19x1102,o19x1287,o19x5282,o19x5336,o19x5399,o19x5400])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0233 : Tree := (.split [o19x5263, o19x1191, o19x5209,
    o19x1188, o19x814, o19x5306, o19x5245, o19x5246, o19x828,
   o19x5275, o19x5356, o19x5449, o19x5509, o19x5257, o19x5338, o19x1576, o19x5293, o19x1359,
   o19x1155, o19x5392, o19x1606, o19x5290] q19x7f4_part_0229 q19x7f4_part_0230 q19x7f4_part_0231
    q19x7f4_part_0232)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0234 : Tree := (.leaf [o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0235 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0236 : Tree := (.leaf [o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0237 : Tree := (.leaf [o19x5237])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0238 : Tree := (.split [o19x5218, o19x5263,
   o19x5189, o19x1102, o19x5528] q19x7f4_part_0234 q19x7f4_part_0235 q19x7f4_part_0236
    q19x7f4_part_0237)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0239 : Tree := (.leaf
    [o19x5218,o19x969,o19x5189,o19x5237,o19x1101])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0240 : Tree := (.leaf [o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0242 : Tree := (.leaf [o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0244 : Tree := (.split [o19x5218,o19x5263,o19x1102,o19x5449]
    q19x7f4_part_0240 q19x7f4_part_0241 q19x7f4_part_0242 q19x7f4_part_0243)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0245 : Tree := (.leaf [o19x969,
   o19x5237])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0246 : Tree := (.leaf [o19x969,o19x5237])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0247 : Tree := (.leaf [o19x5411,o19x828])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0248 : Tree := (.leaf [o19x969,o19x5237])
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0249 : Tree := (.split [o19x5218, o19x5189, o19x1080,
    o19x5243, o19x5449, o19x5409, o19x1311] q19x7f4_part_0245 q19x7f4_part_0246 q19x7f4_part_0247
    q19x7f4_part_0248)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0250 : Tree := (.split [o19x1191, o19x1387, o19x1388,
    o19x5157, o19x1287, o19x5282, o19x5292, o19x5336,
   o19x5242, o19x1306, o19x1421, o19x1114, o19x5245, o19x5246, o19x5399, o19x5275, o19x1537,
   o19x1223, o19x1580, o19x1411, o19x5356, o19x5400, o19x5338, o19x5293, o19x1155, o19x5392,
   o19x5527, o19x1606, o19x5325, o19x5290, o19x5388, o19x5393] q19x7f4_part_0238 q19x7f4_part_0239
    q19x7f4_part_0244 q19x7f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0251 : Tree := (.split [o19x5113, o19x5315, o19x5264,
    o19x5238, o19x5281, o19x1362, o19x1440, o19x1195,
   o19x1058, o19x1172, o19x1061, o19x1063, o19x1420, o19x1600, o19x1390, o19x891, o19x1596,
   o19x1379, o19x5505, o19x1181, o19x5217, o19x1234, o19x5155, o19x5252, o19x5270, o19x5174,
   o19x5166, o19x5205, o19x5410, o19x5397, o19x5458, o19x1402, o19x5405, o19x5464, o19x1530,
   o19x5516, o19x1589, o19x1384, o19x5314, o19x1160, o19x5524, o19x5507, o19x5396, o19x5508,
   o19x5517] q19x7f4_part_0203 q19x7f4_part_0224 q19x7f4_part_0233 q19x7f4_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x7f4_part_0252 : Tree := (.split [] q19x7f4_part_0068 q19x7f4_part_0149
    q19x7f4_part_0186 q19x7f4_part_0251)

/-- Generated certificate tree. -/
noncomputable def q19x7f4 : Tree := q19x7f4_part_0252
theorem okq19x7f4 : (covered 19 dirs19 (3, 3, 5) (0, 0, 1) (1, 1, 0) q19x7f4 |||
  (sunMask% [
      "2z163/140440000000040440000008z16/8z299/1z52/18z11/20000004z61/8z63/1z11/2z116",
      "/44z35/800000000018z34/1z11/2z28/14z134/1z64/8004z49/802z15/8z41/4208z10/82z65",
      "/2z73/2008z13/8000000008z150/1002z12/8z363/480000010000000008z139/4z60/4z101/1",
      "01z18/2z22/611z27/11044000000008z271/1z17/882z13/22000004400000002080000002z11",
      "6/184z10/21004z552/5c2000031000020808z54/41000000028z41/2z28/83106200000000011",
      "1000008z15/az10/2088000000008004z174/10900012z149/2z124/20c41880000000004440"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
