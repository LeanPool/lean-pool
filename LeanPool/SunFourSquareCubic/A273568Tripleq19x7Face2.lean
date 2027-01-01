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


/-- Subdivision tree `q19x7f2` for the tripleq19x7face2 case. -/
noncomputable def q19x7f2_part_0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0001 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0002 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0004 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0005 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0007 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0008 : Tree := (.leaf [o19x840,o19x1600])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0009 : Tree := (.split [o19x811, o19x1188, o19x814, o19x5134,
    o19x1169, o19x5425, o19x1329, o19x1060, o19x1136,
   o19x5249, o19x1464, o19x5183, o19x834, o19x5276, o19x5426] q19x7f2_part_0005 q19x7f2_part_0006
    q19x7f2_part_0007 q19x7f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0010 : Tree := (.split [o19x5291, o19x5154, o19x5137,
    o19x1026, o19x1035, o19x5419, o19x5269, o19x1044,
   o19x5420, o19x5186, o19x5371, o19x1153, o19x5421, o19x5422, o19x5423, o19x5424] q19x7f2_part_0002
    q19x7f2_part_0003 q19x7f2_part_0004 q19x7f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0011 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0012 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0013 : Tree := (.leaf [o19x5270])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0014 : Tree := (.leaf [o19x5270])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0015 : Tree := (.split [o19x5291, o19x5135, o19x1362,
    o19x1440, o19x768, o19x1233] q19x7f2_part_0011 q19x7f2_part_0012 q19x7f2_part_0013
    q19x7f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0016 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0017 : Tree := (.leaf [o19x1362,o19x768,o19x5193])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0018 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0019 : Tree := (.leaf [o19x1362,o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0020 : Tree := (.leaf [o19x1362,o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0021 : Tree := (.split [o19x5291,o19x1440,o19x1600,o19x5270]
    q19x7f2_part_0017 q19x7f2_part_0018 q19x7f2_part_0019 q19x7f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0022 : Tree := (.leaf [o19x5273,o19x5135])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0023 : Tree := (.leaf [o19x5135,o19x768])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0024 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0025 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0026 : Tree := (.split
    [o19x1362,o19x1440,o19x1600,o19x5270,o19x5429] q19x7f2_part_0022 q19x7f2_part_0023
    q19x7f2_part_0024 q19x7f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0027 : Tree := (.split [o19x840, o19x1188, o19x814, o19x5154,
    o19x5134, o19x1169, o19x5425, o19x5137, o19x5427,
   o19x1060, o19x1318, o19x1136, o19x1379, o19x781, o19x5369, o19x834, o19x837, o19x5428]
    q19x7f2_part_0015 q19x7f2_part_0016 q19x7f2_part_0021 q19x7f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0028 : Tree := (.split [o19x5263, o19x1076, o19x841,
    o19x1005, o19x5133, o19x5169, o19x5178,
    o19x5136, o19x5138, o19x5362, o19x1465, o19x5412, o19x5413, o19x5176, o19x994, o19x1424,
    o19x5414, o19x5365, o19x5204, o19x1568, o19x5316, o19x1428, o19x858, o19x5415, o19x1431,
    o19x791, o19x1213, o19x1434, o19x5416, o19x1494, o19x5417, o19x5289, o19x5418] q19x7f2_part_0000
    q19x7f2_part_0001 q19x7f2_part_0010 q19x7f2_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0029 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0030 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0031 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0032 : Tree := (.leaf [o19x5115,o19x5301,o19x5440])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0033 : Tree := (.leaf [o19x5265,o19x5301])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0034 : Tree := (.split [o19x5263, o19x5169, o19x5178,
   o19x819, o19x1465, o19x5412, o19x991, o19x5159, o19x5417, o19x5418] q19x7f2_part_0030
    q19x7f2_part_0031 q19x7f2_part_0032 q19x7f2_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0035 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0036 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0037 : Tree := (.leaf
    [o19x5317,o19x5382,o19x5442,o19x5370,o19x5377])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0038 : Tree := (.leaf [o19x5169,o19x5412,o19x5377])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0039 : Tree := (.split [o19x5167, o19x5115, o19x5178,
    o19x5301, o19x819, o19x848, o19x1423, o19x1465, o19x991,
   o19x1320, o19x1321, o19x5440, o19x1488, o19x1450, o19x1014, o19x5441] q19x7f2_part_0035
    q19x7f2_part_0036 q19x7f2_part_0037 q19x7f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0040 : Tree := (.leaf [o19x5115, o19x5178, o19x991, o19x5428,
    o19x1450,
   o19x1014])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0041 : Tree := (.leaf
    [o19x5167,o19x5115,o19x5178,o19x991,o19x5442,o19x1014])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0042 : Tree := (.leaf [o19x5280,o19x5442])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0043 : Tree := (.leaf [o19x5280,o19x1450])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0044 : Tree := (.split [o19x5317, o19x5301, o19x5138,
    o19x848, o19x1423, o19x1321, o19x5382, o19x1111,
   o19x1479, o19x5367, o19x5377] q19x7f2_part_0040 q19x7f2_part_0041 q19x7f2_part_0042
    q19x7f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0045 : Tree := (.leaf [o19x1465, o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0046 : Tree := (.leaf [o19x1465,o19x5440,o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0047 : Tree := (.leaf [o19x5280,o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0048 : Tree := (.leaf [o19x1503,o19x5440,o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0049 : Tree := (.split [o19x5263, o19x5265, o19x5169,
    o19x5178, o19x5301, o19x1321, o19x5428, o19x5418] q19x7f2_part_0045 q19x7f2_part_0046
    q19x7f2_part_0047 q19x7f2_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0050 : Tree := (.split [o19x811, o19x1005,
   o19x5291, o19x1026, o19x1291, o19x830, o19x831, o19x1466, o19x5365, o19x1337, o19x5371,
   o19x1432, o19x5276, o19x5146, o19x1153, o19x5437, o19x5421, o19x1494, o19x1512, o19x5424,
   o19x1654, o19x5438, o19x1396, o19x929, o19x5439] q19x7f2_part_0034 q19x7f2_part_0039
    q19x7f2_part_0044 q19x7f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0051 : Tree := (.leaf [o19x1006])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0052 : Tree := (.leaf [o19x5148])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0053 : Tree := (.leaf [o19x5365,o19x5377])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0054 : Tree := (.leaf [o19x5178,o19x5365,o19x5276,o19x5377])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0055 : Tree := (.split [o19x5167, o19x811, o19x1007,
    o19x5115, o19x819, o19x1291, o19x831,
   o19x1466, o19x1476, o19x5444, o19x1396, o19x1450] q19x7f2_part_0051 q19x7f2_part_0052
    q19x7f2_part_0053 q19x7f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0056 : Tree := (.leaf [o19x948])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0057 : Tree := (.leaf [o19x948])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0058 : Tree := (.leaf [o19x5376,o19x917])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0059 : Tree := (.leaf [o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0060 : Tree := (.split [o19x5167, o19x5111, o19x5148,
    o19x1006, o19x819, o19x1466, o19x1476, o19x5445] q19x7f2_part_0056 q19x7f2_part_0057
    q19x7f2_part_0058 q19x7f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0061 : Tree := (.leaf [o19x5167, o19x1447])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0062 : Tree := (.leaf [o19x5167,o19x5148,o19x5376,o19x917])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0063 : Tree := (.leaf
    [o19x1026,o19x1126,o19x5245,o19x1552,o19x5376,o19x917])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0064 : Tree := (.leaf [o19x5167,o19x5245,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0065 : Tree := (.split [o19x5111, o19x5317, o19x5112,
    o19x5318, o19x1275, o19x5320, o19x1291, o19x1476,
   o19x5365, o19x5445, o19x5446] q19x7f2_part_0061 q19x7f2_part_0062 q19x7f2_part_0063
    q19x7f2_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0066 : Tree := (.leaf [o19x5167, o19x5115, o19x1466,
    o19x5382, o19x1396])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0067 : Tree := (.leaf [o19x5167,o19x5115,o19x1466,o19x1450])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0068 : Tree := (.leaf
    [o19x1275,o19x5245,o19x1307,o19x1161,o19x5188])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0069 : Tree := (.leaf
    [o19x1005,o19x5132,o19x1174,o19x1466,o19x1337])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0070 : Tree := (.split [o19x811, o19x5317, o19x5138,
    o19x1291, o19x831, o19x5365, o19x5444, o19x5276, o19x5447,
   o19x5377, o19x1261] q19x7f2_part_0066 q19x7f2_part_0067 q19x7f2_part_0068 q19x7f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0071 : Tree := (.split [o19x5291, o19x5301, o19x5344,
    o19x5151, o19x5180, o19x848, o19x1423, o19x1008,
   o19x5374, o19x1176, o19x5244, o19x938, o19x991, o19x5334, o19x1320, o19x1321, o19x5384,
   o19x5443, o19x5184, o19x5440, o19x5371, o19x1111, o19x5421, o19x998, o19x5277, o19x885,
   o19x1479, o19x5367, o19x1162, o19x1506, o19x5327, o19x1254, o19x5442, o19x5370, o19x1481,
   o19x5441] q19x7f2_part_0055 q19x7f2_part_0060 q19x7f2_part_0065 q19x7f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0072 : Tree := (.leaf [o19x1337, o19x5290, o19x885,
    o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0073 : Tree := (.leaf [o19x5318,o19x1275,o19x5384,o19x885])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0074 : Tree := (.leaf [o19x5318,o19x1275,o19x5384,o19x885])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0075 : Tree := (.leaf [o19x1337,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0076 : Tree := (.split [o19x811,
   o19x5132, o19x5382] q19x7f2_part_0072 q19x7f2_part_0073 q19x7f2_part_0074 q19x7f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0078 : Tree := (.leaf [o19x5376])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0079 : Tree := (.leaf [o19x5376,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0080 : Tree := (.leaf [o19x5382])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0081 : Tree := (.split [o19x811, o19x5318, o19x1275,
    o19x5320, o19x5344, o19x5151, o19x5384, o19x885, o19x1479] q19x7f2_part_0077 q19x7f2_part_0078
    q19x7f2_part_0079 q19x7f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0082 : Tree := (.leaf [o19x811, o19x5344, o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0083 : Tree := (.leaf [o19x811,o19x5344,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0084 : Tree := (.leaf [o19x5344,o19x5333,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0085 : Tree := (.leaf [o19x811,o19x5344,o19x5333,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0086 : Tree := (.split [o19x5318, o19x1275, o19x5320,
    o19x5151, o19x5242, o19x1216, o19x5384, o19x5376,
   o19x1393] q19x7f2_part_0082 q19x7f2_part_0083 q19x7f2_part_0084 q19x7f2_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0087 : Tree := (.leaf [o19x1337,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0088 : Tree := (.leaf [o19x5318,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0089 : Tree := (.leaf [o19x1120,o19x5318,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0090 : Tree := (.leaf [o19x1120,o19x1337,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0091 : Tree := (.split [o19x811,o19x5132,o19x5382,o19x5290]
    q19x7f2_part_0087 q19x7f2_part_0088 q19x7f2_part_0089 q19x7f2_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0092 : Tree := (.split [o19x5280, o19x1220, o19x5291,
    o19x5241, o19x5180, o19x1126, o19x1174, o19x1176,
   o19x1228, o19x5395, o19x5245, o19x1291, o19x5334, o19x5365, o19x5371, o19x1499, o19x5276,
   o19x1214, o19x5367, o19x5327, o19x1254, o19x5381, o19x5448, o19x5377] q19x7f2_part_0076
    q19x7f2_part_0081 q19x7f2_part_0086 q19x7f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0093 : Tree := (.leaf [o19x5425, o19x5178, o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0094 : Tree := (.leaf [o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0095 : Tree := (.leaf [o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0096 : Tree := (.leaf [o19x5425,o19x1150,o19x5417])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0097 : Tree := (.split [o19x815, o19x1503, o19x5259,
   o19x1413, o19x5371] q19x7f2_part_0093 q19x7f2_part_0094 q19x7f2_part_0095 q19x7f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0098 : Tree := (.leaf [o19x1413,o19x1165])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0099 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0100 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0101 : Tree := (.leaf [o19x1413,o19x1165])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0102 : Tree := (.split [o19x5371,o19x5367] q19x7f2_part_0098
    q19x7f2_part_0099 q19x7f2_part_0100 q19x7f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0103 : Tree := (.leaf [o19x5275,o19x1503,o19x1165])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0104 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0105 : Tree := (.leaf [o19x1120,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0106 : Tree := (.leaf [o19x1120,o19x1363,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0107 : Tree := (.split [o19x1150,o19x5259,o19x1413,o19x5371]
    q19x7f2_part_0103 q19x7f2_part_0104 q19x7f2_part_0105 q19x7f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0108 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0109 : Tree := (.leaf [o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0110 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0111 : Tree := (.leaf [o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0112 : Tree := (.split
    [o19x1120,o19x815,o19x5275,o19x1503,o19x5259] q19x7f2_part_0108 q19x7f2_part_0109
    q19x7f2_part_0110 q19x7f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0113 : Tree := (.split [o19x811, o19x5280, o19x5132,
    o19x5291, o19x5265, o19x1174, o19x5245, o19x1291,
   o19x5365, o19x1337, o19x5382, o19x1499, o19x5276] q19x7f2_part_0097 q19x7f2_part_0102
    q19x7f2_part_0107 q19x7f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0114 : Tree := (.split [o19x1296, o19x5368, o19x5154,
    o19x1329, o19x5240, o19x5136, o19x5345, o19x5309,
   o19x986, o19x1033, o19x5362, o19x5430, o19x5431, o19x1199, o19x1132, o19x5363, o19x827,
   o19x5247, o19x1020, o19x5249, o19x1292, o19x5419, o19x5432, o19x5364, o19x5385, o19x5310,
   o19x5380, o19x5369, o19x1323, o19x5420, o19x5433, o19x5434, o19x5415, o19x1022, o19x1431,
   o19x1644, o19x1326, o19x1454, o19x1490, o19x5426, o19x5349, o19x1310, o19x1470, o19x5313,
   o19x5304, o19x1491, o19x5435, o19x1328, o19x1185, o19x5436] q19x7f2_part_0050 q19x7f2_part_0071
    q19x7f2_part_0092 q19x7f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0117 : Tree := (.leaf [o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0119 : Tree := (.split [o19x5273, o19x814] q19x7f2_part_0115
    q19x7f2_part_0116 q19x7f2_part_0117 q19x7f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0120 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0123 : Tree := (.leaf [o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0124 : Tree := (.split [o19x814,o19x1440,o19x1329,o19x1424]
    q19x7f2_part_0120 q19x7f2_part_0121 q19x7f2_part_0122 q19x7f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0125 : Tree := (.leaf [o19x5273,o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0126 : Tree := (.leaf [o19x814,o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0127 : Tree := (.leaf [o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0128 : Tree := (.leaf [o19x814,o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0129 : Tree := (.split [o19x1329,o19x1124,o19x5451,o19x1183]
    q19x7f2_part_0125 q19x7f2_part_0126 q19x7f2_part_0127 q19x7f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0131 : Tree := (.leaf [o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0132 : Tree := (.leaf [o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0133 : Tree := (.leaf [o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0134 : Tree := (.split [o19x5273,o19x814] q19x7f2_part_0130
    q19x7f2_part_0131 q19x7f2_part_0132 q19x7f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0135 : Tree := (.split [o19x840, o19x841, o19x1005, o19x5264,
    o19x1362, o19x5425,
   o19x5164, o19x5138, o19x5309, o19x1600, o19x828, o19x830, o19x5176, o19x5268, o19x5204,
   o19x834, o19x5175, o19x5254, o19x5420, o19x1434, o19x885] q19x7f2_part_0119 q19x7f2_part_0124
    q19x7f2_part_0129 q19x7f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0136 : Tree := (.leaf [o19x840, o19x814, o19x1362])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0137 : Tree := (.leaf [o19x814,o19x1129,o19x5183,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0138 : Tree := (.leaf
    [o19x840,o19x1362,o19x1129,o19x1291,o19x5254])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0139 : Tree := (.leaf
    [o19x840,o19x814,o19x1362,o19x1129,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0140 : Tree := (.split [o19x841, o19x5264,
   o19x5134, o19x5425, o19x819, o19x1600, o19x1131, o19x5176, o19x5268, o19x5414, o19x5204,
   o19x834, o19x5371, o19x1434] q19x7f2_part_0136 q19x7f2_part_0137 q19x7f2_part_0138
    q19x7f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0141 : Tree := (.leaf [o19x5134, o19x5425, o19x1464,
    o19x5204])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0142 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0143 : Tree := (.leaf [o19x1296,o19x5265,o19x5301,o19x1310])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0144 : Tree := (.leaf
    [o19x5265,o19x5425,o19x5301,o19x1131,o19x5268,o19x5204])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0145 : Tree := (.split [o19x841, o19x819, o19x5345, o19x1129,
    o19x1199, o19x1132, o19x1291, o19x1465, o19x5176,
   o19x1434, o19x1654] q19x7f2_part_0141 q19x7f2_part_0142 q19x7f2_part_0143 q19x7f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0146 : Tree := (.leaf [o19x5264,
   o19x1465, o19x5204, o19x5175, o19x5453])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0147 : Tree := (.leaf [o19x1296,o19x5368,o19x1465,o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0148 : Tree := (.leaf [o19x1296,o19x5368,o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0149 : Tree := (.leaf [o19x840,o19x5264,o19x5204,o19x5175])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0150 : Tree := (.split [o19x5265, o19x5425, o19x5301,
    o19x5345, o19x1129, o19x1199, o19x1132, o19x5363,
   o19x1291, o19x5268, o19x1503, o19x5254, o19x1245, o19x5371, o19x1434] q19x7f2_part_0146
    q19x7f2_part_0147 q19x7f2_part_0148 q19x7f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0151 : Tree := (.leaf [o19x841])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0152 : Tree := (.leaf [o19x841])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0153 : Tree := (.leaf [o19x1122,o19x5259])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0154 : Tree := (.leaf [o19x1122,o19x5164,o19x5451,o19x5259])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0155 : Tree := (.split [o19x840, o19x5264, o19x5265,
    o19x1362, o19x5425, o19x1129, o19x1291, o19x5268,
   o19x5204, o19x5175, o19x5254, o19x5453, o19x1183] q19x7f2_part_0151 q19x7f2_part_0152
    q19x7f2_part_0153 q19x7f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0156 : Tree := (.split [o19x1005, o19x5372, o19x1329,
    o19x5178, o19x5136, o19x1026, o19x5309, o19x5247,
   o19x5412, o19x830, o19x782, o19x1424, o19x1044, o19x5443, o19x5369, o19x5420, o19x1432,
   o19x5452, o19x5421, o19x5422, o19x1494, o19x5424, o19x5313] q19x7f2_part_0140 q19x7f2_part_0145
    q19x7f2_part_0150 q19x7f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0157 : Tree := (.leaf [o19x5204, o19x1612])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0158 : Tree := (.leaf [o19x1035,o19x1612])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0159 : Tree := (.leaf [o19x1612,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0160 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0161 : Tree := (.split [o19x840, o19x1005, o19x5264,
    o19x1122,
   o19x5252, o19x5270, o19x1618, o19x5260, o19x5313] q19x7f2_part_0157 q19x7f2_part_0158
    q19x7f2_part_0159 q19x7f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0162 : Tree := (.leaf [o19x840, o19x1005, o19x1122,
    o19x1618])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0163 : Tree := (.leaf
    [o19x5280,o19x5368,o19x5178,o19x5345,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0164 : Tree := (.leaf
    [o19x840,o19x5280,o19x5368,o19x1122,o19x5345])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0165 : Tree := (.leaf [o19x840,o19x5280,o19x5368,o19x1122])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0166 : Tree := (.split [o19x1296, o19x5291, o19x5136,
    o19x1026, o19x1199, o19x1321, o19x5443, o19x5287,
   o19x1245, o19x1454, o19x1310, o19x5313] q19x7f2_part_0162 q19x7f2_part_0163 q19x7f2_part_0164
    q19x7f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0168 : Tree := (.leaf [o19x5345])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0169 : Tree := (.leaf [o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0170 : Tree := (.leaf [o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0171 : Tree := (.split
    [o19x1296,o19x840,o19x5280,o19x5239,o19x1122,o19x5308,o19x5313] q19x7f2_part_0167
    q19x7f2_part_0168 q19x7f2_part_0169 q19x7f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0172 : Tree := (.leaf [o19x828])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0173 : Tree := (.leaf [o19x1035,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0174 : Tree := (.leaf [o19x1035,o19x5275,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0175 : Tree := (.leaf [o19x828])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0176 : Tree := (.split
    [o19x840,o19x5239,o19x1005,o19x5264,o19x1122,o19x5270] q19x7f2_part_0172 q19x7f2_part_0173
    q19x7f2_part_0174 q19x7f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0177 : Tree := (.split [o19x5265, o19x5372, o19x5425,
    o19x1329, o19x5301, o19x1124, o19x5309, o19x1129,
   o19x5245, o19x1132, o19x5363, o19x1291, o19x5247, o19x1320, o19x5419, o19x1180, o19x1503,
   o19x5369, o19x5175, o19x5254, o19x5420, o19x5391, o19x5259, o19x1413, o19x5452, o19x1434,
   o19x1183, o19x1494, o19x1470, o19x5304] q19x7f2_part_0161 q19x7f2_part_0166 q19x7f2_part_0171
    q19x7f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0178 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0179 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0181 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0182 : Tree := (.split [o19x5273,
   o19x5164, o19x5204, o19x5454] q19x7f2_part_0178 q19x7f2_part_0179 q19x7f2_part_0180
    q19x7f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0183 : Tree := (.leaf [o19x5164,o19x1061,o19x5204])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0184 : Tree := (.leaf [o19x5164,o19x1291,o19x5204,o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0185 : Tree := (.leaf [o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0186 : Tree := (.leaf [o19x5239,o19x5164])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0187 : Tree := (.split [o19x5259] q19x7f2_part_0183
    q19x7f2_part_0184 q19x7f2_part_0185 q19x7f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0190 : Tree := (.leaf [o19x5301])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0192 : Tree := (.split [o19x5239,o19x5259] q19x7f2_part_0188
    q19x7f2_part_0189 q19x7f2_part_0190 q19x7f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0193 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0197 : Tree := (.split [o19x5239,o19x5273] q19x7f2_part_0193
    q19x7f2_part_0194 q19x7f2_part_0195 q19x7f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0198 : Tree := (.split [o19x840, o19x1005, o19x5264,
    o19x5265, o19x1122, o19x1362, o19x1329, o19x1124,
   o19x5309, o19x1129, o19x1318, o19x5247, o19x828, o19x891, o19x5152, o19x5252, o19x5270,
   o19x1612, o19x834, o19x5175, o19x5254, o19x5420, o19x1434, o19x1183] q19x7f2_part_0182
    q19x7f2_part_0187 q19x7f2_part_0192 q19x7f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0199 : Tree := (.split [o19x5263, o19x811, o19x1188,
    o19x5154, o19x1169, o19x5169, o19x1003, o19x5267,
   o19x1136, o19x5249, o19x831, o19x994, o19x5269, o19x5365, o19x1323, o19x1337, o19x5449,
   o19x1509, o19x5276, o19x1153, o19x1605, o19x5428, o19x5450, o19x5417, o19x1512, o19x5426,
   o19x1495, o19x5418] q19x7f2_part_0135 q19x7f2_part_0156 q19x7f2_part_0177 q19x7f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x7f2_part_0200 : Tree := (.split [] q19x7f2_part_0028 q19x7f2_part_0029
    q19x7f2_part_0114 q19x7f2_part_0199)

/-- Generated certificate tree. -/
noncomputable def q19x7f2 : Tree := q19x7f2_part_0200
theorem okq19x7f2 : (covered 19 dirs19 (3, 3, 5) (0, 1, 0) (1, 0, 1) q19x7f2 |||
  (sunMask% [
      "110e8874000000001900000036az24/1104104000000001z47/e0000034z77/4z10/3z18/1z26/",
      "102z114/820004z153/2z40/140400404z36/110000000011z89/1002z132/1004202000004z23",
      "5/4z321/110c88640000000011000000248z692/1z50/4z89/204000c8000009022z548/110c89",
      "6400000000110000c0248z27/1z45/16z15/802z16/c02z10/8008z32/500000000016z15/c02z",
      "491/84040000000101z12/4z69/5z22/1z25/8z45/4z79/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
