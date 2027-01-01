/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x7f2` for the tripleq23x7face2 case. -/
noncomputable def q23x7f2_part_0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0001 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0002 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0004 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0005 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0007 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0008 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0009 : Tree := (.split [o23x993, o23x1492, o23x996, o23x1002,
    o23x1437, o23x1010, o23x6371, o23x6097, o23x1745,
   o23x1795, o23x6482, o23x6102, o23x6263, o23x6452] q23x7f2_part_0005 q23x7f2_part_0006
    q23x7f2_part_0007 q23x7f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0010 : Tree := (.split [o23x6246, o23x1732, o23x1371,
    o23x1738, o23x6407, o23x6089, o23x964, o23x1471,
   o23x6276, o23x1357, o23x6091, o23x6136, o23x1382, o23x6477, o23x6095, o23x1782, o23x1346,
   o23x6478, o23x1384, o23x6185, o23x6479, o23x6480, o23x6481, o23x1785, o23x1034, o23x1742]
    q23x7f2_part_0002 q23x7f2_part_0003 q23x7f2_part_0004 q23x7f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0011 : Tree := (.leaf [o23x1326, o23x6484, o23x6070])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0012 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0013 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0014 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0015 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0016 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0017 : Tree := (.split [o23x1437,o23x6484] q23x7f2_part_0013
    q23x7f2_part_0014 q23x7f2_part_0015 q23x7f2_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0018 : Tree := (.leaf [o23x6247,o23x1326,o23x6484])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0019 : Tree := (.split [o23x1113, o23x1492, o23x996,
    o23x6246, o23x1732, o23x1371, o23x1002, o23x960, o23x6087,
   o23x963, o23x964, o23x6276, o23x1174, o23x6097, o23x1346, o23x1384, o23x6102, o23x6483,
   o23x6263] q23x7f2_part_0011 q23x7f2_part_0012 q23x7f2_part_0017 q23x7f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0020 : Tree := (.split [o23x6272, o23x1328, o23x1100,
    o23x1259, o23x999, o23x1719, o23x6086,
    o23x1008, o23x1040, o23x6123, o23x6466, o23x6251, o23x1637, o23x6467, o23x6403, o23x1071,
    o23x1638, o23x6468, o23x6469, o23x1017, o23x1355, o23x6470, o23x1105, o23x1722, o23x6471,
    o23x1723, o23x6472, o23x6473, o23x6230, o23x1724, o23x6150, o23x1098, o23x1726, o23x1727,
    o23x1647, o23x6152, o23x6474, o23x1728, o23x6475, o23x6476, o23x1730] q23x7f2_part_0000
    q23x7f2_part_0001 q23x7f2_part_0010 q23x7f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0021 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0022 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0023 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0024 : Tree := (.leaf [o23x6131,o23x6351])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0025 : Tree := (.leaf [o23x6469,o23x6471,o23x1304])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0026 : Tree := (.split [o23x6272, o23x1719, o23x6403,
    o23x6289, o23x1382, o23x1158, o23x6494, o23x6495, o23x6476,
   o23x6496, o23x1034] q23x7f2_part_0022 q23x7f2_part_0023 q23x7f2_part_0024 q23x7f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0027 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0028 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0029 : Tree := (.leaf [o23x6359,o23x6499,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0030 : Tree := (.leaf [o23x1719,o23x6499,o23x6163,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0031 : Tree := (.split [o23x6131, o23x6429, o23x960,
    o23x6351, o23x6423, o23x1158, o23x6497, o23x1249,
   o23x1675, o23x6465, o23x1772, o23x6498] q23x7f2_part_0027 q23x7f2_part_0028 q23x7f2_part_0029
    q23x7f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0032 : Tree := (.leaf [o23x6498])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0033 : Tree := (.leaf [o23x6131,o23x960,o23x6498])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0034 : Tree := (.leaf [o23x6085,o23x6290])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0035 : Tree := (.leaf [o23x6085,o23x1453])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0036 : Tree := (.split [o23x6318, o23x6429, o23x6306,
    o23x6301, o23x6403, o23x6500, o23x6289, o23x1559,
   o23x1116, o23x6497, o23x1249, o23x6499, o23x1675, o23x6265, o23x1429] q23x7f2_part_0032
    q23x7f2_part_0033 q23x7f2_part_0034 q23x7f2_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0037 : Tree := (.leaf [o23x1158, o23x1304])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0038 : Tree := (.leaf [o23x6429,o23x1158])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0039 : Tree := (.leaf [o23x6282,o23x6500])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0040 : Tree := (.leaf [o23x6274,o23x1559])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0041 : Tree := (.split [o23x6272, o23x1719, o23x6306,
    o23x1010, o23x6403, o23x6289, o23x1382, o23x1249,
   o23x6495, o23x6496, o23x1034] q23x7f2_part_0037 q23x7f2_part_0038 q23x7f2_part_0039
    q23x7f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0042 : Tree := (.split [o23x993, o23x1259, o23x1732,
    o23x1371, o23x1494, o23x1247, o23x1437, o23x6089,
   o23x6489, o23x1471, o23x1070, o23x6401, o23x1411, o23x6064, o23x1638, o23x1111, o23x6344,
   o23x1782, o23x1499, o23x6490, o23x6470, o23x6478, o23x1751, o23x1785, o23x6491, o23x6492,
   o23x1742, o23x1786, o23x6493, o23x6432, o23x1484, o23x1860, o23x6130, o23x1293] q23x7f2_part_0026
    q23x7f2_part_0031 q23x7f2_part_0036 q23x7f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0043 : Tree := (.leaf [o23x1260,
   o23x6489, o23x1277])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0044 : Tree := (.leaf [o23x6110,o23x6489,o23x1277])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0045 : Tree := (.leaf [o23x1475,o23x6260])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0046 : Tree := (.leaf [o23x6489,o23x1659,o23x6260])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0047 : Tree := (.split [o23x6131,
   o23x993, o23x1261, o23x6089, o23x6401, o23x6099, o23x6498, o23x6511] q23x7f2_part_0043
    q23x7f2_part_0044 q23x7f2_part_0045 q23x7f2_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0048 : Tree := (.leaf
    [o23x6131,o23x6060,o23x6110,o23x1260,o23x6247,o23x1475,o23x6099,o23x6260])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0049 : Tree := (.leaf [o23x6131])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0050 : Tree := (.leaf [o23x6131,o23x6110])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0051 : Tree := (.leaf [o23x1791])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0052 : Tree := (.leaf [o23x6131,o23x6290])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0053 : Tree := (.split [o23x6060, o23x6318, o23x6061,
    o23x6319, o23x6247, o23x6301, o23x6401, o23x1475,
   o23x6490, o23x1652, o23x6260, o23x1663, o23x6265] q23x7f2_part_0049 q23x7f2_part_0050
    q23x7f2_part_0051 q23x7f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0054 : Tree := (.leaf [o23x6131, o23x6489,
   o23x6498])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0055 : Tree := (.leaf [o23x6131,o23x6498])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0056 : Tree := (.leaf [o23x6290,o23x1663,o23x1742])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0057 : Tree := (.leaf [o23x6085,o23x6489,o23x6290])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0058 : Tree := (.split [o23x993, o23x6318, o23x1732,
    o23x6247, o23x6301, o23x1437, o23x6089, o23x6401,
   o23x1659, o23x1559, o23x1914, o23x1475, o23x1652, o23x6260] q23x7f2_part_0054 q23x7f2_part_0055
    q23x7f2_part_0056 q23x7f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0059 : Tree := (.split [o23x6429, o23x960, o23x1095,
    o23x1494, o23x6359, o23x6423, o23x1578, o23x1285,
   o23x1471, o23x1070, o23x6297, o23x1096, o23x6500, o23x6064, o23x1638, o23x1158, o23x6344,
   o23x6497, o23x1249, o23x6404, o23x972, o23x6501, o23x6502, o23x6503, o23x6504, o23x1751,
   o23x6161, o23x6479, o23x6388, o23x1727, o23x1391, o23x1675, o23x1163, o23x6505, o23x6413,
   o23x6506, o23x1785, o23x1664, o23x6338, o23x6492, o23x6507, o23x6508, o23x1767, o23x1786,
   o23x6509, o23x6309, o23x1772, o23x1536, o23x6130, o23x6510, o23x1293] q23x7f2_part_0047
    q23x7f2_part_0048 q23x7f2_part_0053 q23x7f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0060 : Tree := (.leaf [o23x6089])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0061 : Tree := (.leaf [o23x6319,o23x1663])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0062 : Tree := (.leaf [o23x6319,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0063 : Tree := (.leaf [o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0064 : Tree := (.split [o23x993, o23x6085, o23x6429,
   o23x1732, o23x1615, o23x6406, o23x6491, o23x1664] q23x7f2_part_0060 q23x7f2_part_0061
    q23x7f2_part_0062 q23x7f2_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0065 : Tree := (.leaf [o23x1732,o23x960])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0066 : Tree := (.leaf [o23x960,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0067 : Tree := (.leaf [o23x960,o23x1542,o23x6341])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0068 : Tree := (.leaf [o23x1732,o23x960,o23x1542,o23x6341])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0069 : Tree := (.split
    [o23x993,o23x6319,o23x6429,o23x1664,o23x1663] q23x7f2_part_0065 q23x7f2_part_0066
    q23x7f2_part_0067 q23x7f2_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0070 : Tree := (.leaf [o23x1732, o23x6406])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0071 : Tree := (.leaf [o23x993,o23x6513])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0072 : Tree := (.leaf [o23x6513,o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0073 : Tree := (.leaf [o23x993,o23x1368,o23x6406])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0074 : Tree := (.split [o23x6319, o23x6429, o23x6296,
    o23x1442, o23x6288, o23x1096, o23x6402, o23x1542,
   o23x1663, o23x6341] q23x7f2_part_0070 q23x7f2_part_0071 q23x7f2_part_0072 q23x7f2_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0075 : Tree := (.leaf [o23x6429,
   o23x6491])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0076 : Tree := (.leaf [o23x6319,o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0077 : Tree := (.leaf [o23x1368,o23x6319,o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0078 : Tree := (.leaf [o23x1368,o23x1626])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0079 : Tree := (.split [o23x993, o23x6085, o23x1732,
    o23x6296, o23x1542, o23x1615, o23x6406] q23x7f2_part_0075 q23x7f2_part_0076 q23x7f2_part_0077
    q23x7f2_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0080 : Tree := (.split [o23x6282, o23x1486, o23x6247,
    o23x6306, o23x1494, o23x6301, o23x1437, o23x1578,
   o23x1504, o23x1471, o23x1070, o23x6401, o23x1472, o23x6297, o23x1507, o23x6403, o23x6500,
   o23x1659, o23x6369, o23x1914, o23x6290, o23x1475, o23x1499, o23x1476, o23x972, o23x1562,
   o23x6260, o23x1675, o23x6413, o23x6506, o23x1785, o23x6512, o23x6338, o23x6265, o23x1767,
   o23x1786, o23x6432, o23x1860, o23x6309, o23x6412] q23x7f2_part_0064 q23x7f2_part_0069
    q23x7f2_part_0074 q23x7f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0085 : Tree := (.split [o23x997, o23x6086, o23x1007,
    o23x6089, o23x1842,
   o23x964, o23x1070, o23x1382, o23x6496] q23x7f2_part_0081 q23x7f2_part_0082 q23x7f2_part_0083
    q23x7f2_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0086 : Tree := (.leaf [o23x1382])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0087 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0088 : Tree := (.leaf [o23x1382])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0089 : Tree := (.leaf [o23x1382])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0090 : Tree := (.split
    [o23x6247,o23x6089,o23x6489,o23x1504,o23x6064,o23x6290,o23x1785] q23x7f2_part_0086
    q23x7f2_part_0087 q23x7f2_part_0088 q23x7f2_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0091 : Tree := (.leaf [o23x6086,o23x1899])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0092 : Tree := (.leaf [o23x6489,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0093 : Tree := (.leaf [o23x1368,o23x1626,o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0094 : Tree := (.leaf [o23x1368,o23x6086,o23x1626])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0095 : Tree := (.split
    [o23x6247,o23x1504,o23x1382,o23x6290,o23x1785,o23x6338] q23x7f2_part_0091 q23x7f2_part_0092
    q23x7f2_part_0093 q23x7f2_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0100 : Tree := (.split
    [o23x1368,o23x997,o23x6086,o23x1504,o23x1842,o23x1382] q23x7f2_part_0096 q23x7f2_part_0097
    q23x7f2_part_0098 q23x7f2_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0101 : Tree := (.split [o23x993, o23x6282, o23x6085,
    o23x1732, o23x6306, o23x1494, o23x6301, o23x1437,
   o23x1471, o23x6401, o23x1472, o23x6288, o23x6297, o23x6403, o23x6500, o23x6289, o23x1559,
   o23x6344, o23x1499, o23x1615, o23x1453, o23x6406, o23x1751, o23x6495, o23x6313, o23x1675,
   o23x6512, o23x6491, o23x6265] q23x7f2_part_0085 q23x7f2_part_0090 q23x7f2_part_0095
    q23x7f2_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0102 : Tree := (.split [o23x1497, o23x6405, o23x1405,
    o23x1244, o23x6416, o23x6248, o23x1008, o23x6485,
   o23x1556, o23x6364, o23x6408, o23x6136, o23x6384, o23x6385, o23x1745, o23x6486, o23x1763,
   o23x1614, o23x6487, o23x1778, o23x1630, o23x6414, o23x6488, o23x1029, o23x6438, o23x6409,
   o23x1647, o23x1586, o23x1696, o23x1766, o23x6285, o23x6463, o23x1402, o23x1461, o23x6464]
    q23x7f2_part_0042 q23x7f2_part_0059 q23x7f2_part_0080 q23x7f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0103 : Tree := (.leaf [o23x1002])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0104 : Tree := (.leaf [o23x1002])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0105 : Tree := (.leaf [o23x6470])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0106 : Tree := (.leaf [o23x6470])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0107 : Tree := (.split [o23x1113,
   o23x1100, o23x1259, o23x999, o23x1719, o23x6247, o23x6087, o23x6276, o23x6484, o23x6467,
   o23x6195, o23x1346, o23x6066, o23x6444, o23x6244, o23x6474, o23x6279] q23x7f2_part_0103
    q23x7f2_part_0104 q23x7f2_part_0105 q23x7f2_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0108 : Tree := (.leaf [o23x1113, o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0109 : Tree := (.leaf [o23x996,o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0110 : Tree := (.leaf [o23x1113,o23x1615])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0111 : Tree := (.leaf [o23x1113,o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0112 : Tree := (.split [o23x1100, o23x999, o23x1002,
    o23x6087, o23x6089, o23x1319,
   o23x6136, o23x6097, o23x1819, o23x6516] q23x7f2_part_0108 q23x7f2_part_0109 q23x7f2_part_0110
    q23x7f2_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0113 : Tree := (.leaf [o23x6477, o23x6097, o23x6185])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0114 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0115 : Tree := (.leaf [o23x1497,o23x1285])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0116 : Tree := (.leaf [o23x6248,o23x6097,o23x6517])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0117 : Tree := (.split [o23x1100, o23x1903, o23x6089,
    o23x6136, o23x1499, o23x6494, o23x6471, o23x1615,
   o23x1098, o23x6516] q23x7f2_part_0113 q23x7f2_part_0114 q23x7f2_part_0115 q23x7f2_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0118 : Tree := (.leaf [o23x6087, o23x6097,
   o23x6516])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0119 : Tree := (.leaf [o23x6405,o23x6469,o23x1249])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0120 : Tree := (.leaf [o23x6405,o23x1249])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0121 : Tree := (.leaf [o23x1113,o23x6087])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0122 : Tree := (.split [o23x6306, o23x1407, o23x6362,
    o23x6274, o23x1008, o23x6089, o23x6136, o23x1782,
   o23x1615, o23x6518, o23x6499, o23x6438, o23x6409, o23x6517] q23x7f2_part_0118 q23x7f2_part_0119
    q23x7f2_part_0120 q23x7f2_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0123 : Tree := (.leaf [o23x1369])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0124 : Tree := (.leaf [o23x6136,o23x6516])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0125 : Tree := (.leaf [o23x1369])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0126 : Tree := (.leaf [o23x1369])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0127 : Tree := (.split
    [o23x1113,o23x6362,o23x6087,o23x6274,o23x6469,o23x1615,o23x6474] q23x7f2_part_0123
    q23x7f2_part_0124 q23x7f2_part_0125 q23x7f2_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0128 : Tree := (.split [o23x1259, o23x1732, o23x6416,
    o23x1719, o23x964, o23x6276, o23x6312, o23x6064,
   o23x1638, o23x1355, o23x1763, o23x6470, o23x6478, o23x6514, o23x1304, o23x6515, o23x1647,
   o23x1696, o23x6279] q23x7f2_part_0112 q23x7f2_part_0117 q23x7f2_part_0122 q23x7f2_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0129 : Tree := (.leaf [o23x1113, o23x1259, o23x1719,
    o23x1903, o23x6276, o23x6515, o23x1819])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0130 : Tree := (.leaf [o23x1113, o23x1259, o23x1903])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0131 : Tree := (.leaf [o23x6282,o23x6405,o23x6409])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0132 : Tree := (.leaf [o23x1113,o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0133 : Tree := (.leaf [o23x1113,o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0134 : Tree := (.split [o23x1497, o23x1719, o23x1494,
    o23x6301, o23x964, o23x6064, o23x1559, o23x1249,
   o23x6478, o23x6512] q23x7f2_part_0130 q23x7f2_part_0131 q23x7f2_part_0132 q23x7f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0135 : Tree := (.leaf [o23x1113,o23x6282,o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0136 : Tree := (.leaf [o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0137 : Tree := (.leaf [o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0138 : Tree := (.leaf [o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0139 : Tree := (.leaf [o23x6282])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0140 : Tree := (.split
    [o23x1113,o23x6245,o23x1259,o23x1903,o23x1416] q23x7f2_part_0136 q23x7f2_part_0137
    q23x7f2_part_0138 q23x7f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0141 : Tree := (.split [o23x1732, o23x6416, o23x6306,
    o23x1407, o23x6362, o23x6087, o23x6274, o23x1008,
   o23x6312, o23x6303, o23x6344, o23x1763, o23x6470, o23x1615, o23x1453, o23x6519, o23x1383,
   o23x1385, o23x6449, o23x6499, o23x6520, o23x6517, o23x6122, o23x6279, o23x6285] q23x7f2_part_0129
    q23x7f2_part_0134 q23x7f2_part_0135 q23x7f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0142 : Tree := (.leaf [o23x6280, o23x1732, o23x6249])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0143 : Tree := (.leaf [o23x6187])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0144 : Tree := (.leaf [o23x6285])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0145 : Tree := (.leaf [o23x6187])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0146 : Tree := (.leaf [o23x6187])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0147 : Tree := (.split [o23x1732,o23x1763] q23x7f2_part_0143
    q23x7f2_part_0144 q23x7f2_part_0145 q23x7f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0148 : Tree := (.leaf [o23x6245,o23x1375])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0149 : Tree := (.leaf [o23x6245,o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0150 : Tree := (.split [o23x1113, o23x1259, o23x999,
    o23x1369, o23x6416, o23x1719, o23x6247, o23x6087,
   o23x6274, o23x6121, o23x6276, o23x6484, o23x6469, o23x6470, o23x6444, o23x6244, o23x1385,
   o23x6515, o23x6279] q23x7f2_part_0142 q23x7f2_part_0147 q23x7f2_part_0148 q23x7f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0151 : Tree := (.split [o23x6272, o23x993, o23x1492,
    o23x6246, o23x1244, o23x1371, o23x6086, o23x1007,
   o23x1247, o23x1437, o23x1409, o23x1762, o23x1010, o23x1842, o23x1110, o23x6275, o23x6466,
   o23x6251, o23x6091, o23x6371, o23x6403, o23x1116, o23x1382, o23x1017, o23x1745, o23x6254,
   o23x1019, o23x6406, o23x1751, o23x6325, o23x1795, o23x1384, o23x6482, o23x6102, o23x1737,
   o23x6495, o23x6314, o23x6481, o23x6263, o23x1797, o23x1034, o23x1697] q23x7f2_part_0107
    q23x7f2_part_0128 q23x7f2_part_0141 q23x7f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x7f2_part_0152 : Tree := (.split [] q23x7f2_part_0020 q23x7f2_part_0021
    q23x7f2_part_0102 q23x7f2_part_0151)

/-- Generated certificate tree. -/
noncomputable def q23x7f2 : Tree := q23x7f2_part_0152
theorem okq23x7f2 : (covered 23 dirs23 (3, 3, 5) (0, 1, 0) (1, 0, 1) q23x7f2 |||
  (sunMask% [
      "2010840000001z77/8z59/8z201/4z117/8z71/2z183/1z298/4000000000201004z170/1z863/",
      "4z1023/100800201004z29/2008z31/11z11/8z92/8z32/1z794/8z35/4z20/91z49/2200008z2",
      "18/2z737/4z15/44z60/8z76/4z39/1z98/1z62/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
