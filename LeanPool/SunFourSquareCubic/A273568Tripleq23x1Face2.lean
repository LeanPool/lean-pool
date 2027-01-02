/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x1f2` for the tripleq23x1face2 case. -/
noncomputable def q23x1f2Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0004 : Tree := (.split [o23x1113] q23x1f2Part0000
    q23x1f2Part0001 q23x1f2Part0002 q23x1f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0005 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0006 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0007 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0009 : Tree := (.split [o23x997] q23x1f2Part0005
    q23x1f2Part0006 q23x1f2Part0007 q23x1f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0010 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0011 : Tree := (.leaf [o23x997,o23x1734])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0012 : Tree := (.leaf [o23x1384,o23x989])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0013 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0014 : Tree := (.split [] q23x1f2Part0010 q23x1f2Part0011
    q23x1f2Part0012 q23x1f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0019 : Tree := (.split [o23x1113] q23x1f2Part0015
    q23x1f2Part0016 q23x1f2Part0017 q23x1f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0020 : Tree := (.split [o23x993, o23x994, o23x995, o23x957,
    o23x1001, o23x1732,
    o23x1733, o23x1002, o23x960, o23x1004, o23x1005, o23x962, o23x1013, o23x1171, o23x1014,
    o23x967, o23x1019, o23x1023, o23x977, o23x1024, o23x978, o23x980, o23x1066, o23x991]
    q23x1f2Part0004 q23x1f2Part0009 q23x1f2Part0014 q23x1f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0021 : Tree := (.leaf [o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0022 : Tree := (.leaf [o23x1106])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0025 : Tree := (.split [o23x994, o23x1035, o23x995, o23x957,
    o23x1018] q23x1f2Part0021 q23x1f2Part0022 q23x1f2Part0023 q23x1f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0026 : Tree := (.leaf [o23x994,o23x1109,o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0027 : Tree := (.leaf [o23x1109,o23x1035,o23x1732,o23x1374])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0028 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0029 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0030 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0031 : Tree := (.leaf [o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0032 : Tree := (.split
    [o23x994,o23x995,o23x957,o23x1733,o23x962,o23x1019,o23x1362] q23x1f2Part0028 q23x1f2Part0029
    q23x1f2Part0030 q23x1f2Part0031)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0033 : Tree := (.split [o23x993, o23x1258, o23x996, o23x1000,
    o23x1735, o23x1002, o23x960, o23x1005, o23x1247,
   o23x1013, o23x1014, o23x1174, o23x1015, o23x1107, o23x1734, o23x1102, o23x1736, o23x977,
   o23x1024, o23x978, o23x1737, o23x980, o23x982, o23x1066, o23x1229, o23x989, o23x991]
    q23x1f2Part0025 q23x1f2Part0026 q23x1f2Part0027 q23x1f2Part0032)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0034 : Tree := (.leaf [o23x957, o23x1734,
   o23x977])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0035 : Tree := (.leaf [o23x957,o23x1734,o23x977])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0036 : Tree := (.leaf [o23x1734,o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0037 : Tree := (.leaf [o23x957,o23x1406,o23x977])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0038 : Tree := (.split [o23x993, o23x994, o23x960,
   o23x1409, o23x1014, o23x1019, o23x980, o23x1066, o23x1362, o23x991] q23x1f2Part0034
    q23x1f2Part0035 q23x1f2Part0036 q23x1f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0039 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0040 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0041 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0042 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0043 : Tree := (.split [o23x993, o23x1258, o23x996, o23x1000,
    o23x1002, o23x960, o23x1734, o23x1746, o23x1066] q23x1f2Part0039 q23x1f2Part0040
    q23x1f2Part0041 q23x1f2Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0044 : Tree := (.leaf [o23x1258, o23x1066])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0045 : Tree := (.leaf [o23x1109,o23x1656])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0046 : Tree := (.leaf [o23x1497,o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0047 : Tree := (.leaf
    [o23x1267,o23x1019,o23x1611,o23x1687,o23x1066])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0048 : Tree := (.split [o23x993, o23x1492, o23x1244,
    o23x1002, o23x1341, o23x1437, o23x1248, o23x1734,
   o23x1745, o23x1709, o23x1521] q23x1f2Part0044 q23x1f2Part0045 q23x1f2Part0046
    q23x1f2Part0047)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0049 : Tree := (.leaf [o23x994, o23x1113, o23x991])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0050 : Tree := (.leaf [o23x994,o23x1734])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0051 : Tree := (.leaf [o23x1341,o23x1451,o23x1521,o23x1748])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0052 : Tree := (.leaf [o23x994,o23x1113,o23x991])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0053 : Tree := (.split [o23x993, o23x1492, o23x996, o23x1001,
    o23x1002, o23x1406, o23x1437, o23x1267, o23x1019,
   o23x1709, o23x1687, o23x1066, o23x1747] q23x1f2Part0049 q23x1f2Part0050 q23x1f2Part0051
    q23x1f2Part0052)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0054 : Tree := (.split [o23x995, o23x1732, o23x1735,
    o23x1733, o23x1005, o23x1738, o23x1374, o23x1078, o23x964,
   o23x1471, o23x1377, o23x1262, o23x1107, o23x1711, o23x1736, o23x1493, o23x1384, o23x1739,
   o23x1740, o23x1737, o23x1741, o23x1742, o23x1743, o23x1620, o23x1425, o23x1667, o23x1065,
   o23x1229, o23x1354, o23x1153, o23x1744, o23x1429] q23x1f2Part0038 q23x1f2Part0043
    q23x1f2Part0048 q23x1f2Part0053)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0055 : Tree := (.leaf [o23x957, o23x1426])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0056 : Tree := (.leaf [o23x957,o23x1736])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0057 : Tree := (.leaf [o23x1749,o23x1428])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0058 : Tree := (.leaf [o23x957,o23x1387])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0059 : Tree := (.split [o23x993, o23x994, o23x1113, o23x995,
    o23x1733, o23x1023, o23x1384, o23x1024, o23x1025,
   o23x991, o23x1429] q23x1f2Part0055 q23x1f2Part0056 q23x1f2Part0057 q23x1f2Part0058)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0060 : Tree := (.split [o23x1103, o23x1328, o23x1104,
    o23x1259, o23x999, o23x1719, o23x1003,
    o23x1318, o23x1008, o23x1720, o23x1009, o23x1040, o23x1043, o23x1625, o23x1410, o23x1012,
    o23x965, o23x1501, o23x1637, o23x1498, o23x1053, o23x1071, o23x1638, o23x1017, o23x1415,
    o23x1721, o23x1355, o23x1105, o23x1722, o23x1356, o23x1723, o23x1026, o23x1418, o23x1724,
    o23x1725, o23x1098, o23x1028, o23x1726, o23x1727, o23x1647, o23x1728, o23x1729, o23x1730,
    o23x1257, o23x1731, o23x988] q23x1f2Part0020 q23x1f2Part0033 q23x1f2Part0054
    q23x1f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0061 : Tree := (.leaf [o23x993, o23x1258,
   o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0062 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0063 : Tree := (.leaf [o23x1080,o23x1269,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0064 : Tree := (.leaf [o23x1080,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0065 : Tree := (.leaf [o23x1328])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0066 : Tree := (.split [o23x1261, o23x1656, o23x1047,
    o23x1759, o23x1051, o23x1174, o23x1252, o23x1740,
   o23x1144] q23x1f2Part0062 q23x1f2Part0063 q23x1f2Part0064 q23x1f2Part0065)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0067 : Tree := (.leaf [o23x1328, o23x1261, o23x1047,
    o23x1272])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0068 : Tree := (.leaf
    [o23x1261,o23x1294,o23x1047,o23x1759,o23x1080,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0069 : Tree := (.leaf
    [o23x1261,o23x1294,o23x1759,o23x1080,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0070 : Tree := (.leaf [o23x1328,o23x1294,o23x1374,o23x1272])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0071 : Tree := (.split [o23x1656, o23x1592, o23x1174,
    o23x1498, o23x1760, o23x1583, o23x1740, o23x1144,
   o23x1761, o23x1667] q23x1f2Part0067 q23x1f2Part0068 q23x1f2Part0069 q23x1f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0072 : Tree := (.leaf [o23x993, o23x1732,
   o23x1009, o23x1174])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0073 : Tree := (.leaf
    [o23x1009,o23x1047,o23x1174,o23x1144,o23x1761])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0074 : Tree := (.leaf [o23x1732,o23x1740,o23x1620])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0075 : Tree := (.leaf [o23x993,o23x995])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0076 : Tree := (.split [o23x1328, o23x1258, o23x1656,
    o23x1002, o23x1374, o23x991] q23x1f2Part0072 q23x1f2Part0073 q23x1f2Part0074
    q23x1f2Part0075)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0077 : Tree := (.split [o23x1103, o23x1035, o23x1259,
    o23x1735, o23x959,
   o23x960, o23x1106, o23x1005, o23x1076, o23x1040, o23x1756, o23x962, o23x1277, o23x1078,
   o23x1043, o23x964, o23x1013, o23x1050, o23x1052, o23x1249, o23x1757, o23x1359, o23x1083,
   o23x1085, o23x1217, o23x1242, o23x1063, o23x1758, o23x1257] q23x1f2Part0061 q23x1f2Part0066
    q23x1f2Part0071 q23x1f2Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0078 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0079 : Tree := (.leaf [o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0080 : Tree := (.leaf [o23x1297])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0081 : Tree := (.leaf [o23x1257])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0082 : Tree := (.split [o23x1103, o23x1656, o23x1735,
    o23x1294, o23x1040, o23x1762, o23x1047, o23x1194,
   o23x1269] q23x1f2Part0078 q23x1f2Part0079 q23x1f2Part0080 q23x1f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0083 : Tree := (.leaf [o23x1103, o23x955])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0084 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0085 : Tree := (.leaf [o23x1497,o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0086 : Tree := (.leaf [o23x1497,o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0087 : Tree := (.split [o23x1294, o23x1040, o23x964,
    o23x1047, o23x1184, o23x1051, o23x1287, o23x1160,
   o23x1194, o23x1127, o23x1297, o23x1295, o23x1242] q23x1f2Part0083 q23x1f2Part0084
    q23x1f2Part0085 q23x1f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0088 : Tree := (.leaf
    [o23x1497,o23x1103,o23x1294,o23x1184,o23x1763,o23x1194,o23x1295])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0089 : Tree := (.leaf [o23x1047, o23x1269])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0090 : Tree := (.leaf [o23x1497,o23x1184])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0091 : Tree := (.leaf [o23x1497,o23x1184])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0092 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0093 : Tree := (.split [o23x1103, o23x1656, o23x1735,
    o23x1294, o23x1040, o23x1762, o23x1763, o23x1194,
   o23x1297] q23x1f2Part0089 q23x1f2Part0090 q23x1f2Part0091 q23x1f2Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0094 : Tree := (.split [o23x1035, o23x1260, o23x1261,
    o23x1093, o23x960, o23x1106, o23x1076, o23x1462, o23x962,
   o23x1277, o23x1078, o23x1043, o23x1193, o23x1121, o23x1013, o23x1759, o23x1556, o23x1080,
   o23x1050, o23x1174, o23x1280, o23x1289, o23x1052, o23x970, o23x1281, o23x1266, o23x1083,
   o23x1085, o23x979, o23x1583, o23x1740, o23x1163, o23x1199, o23x1292, o23x1063, o23x1401]
    q23x1f2Part0082 q23x1f2Part0087 q23x1f2Part0088 q23x1f2Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0095 : Tree := (.leaf [o23x1035, o23x995])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0096 : Tree := (.leaf [o23x1035,o23x1184,o23x1295])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0097 : Tree := (.leaf [o23x995,o23x1536])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0098 : Tree := (.leaf [o23x995,o23x1242])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0099 : Tree := (.split [o23x1103, o23x1155, o23x1259,
    o23x1735, o23x1762, o23x1759, o23x1080, o23x1194, o23x979] q23x1f2Part0095 q23x1f2Part0096
    q23x1f2Part0097 q23x1f2Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0100 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0101 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0102 : Tree := (.leaf
    [o23x995,o23x1635,o23x1578,o23x1121,o23x1770])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0103 : Tree := (.leaf [o23x995,o23x1735,o23x1578,o23x1771])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0104 : Tree := (.split [o23x1103, o23x1768, o23x1759,
    o23x1209, o23x1184, o23x1080, o23x1281, o23x1194,
   o23x1295, o23x981, o23x1136, o23x1769, o23x1536] q23x1f2Part0100 q23x1f2Part0101
    q23x1f2Part0102 q23x1f2Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0105 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0106 : Tree := (.leaf [o23x1103,o23x1096])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0107 : Tree := (.leaf [o23x1096,o23x981])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0108 : Tree := (.leaf [o23x1096])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0109 : Tree := (.split [o23x995, o23x1259, o23x1635,
    o23x1768, o23x1578, o23x1080, o23x1295, o23x1196,
   o23x1660, o23x1771, o23x1772, o23x1460, o23x1643] q23x1f2Part0105 q23x1f2Part0106
    q23x1f2Part0107 q23x1f2Part0108)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0110 : Tree := (.leaf [o23x1774, o23x1742])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0111 : Tree := (.leaf [o23x1080,o23x1295])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0112 : Tree := (.leaf [o23x1635,o23x1080])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0113 : Tree := (.leaf [o23x1635,o23x1295])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0114 : Tree := (.split [o23x1103, o23x995, o23x1259,
    o23x1732, o23x1735, o23x1614, o23x1771, o23x1773,
   o23x1536] q23x1f2Part0110 q23x1f2Part0111 q23x1f2Part0112 q23x1f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0115 : Tree := (.split [o23x1497, o23x1260, o23x1261,
    o23x960, o23x1106, o23x1294, o23x1372, o23x1592,
   o23x1207, o23x1008, o23x1462, o23x1078, o23x1193, o23x1471, o23x1540, o23x1556, o23x1287,
   o23x1745, o23x1763, o23x1764, o23x1297, o23x1291, o23x1163, o23x1292, o23x1664, o23x1663,
   o23x985, o23x1765, o23x1766, o23x1142, o23x1553, o23x1758, o23x1767, o23x1401] q23x1f2Part0099
    q23x1f2Part0104 q23x1f2Part0109 q23x1f2Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0116 : Tree := (.leaf [o23x1035, o23x1258, o23x1002,
    o23x1009])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0117 : Tree := (.leaf [o23x1035,o23x1258,o23x1002])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0118 : Tree := (.leaf [o23x1497,o23x1076])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0119 : Tree := (.leaf
    [o23x1258,o23x1492,o23x1076,o23x1410,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0120 : Tree := (.split [o23x1328, o23x1155, o23x1732,
    o23x1733,
   o23x960, o23x1757, o23x1026, o23x1724, o23x1242, o23x1425, o23x1229, o23x989] q23x1f2Part0116
    q23x1f2Part0117 q23x1f2Part0118 q23x1f2Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0121 : Tree := (.leaf [o23x1035, o23x1328])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0122 : Tree := (.leaf [o23x1035,o23x1261])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0123 : Tree := (.leaf [o23x1328,o23x1261])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0124 : Tree := (.leaf [o23x1328,o23x1732])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0125 : Tree := (.split [o23x1497, o23x1155, o23x1294,
    o23x1556, o23x1763, o23x1764, o23x1026, o23x1766,
   o23x1242, o23x1767, o23x1229] q23x1f2Part0121 q23x1f2Part0122 q23x1f2Part0123
    q23x1f2Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0126 : Tree := (.leaf [o23x1155, o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0127 : Tree := (.leaf [o23x1261,o23x1155])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0128 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0129 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0130 : Tree := (.split [o23x1497, o23x1328, o23x1732,
    o23x1374, o23x1556, o23x1745, o23x1763, o23x1709,
   o23x1766] q23x1f2Part0126 q23x1f2Part0127 q23x1f2Part0128 q23x1f2Part0129)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0131 : Tree := (.leaf [o23x1026,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0134 : Tree := (.leaf [o23x1026,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0135 : Tree := (.split
    [o23x993,o23x1497,o23x1732,o23x1763,o23x1709] q23x1f2Part0131 q23x1f2Part0132
    q23x1f2Part0133 q23x1f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0136 : Tree := (.split [o23x1103, o23x995, o23x1656,
    o23x1259, o23x1735, o23x959, o23x1106, o23x1005, o23x1592,
   o23x1462, o23x1078, o23x1043, o23x1762, o23x1377, o23x1775, o23x1498, o23x1734, o23x1114,
   o23x1355, o23x1760, o23x1083, o23x1776, o23x1662, o23x1740, o23x1774, o23x1742, o23x1758,
   o23x1761, o23x1667, o23x988, o23x1777] q23x1f2Part0120 q23x1f2Part0125 q23x1f2Part0130
    q23x1f2Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0137 : Tree := (.split [o23x1109, o23x1256, o23x1000,
    o23x1244, o23x1341, o23x1247, o23x1248, o23x1070,
   o23x1208, o23x1176, o23x1721, o23x1736, o23x1250, o23x971, o23x1056, o23x1265, o23x1057,
   o23x1750, o23x1751, o23x1025, o23x1268, o23x1739, o23x1752, o23x1753, o23x1644, o23x1754,
   o23x1422, o23x1730, o23x1275, o23x1203, o23x1210, o23x1755, o23x1254, o23x1255, o23x1243,
   o23x1354, o23x1153, o23x1293] q23x1f2Part0077 q23x1f2Part0094 q23x1f2Part0115
    q23x1f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0138 : Tree := (.leaf [o23x1026, o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0141 : Tree := (.leaf [o23x1026,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0142 : Tree := (.split [o23x1109, o23x1103, o23x1735,
    o23x1736, o23x1611] q23x1f2Part0138 q23x1f2Part0139 q23x1f2Part0140 q23x1f2Part0141)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0143 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0144 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0145 : Tree := (.leaf [o23x1539,o23x1636])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0146 : Tree := (.leaf [o23x1539,o23x1429])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0147 : Tree := (.split [o23x1109, o23x998, o23x1735, o23x964,
    o23x1176, o23x1721, o23x1736, o23x1754, o23x1354] q23x1f2Part0143 q23x1f2Part0144
    q23x1f2Part0145 q23x1f2Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0148 : Tree := (.leaf [o23x998, o23x1735])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0149 : Tree := (.leaf [o23x998,o23x1636])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0150 : Tree := (.leaf [o23x1430,o23x1636])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0151 : Tree := (.leaf [o23x1430,o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0152 : Tree := (.split [o23x1109, o23x1539, o23x1095,
    o23x1176, o23x1736, o23x1615, o23x1788, o23x1611,
   o23x1754, o23x1772, o23x1429] q23x1f2Part0148 q23x1f2Part0149 q23x1f2Part0150
    q23x1f2Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0153 : Tree := (.leaf [o23x1104, o23x997, o23x1007, o23x1472,
    o23x1026])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0154 : Tree := (.leaf [o23x1109,o23x1472])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0155 : Tree := (.leaf [o23x1430,o23x997,o23x1406])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0156 : Tree := (.leaf [o23x1430,o23x997,o23x1406,o23x1110])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0157 : Tree := (.split [o23x1539, o23x998, o23x1735,
    o23x1719, o23x1372, o23x1019, o23x1020, o23x1611,
   o23x1383, o23x1789, o23x1429] q23x1f2Part0153 q23x1f2Part0154 q23x1f2Part0155
    q23x1f2Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0158 : Tree := (.split [o23x993, o23x1284, o23x995, o23x1259,
    o23x1732,
   o23x1371, o23x1494, o23x1437, o23x1720, o23x1471, o23x1070, o23x1411, o23x1208, o23x1111,
   o23x969, o23x1782, o23x1499, o23x1770, o23x1711, o23x1783, o23x1299, o23x1751, o23x1784,
   o23x1384, o23x1774, o23x1785, o23x1742, o23x1786, o23x1484, o23x1787, o23x1293] q23x1f2Part0142
    q23x1f2Part0147 q23x1f2Part0152 q23x1f2Part0157)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0159 : Tree := (.leaf [o23x1260, o23x1663])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0160 : Tree := (.leaf [o23x1260,o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0161 : Tree := (.leaf [o23x1475,o23x1663])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0162 : Tree := (.leaf [o23x1774,o23x1742])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0163 : Tree := (.split [o23x993, o23x1261, o23x995, o23x1732,
    o23x1735, o23x1128, o23x1791, o23x1730,
   o23x1243] q23x1f2Part0159 q23x1f2Part0160 q23x1f2Part0161 q23x1f2Part0162)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0164 : Tree := (.leaf [o23x1287])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0165 : Tree := (.leaf [o23x1287,o23x1395])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0166 : Tree := (.leaf [o23x993,o23x1287])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0167 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0168 : Tree := (.split [o23x1260, o23x1261, o23x995,
    o23x1193, o23x1759, o23x1475, o23x1250, o23x1056,
   o23x1764, o23x1265, o23x1512, o23x1196, o23x1663, o23x1791] q23x1f2Part0164 q23x1f2Part0165
    q23x1f2Part0166 q23x1f2Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0169 : Tree := (.leaf [o23x1261, o23x1732, o23x1720,
   o23x1791])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0170 : Tree := (.leaf
    [o23x1260,o23x1261,o23x1504,o23x1193,o23x1734])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0171 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0172 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0173 : Tree := (.split [o23x993, o23x1768, o23x1759,
    o23x1593, o23x1475, o23x1569, o23x1579, o23x1652,
   o23x1792, o23x1128, o23x1663, o23x1395, o23x1535] q23x1f2Part0169 q23x1f2Part0170
    q23x1f2Part0171 q23x1f2Part0172)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0174 : Tree := (.leaf [o23x1259, o23x1615])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0175 : Tree := (.leaf [o23x1261,o23x1128])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0176 : Tree := (.leaf [o23x1430,o23x1569,o23x1663])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0177 : Tree := (.leaf [o23x1430,o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0178 : Tree := (.split [o23x993, o23x995, o23x1539, o23x1732,
    o23x1768, o23x1475, o23x1579, o23x1394] q23x1f2Part0174 q23x1f2Part0175 q23x1f2Part0176
    q23x1f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0179 : Tree := (.split [o23x1109, o23x1635, o23x1636,
    o23x960, o23x1095, o23x1494, o23x1372, o23x1578,
   o23x1078, o23x1285, o23x1248, o23x1471, o23x1070, o23x1208, o23x1096, o23x1176, o23x1158,
   o23x1721, o23x1736, o23x972, o23x1232, o23x1788, o23x1751, o23x1297, o23x1295, o23x1660,
   o23x1727, o23x1391, o23x1754, o23x1163, o23x1527, o23x1790, o23x1664, o23x1553, o23x1772]
    q23x1f2Part0163 q23x1f2Part0168 q23x1f2Part0173 q23x1f2Part0178)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0180 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0181 : Tree := (.leaf [o23x1109,o23x1569])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0182 : Tree := (.leaf [o23x1109,o23x1569])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0183 : Tree := (.leaf [o23x1434,o23x1642])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0184 : Tree := (.split [o23x993, o23x1284, o23x1732,
    o23x1095, o23x1720, o23x1441, o23x1736,
   o23x1579, o23x1664] q23x1f2Part0180 q23x1f2Part0181 q23x1f2Part0182 q23x1f2Part0183)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0185 : Tree := (.leaf
    [o23x993,o23x1109,o23x1095,o23x1569,o23x1736,o23x1579,o23x1663])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0186 : Tree := (.leaf [o23x993, o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0187 : Tree := (.leaf [o23x993,o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0188 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0189 : Tree := (.leaf [o23x993,o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0190 : Tree := (.split [o23x1095, o23x1434, o23x1374,
    o23x1441, o23x1096, o23x1446, o23x1569, o23x1543,
   o23x1579, o23x1511, o23x1615, o23x1664, o23x1663] q23x1f2Part0186 q23x1f2Part0187
    q23x1f2Part0188 q23x1f2Part0189)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0191 : Tree := (.leaf [o23x1019])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0192 : Tree := (.leaf [o23x1664])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0193 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0194 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0195 : Tree := (.split [o23x993, o23x1284, o23x1732,
    o23x1095, o23x1434, o23x1720, o23x1441, o23x1579,
   o23x1642] q23x1f2Part0191 q23x1f2Part0192 q23x1f2Part0193 q23x1f2Part0194)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0196 : Tree := (.split [o23x1430, o23x1486, o23x1635,
    o23x1636, o23x1494, o23x1372, o23x1407, o23x1768,
   o23x1437, o23x1578, o23x1504, o23x1471, o23x1649, o23x1376, o23x1070, o23x1472, o23x1378,
   o23x1558, o23x1650, o23x1659, o23x1559, o23x1176, o23x1447, o23x1475, o23x1652, o23x972,
   o23x1453, o23x1660, o23x1785, o23x1201, o23x1481, o23x1394, o23x1590, o23x1553, o23x1484,
   o23x1301] q23x1f2Part0184 q23x1f2Part0185 q23x1f2Part0190 q23x1f2Part0195)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0197 : Tree := (.leaf [o23x1103, o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0198 : Tree := (.leaf [o23x1735,o23x1236,o23x1785])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0199 : Tree := (.leaf [o23x1110,o23x1558,o23x1783,o23x1519])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0200 : Tree := (.leaf [o23x1103,o23x1735,o23x1110,o23x1558])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0201 : Tree := (.split [o23x1284, o23x997, o23x998, o23x1406,
    o23x964, o23x1387] q23x1f2Part0197 q23x1f2Part0198 q23x1f2Part0199 q23x1f2Part0200)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0202 : Tree := (.leaf [o23x998, o23x1095, o23x964, o23x1645])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0203 : Tree := (.leaf
    [o23x1636,o23x1095,o23x1768,o23x1475,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0204 : Tree := (.leaf
    [o23x1636,o23x1095,o23x1434,o23x1768,o23x1475,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0205 : Tree := (.leaf [o23x998,o23x1636,o23x1434,o23x1645])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0206 : Tree := (.split [o23x1284, o23x1208, o23x1558,
    o23x1111, o23x1783, o23x1299, o23x1519, o23x1785,
   o23x1201, o23x1794] q23x1f2Part0202 q23x1f2Part0203 q23x1f2Part0204 q23x1f2Part0205)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0207 : Tree := (.leaf [o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0208 : Tree := (.leaf [o23x1475,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0209 : Tree := (.leaf [o23x1475,o23x1642,o23x1553])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0210 : Tree := (.leaf [o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0211 : Tree := (.split [o23x1284, o23x1636, o23x1434,
    o23x1768, o23x1558, o23x1446, o23x1519, o23x1785,
   o23x1634] q23x1f2Part0207 q23x1f2Part0208 q23x1f2Part0209 q23x1f2Part0210)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0212 : Tree := (.leaf [o23x1103,o23x1368,o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0213 : Tree := (.split [o23x993, o23x1430, o23x995, o23x1732,
    o23x1371, o23x1494, o23x1372, o23x1407, o23x1437,
   o23x1374, o23x1441, o23x1471, o23x1649, o23x1376, o23x1793, o23x1411, o23x1472, o23x1559,
   o23x1447, o23x1628, o23x1019, o23x1615, o23x1453, o23x1751, o23x1601, o23x1481, o23x1789,
   o23x1715, o23x1484] q23x1f2Part0201 q23x1f2Part0206 q23x1f2Part0211 q23x1f2Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0214 : Tree := (.split [o23x1497, o23x1256, o23x1405,
    o23x1244, o23x1592, o23x1008, o23x1462, o23x1625,
   o23x1700, o23x1556, o23x1745, o23x1763, o23x1614, o23x1629, o23x1778, o23x1630, o23x1709,
   o23x1521, o23x1662, o23x1029, o23x1773, o23x1647, o23x1594, o23x1586, o23x1271, o23x1779,
   o23x1780, o23x1641, o23x1696, o23x1766, o23x1758, o23x1781, o23x1402, o23x1632, o23x1460,
   o23x1643, o23x1461, o23x1428] q23x1f2Part0158 q23x1f2Part0179 q23x1f2Part0196
    q23x1f2Part0213)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0215 : Tree := (.leaf [o23x1369, o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0216 : Tree := (.leaf [o23x1023,o23x1025])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0217 : Tree := (.leaf [o23x1369,o23x1763])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0218 : Tree := (.leaf [o23x1369,o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0219 : Tree := (.split [o23x994, o23x1113, o23x1103,
    o23x1259, o23x1719, o23x1387, o23x1026,
   o23x1426, o23x1427, o23x988, o23x1428] q23x1f2Part0215 q23x1f2Part0216 q23x1f2Part0217
    q23x1f2Part0218)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0220 : Tree := (.leaf [o23x994, o23x1113, o23x1387])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0221 : Tree := (.leaf [o23x1700,o23x1722,o23x1066,o23x1153])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0222 : Tree := (.leaf [o23x1113,o23x1770])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0223 : Tree := (.leaf [o23x994,o23x1113,o23x1387])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0224 : Tree := (.split [o23x1103, o23x1329,
   o23x1104, o23x999, o23x1002, o23x1406, o23x1043, o23x1267, o23x1451, o23x1804, o23x1257,
   o23x1687, o23x1354] q23x1f2Part0220 q23x1f2Part0221 q23x1f2Part0222 q23x1f2Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0225 : Tree := (.leaf [o23x1267, o23x1451, o23x1257,
    o23x1687, o23x1229])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0226 : Tree := (.leaf [o23x1497,o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0227 : Tree := (.leaf [o23x1497,o23x1284])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0228 : Tree := (.leaf [o23x997,o23x1451])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0229 : Tree := (.split [o23x1103, o23x1104, o23x1256,
    o23x1406, o23x1008, o23x1043, o23x1700, o23x1770,
   o23x1721, o23x1354, o23x1153] q23x1f2Part0225 q23x1f2Part0226 q23x1f2Part0227
    q23x1f2Part0228)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0230 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0231 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0232 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0233 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0234 : Tree := (.split [o23x1103, o23x1329, o23x997,
    o23x1405, o23x1372, o23x1406, o23x1770, o23x1805,
   o23x1451] q23x1f2Part0230 q23x1f2Part0231 q23x1f2Part0232 q23x1f2Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0235 : Tree := (.leaf [o23x1369, o23x1002, o23x1023])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0236 : Tree := (.leaf [o23x1770,o23x1721])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0237 : Tree := (.leaf [o23x1369,o23x1770,o23x1383])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0238 : Tree := (.leaf [o23x1369,o23x1770,o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0239 : Tree := (.split [o23x1113, o23x1103, o23x1372,
    o23x1408, o23x1012, o23x1451, o23x1716, o23x1387,
   o23x1393, o23x1257] q23x1f2Part0235 q23x1f2Part0236 q23x1f2Part0237 q23x1f2Part0238)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0240 : Tree := (.split [o23x1259, o23x1732, o23x1735,
    o23x1719, o23x1374, o23x1078, o23x964, o23x1471,
   o23x1801, o23x1411, o23x1495, o23x1638, o23x969, o23x1355, o23x1763, o23x1105, o23x1450,
   o23x1236, o23x1020, o23x1299, o23x1802, o23x1709, o23x1611, o23x1521, o23x1749, o23x1026,
   o23x1803, o23x1774, o23x1729, o23x1785, o23x1696, o23x988] q23x1f2Part0224 q23x1f2Part0229
    q23x1f2Part0234 q23x1f2Part0239)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0241 : Tree := (.leaf [o23x1749])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0242 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0243 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0244 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0245 : Tree := (.split [o23x1113, o23x1259, o23x1369,
    o23x1719, o23x1376, o23x1716, o23x1257] q23x1f2Part0241 q23x1f2Part0242 q23x1f2Part0243
    q23x1f2Part0244)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0246 : Tree := (.leaf [o23x1497,o23x1430,o23x1735,o23x964])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0247 : Tree := (.leaf [o23x1497,o23x1113,o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0248 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0250 : Tree := (.leaf [o23x1494])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0251 : Tree := (.leaf [o23x1258])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0252 : Tree := (.split
    [o23x1113,o23x1430,o23x1259,o23x1369,o23x1416] q23x1f2Part0248 q23x1f2Part0249
    q23x1f2Part0250 q23x1f2Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0253 : Tree := (.split [o23x1103, o23x1329, o23x997,
    o23x1405, o23x1732, o23x1372, o23x1406, o23x1407,
   o23x1408, o23x1625, o23x1411, o23x1414, o23x1495, o23x1558, o23x1770, o23x1264, o23x1763,
   o23x1451, o23x1611, o23x1383, o23x1387, o23x1026, o23x1729, o23x1393, o23x1396, o23x1403,
   o23x1427] q23x1f2Part0245 q23x1f2Part0246 q23x1f2Part0247 q23x1f2Part0252)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0255 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0257 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0258 : Tree := (.split [o23x994] q23x1f2Part0254
    q23x1f2Part0255 q23x1f2Part0256 q23x1f2Part0257)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0259 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0260 : Tree := (.leaf [o23x1383,o23x988])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0261 : Tree := (.leaf [o23x1258,o23x1770])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0262 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0263 : Tree := (.split [] q23x1f2Part0259 q23x1f2Part0260
    q23x1f2Part0261 q23x1f2Part0262)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0265 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0266 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0267 : Tree := (.leaf [o23x1430])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0268 : Tree := (.split [o23x1258] q23x1f2Part0264
    q23x1f2Part0265 q23x1f2Part0266 q23x1f2Part0267)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0269 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0272 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0273 : Tree := (.split [o23x994] q23x1f2Part0269
    q23x1f2Part0270 q23x1f2Part0271 q23x1f2Part0272)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0274 : Tree := (.split [o23x1113, o23x1103, o23x1259,
    o23x999, o23x1369, o23x1735, o23x1719, o23x1003,
   o23x1372, o23x1406, o23x1407, o23x1554, o23x1408, o23x1376, o23x1411, o23x1379, o23x1451,
   o23x1387, o23x1026, o23x1393, o23x1257, o23x1403, o23x1426] q23x1f2Part0258 q23x1f2Part0263
    q23x1f2Part0268 q23x1f2Part0273)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0275 : Tree := (.split [o23x993, o23x1492, o23x995, o23x998,
    o23x1001, o23x1733, o23x1004, o23x1007, o23x1247,
   o23x1437, o23x1409, o23x1762, o23x1248, o23x1441, o23x1110, o23x1683, o23x1445, o23x1465,
   o23x1262, o23x1263, o23x1111, o23x1116, o23x1382, o23x1017, o23x1415, o23x1711, o23x1745,
   o23x1493, o23x1019, o23x1795, o23x1384, o23x1737, o23x1773, o23x1488, o23x1796, o23x1794,
   o23x1797, o23x1034, o23x1765, o23x1798, o23x1275, o23x1799, o23x1748, o23x1712, o23x1800,
   o23x1429] q23x1f2Part0219 q23x1f2Part0240 q23x1f2Part0253 q23x1f2Part0274)
/-- Generated certificate helper. -/
noncomputable def q23x1f2Part0276 : Tree := (.split [] q23x1f2Part0060 q23x1f2Part0137
    q23x1f2Part0214 q23x1f2Part0275)

/-- Generated certificate tree. -/
noncomputable def q23x1f2 : Tree := q23x1f2Part0276
theorem okq23x1f2 : (covered 23 dirs23 (0, 4, 4) (0, 1, 0) (1, 0, 1) q23x1f2 |||
  (sunMask% [
      "4z75/1z136/22000004z22/11z38/8z180/1z156/4z49/1041000000082z19/1z37/40008z15/2",
      "z325/2z137/2z98/1z21/10310800000000010210000001621z16/8000442210000004z103/2z2",
      "06/204z24/4z98/280028z38/8001z77/2z23/42z10/1z31/1002cz10/1002c00000025az29/c0",
      "210000000002z67/12z22/2z14/1z28/9022d00000000068z11/1az29/802900000000021z46/4",
      "z87/10308z21/608z20/4z1067/8z167/1z80/4z13/943420000000081z11/68400000008z12/5",
      "08840008z231/8z55/8z206/800820000000041z40/4z25/42z30/2z132/1z192/44z10/2z345/",
      "808z14/1z194/1z226/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
