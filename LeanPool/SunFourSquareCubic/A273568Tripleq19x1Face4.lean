/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x1f4` for the tripleq19x1face4 case. -/
noncomputable def q19x1f4_part_0000 : Tree := (.leaf [o19x843, o19x1452])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0001 : Tree := (.leaf [o19x816,o19x1574])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0002 : Tree := (.leaf [o19x843,o19x1452])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0003 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0004 : Tree := (.leaf [o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0005 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0006 : Tree := (.leaf [o19x1575])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0007 : Tree := (.split [o19x1521,o19x1574] q19x1f4_part_0003
    q19x1f4_part_0004 q19x1f4_part_0005 q19x1f4_part_0006)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0008 : Tree := (.split [o19x811, o19x812, o19x814, o19x888,
    o19x763, o19x764, o19x817, o19x768,
    o19x820, o19x775, o19x884, o19x1064, o19x779, o19x782, o19x1516, o19x787, o19x836, o19x837,
    o19x839, o19x803, o19x1186, o19x1519] q19x1f4_part_0000 q19x1f4_part_0001 q19x1f4_part_0002
    q19x1f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0009 : Tree := (.leaf [o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0010 : Tree := (.leaf [o19x831])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0013 : Tree := (.split [o19x811, o19x845, o19x814, o19x817,
    o19x787] q19x1f4_part_0009 q19x1f4_part_0010 q19x1f4_part_0011 q19x1f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0014 : Tree := (.leaf [o19x811,o19x969,o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0015 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0016 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0017 : Tree := (.leaf [o19x836,o19x1575])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0018 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0019 : Tree := (.split
    [o19x811,o19x814,o19x817,o19x780,o19x787] q19x1f4_part_0015 q19x1f4_part_0016 q19x1f4_part_0017
    q19x1f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0020 : Tree := (.leaf
    [o19x969,o19x845,o19x1059,o19x851,o19x1135])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0021 : Tree := (.split [o19x812, o19x1076, o19x813, o19x888,
    o19x764, o19x971, o19x768, o19x820, o19x846,
   o19x849, o19x1116, o19x775, o19x777, o19x779, o19x830, o19x833, o19x905, o19x892, o19x1051,
   o19x835, o19x837, o19x1574, o19x1576, o19x1531, o19x839, o19x801, o19x1534, o19x803, o19x1485,
   o19x1577, o19x1578, o19x1519, o19x1579] q19x1f4_part_0013 q19x1f4_part_0014 q19x1f4_part_0019
    q19x1f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0022 : Tree := (.leaf [o19x811, o19x812, o19x843, o19x814,
    o19x1169, o19x817, o19x822, o19x1174, o19x836,
   o19x1574, o19x1184, o19x1186, o19x1575])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0023 : Tree := (.leaf [o19x846, o19x849, o19x1179, o19x836])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0024 : Tree := (.leaf [o19x846,o19x1059,o19x849,o19x1187])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0025 : Tree := (.leaf [o19x1362,o19x836])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0026 : Tree := (.leaf [o19x1362,o19x1386,o19x846,o19x1059])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0027 : Tree := (.split [o19x811, o19x812, o19x764, o19x971,
    o19x817, o19x775, o19x1064, o19x839, o19x803,
   o19x1577, o19x1186] q19x1f4_part_0023 q19x1f4_part_0024 q19x1f4_part_0025 q19x1f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0028 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0029 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0030 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0031 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0032 : Tree := (.split [o19x812, o19x1076, o19x813, o19x1231,
    o19x764, o19x971, o19x1058, o19x846, o19x1059,
   o19x849, o19x851, o19x891, o19x1064, o19x833, o19x1270, o19x1531, o19x839, o19x803, o19x1577]
    q19x1f4_part_0028 q19x1f4_part_0029 q19x1f4_part_0030 q19x1f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0033 : Tree := (.leaf [o19x811, o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0034 : Tree := (.leaf
    [o19x811,o19x764,o19x1059,o19x839,o19x1187])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0035 : Tree := (.leaf [o19x811,o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0036 : Tree := (.leaf [o19x1005,o19x770,o19x1178])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0037 : Tree := (.split [o19x812, o19x813, o19x1189, o19x1231,
    o19x1170, o19x1362, o19x817, o19x1386, o19x1174,
   o19x988, o19x1585, o19x836, o19x1577, o19x1184, o19x1186] q19x1f4_part_0033 q19x1f4_part_0034
    q19x1f4_part_0035 q19x1f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0038 : Tree := (.leaf [o19x1076, o19x813,
   o19x764, o19x817, o19x1577, o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0039 : Tree := (.leaf [o19x969,o19x1409,o19x1064,o19x1579])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0040 : Tree := (.leaf
    [o19x1170,o19x988,o19x1586,o19x1577,o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0041 : Tree := (.leaf [o19x1303,o19x969,o19x1184])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0042 : Tree := (.split [o19x812, o19x1189, o19x1231,
    o19x1362, o19x1058, o19x1172, o19x1386, o19x846, o19x1059,
   o19x770, o19x891, o19x833, o19x1530, o19x839, o19x1544, o19x1187] q19x1f4_part_0038
    q19x1f4_part_0039 q19x1f4_part_0040 q19x1f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0043 : Tree := (.split [o19x814, o19x888, o19x1440, o19x1074,
    o19x1098, o19x1405, o19x820, o19x822, o19x1116,
   o19x1135, o19x779, o19x832, o19x1580, o19x1521, o19x837, o19x1574, o19x910, o19x1581,
   o19x1541, o19x1576, o19x1562, o19x1418, o19x1582, o19x1583, o19x1578, o19x1584, o19x1575]
    q19x1f4_part_0027 q19x1f4_part_0032 q19x1f4_part_0037 q19x1f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0044 : Tree := (.split [o19x840, o19x1004, o19x841, o19x1077,
    o19x821, o19x1046, o19x1525,
    o19x1175, o19x1075, o19x828, o19x1379, o19x1066, o19x781, o19x1181, o19x1566, o19x1017,
    o19x1567, o19x1568, o19x834, o19x1509, o19x1569, o19x1570, o19x1430, o19x1212, o19x1433,
    o19x1571, o19x863, o19x800, o19x1572, o19x1573, o19x1087, o19x1507, o19x1086, o19x1436,
    o19x1437] q19x1f4_part_0008 q19x1f4_part_0021 q19x1f4_part_0022 q19x1f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0045 : Tree := (.leaf [o19x812, o19x1076, o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0046 : Tree := (.leaf [o19x812, o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0047 : Tree := (.leaf [o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0048 : Tree := (.leaf [o19x1004])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0050 : Tree := (.split [o19x1079, o19x1409, o19x1045,
    o19x1088, o19x1080, o19x784, o19x1089, o19x914] q19x1f4_part_0046 q19x1f4_part_0047
    q19x1f4_part_0048 q19x1f4_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0051 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0053 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0054 : Tree := (.leaf [o19x1593])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0055 : Tree := (.split
    [o19x1076,o19x1004,o19x1409,o19x1135,o19x1379,o19x797] q19x1f4_part_0051 q19x1f4_part_0052
    q19x1f4_part_0053 q19x1f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0056 : Tree := (.leaf [o19x1004,o19x1079])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0057 : Tree := (.leaf [o19x1079,o19x1089,o19x1593])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0058 : Tree := (.leaf [o19x1004,o19x1593])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0059 : Tree := (.leaf [o19x1079,o19x1593])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0060 : Tree := (.split
    [o19x1409,o19x1088,o19x1080,o19x1118,o19x1594,o19x914] q19x1f4_part_0056 q19x1f4_part_0057
    q19x1f4_part_0058 q19x1f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0061 : Tree := (.split [o19x840, o19x845, o19x1077, o19x888,
    o19x766, o19x818, o19x821, o19x846, o19x1075, o19x771,
   o19x1592, o19x1060, o19x1062, o19x1064, o19x1065, o19x1536, o19x1391, o19x1051, o19x787,
   o19x1531, o19x1055, o19x801, o19x1087] q19x1f4_part_0045 q19x1f4_part_0050 q19x1f4_part_0055
    q19x1f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0062 : Tree := (.leaf [o19x762, o19x941, o19x1083, o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0063 : Tree := (.leaf [o19x762,o19x941,o19x1083])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0064 : Tree := (.leaf [o19x1077,o19x941,o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0065 : Tree := (.leaf [o19x933,o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0066 : Tree := (.split [o19x840, o19x1409] q19x1f4_part_0062
    q19x1f4_part_0063 q19x1f4_part_0064 q19x1f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0067 : Tree := (.leaf [o19x762,o19x1075,o19x1083])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0068 : Tree := (.leaf [o19x1303,o19x1289])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0069 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0070 : Tree := (.leaf [o19x1303,o19x1289])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0071 : Tree := (.split [o19x933,o19x941,o19x1117,o19x980]
    q19x1f4_part_0067 q19x1f4_part_0068 q19x1f4_part_0069 q19x1f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0072 : Tree := (.leaf [o19x1077,o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0073 : Tree := (.leaf [o19x1303,o19x933])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0074 : Tree := (.leaf [o19x1303,o19x1077,o19x1595,o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0075 : Tree := (.leaf [o19x1303,o19x1077,o19x933,o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0076 : Tree := (.split [o19x840,o19x1409,o19x1593]
    q19x1f4_part_0072 q19x1f4_part_0073 q19x1f4_part_0074 q19x1f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0078 : Tree := (.leaf [o19x1289,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0079 : Tree := (.leaf [o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0080 : Tree := (.leaf [o19x1289,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0081 : Tree := (.split [o19x1303,o19x933] q19x1f4_part_0077
    q19x1f4_part_0078 q19x1f4_part_0079 q19x1f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0082 : Tree := (.split [o19x845, o19x1078, o19x1079, o19x876,
    o19x888, o19x766, o19x818, o19x1088, o19x846,
   o19x1080, o19x771, o19x852, o19x1060, o19x1062, o19x855, o19x972, o19x1064, o19x1299,
   o19x1118, o19x1065, o19x1536, o19x1594, o19x914, o19x1531, o19x1056, o19x1109] q19x1f4_part_0066
    q19x1f4_part_0071 q19x1f4_part_0076 q19x1f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0083 : Tree := (.leaf [o19x845,
   o19x797])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0084 : Tree := (.leaf [o19x845,o19x797])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0085 : Tree := (.leaf [o19x1076,o19x1231])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0086 : Tree := (.leaf [o19x1303,o19x1600])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0087 : Tree := (.split [o19x1004, o19x923, o19x821, o19x1064,
    o19x1065, o19x1536, o19x1379,
   o19x1391, o19x1580, o19x834, o19x1599, o19x1324, o19x1531, o19x1579] q19x1f4_part_0083
    q19x1f4_part_0084 q19x1f4_part_0085 q19x1f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0088 : Tree := (.leaf [o19x845, o19x1004])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0089 : Tree := (.leaf [o19x845,o19x1079])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0090 : Tree := (.leaf [o19x1004,o19x1600,o19x1324])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0091 : Tree := (.leaf [o19x1004,o19x1600,o19x1324])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0092 : Tree := (.split [o19x1303, o19x923, o19x1195, o19x771,
    o19x1060, o19x1062, o19x1064, o19x1536, o19x834,
   o19x1360, o19x1579] q19x1f4_part_0088 q19x1f4_part_0089 q19x1f4_part_0090 q19x1f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0093 : Tree := (.leaf [o19x1064,o19x1579])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0094 : Tree := (.leaf [o19x1064,o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0097 : Tree := (.split [o19x1303,o19x812,o19x1195,o19x834]
    q19x1f4_part_0093 q19x1f4_part_0094 q19x1f4_part_0095 q19x1f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0098 : Tree := (.leaf [o19x923])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0099 : Tree := (.leaf [o19x923])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0100 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0101 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0102 : Tree := (.split [o19x1303, o19x1004, o19x1195,
    o19x1172, o19x1420, o19x1600, o19x1064, o19x1536,
   o19x1601, o19x1324, o19x1602, o19x1545] q19x1f4_part_0098 q19x1f4_part_0099 q19x1f4_part_0100
    q19x1f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0103 : Tree := (.split [o19x840, o19x1409, o19x1077, o19x814,
    o19x888, o19x1405, o19x846, o19x1592, o19x1596,
   o19x1135, o19x1118, o19x1180, o19x832, o19x1181, o19x1594, o19x900, o19x1017, o19x1270,
   o19x1543, o19x1576, o19x1571, o19x1597, o19x1544, o19x1598, o19x1593, o19x1448, o19x1087,
   o19x1187] q19x1f4_part_0087 q19x1f4_part_0092 q19x1f4_part_0097 q19x1f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0104 : Tree := (.leaf [o19x845, o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0105 : Tree := (.leaf [o19x845,o19x933])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0106 : Tree := (.leaf [o19x814,o19x1600,o19x1324])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0107 : Tree := (.leaf [o19x814,o19x1600,o19x1324])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0108 : Tree := (.split [o19x840, o19x1077, o19x923]
    q19x1f4_part_0104 q19x1f4_part_0105 q19x1f4_part_0106 q19x1f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0109 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0110 : Tree := (.leaf [o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0111 : Tree := (.leaf [o19x945,o19x1600])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0112 : Tree := (.leaf [o19x1387,o19x1297,o19x945])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0113 : Tree := (.split [o19x840,o19x888,o19x933,o19x1289]
    q19x1f4_part_0109 q19x1f4_part_0110 q19x1f4_part_0111 q19x1f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0114 : Tree := (.leaf [o19x1508])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0116 : Tree := (.leaf [o19x1387,o19x1508])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0117 : Tree := (.leaf [o19x1387,o19x1508])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0118 : Tree := (.split
    [o19x840,o19x814,o19x1297,o19x1419,o19x1600,o19x1324] q19x1f4_part_0114 q19x1f4_part_0115
    q19x1f4_part_0116 q19x1f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0119 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0120 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0122 : Tree := (.leaf [o19x1351])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0123 : Tree := (.split
    [o19x1387,o19x1297,o19x945,o19x1289,o19x1419,o19x1324] q19x1f4_part_0119 q19x1f4_part_0120
    q19x1f4_part_0121 q19x1f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0124 : Tree := (.split [o19x1303, o19x1078, o19x1079,
    o19x1395, o19x1195, o19x1386, o19x1088, o19x846, o19x771,
   o19x852, o19x1060, o19x1062, o19x1420, o19x1198, o19x1390, o19x1064, o19x1299, o19x1135,
   o19x1047, o19x1118, o19x1065, o19x1536, o19x832, o19x1270, o19x1407, o19x1541, o19x1543,
   o19x1602, o19x1360, o19x1384, o19x1595, o19x1545, o19x1535, o19x1603, o19x1187] q19x1f4_part_0108
    q19x1f4_part_0113 q19x1f4_part_0118 q19x1f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0125 : Tree := (.split [o19x969, o19x1058, o19x1074,
    o19x1098, o19x820, o19x962, o19x1046, o19x1525, o19x1059,
   o19x849, o19x851, o19x1116, o19x770, o19x1061, o19x1081, o19x1063, o19x1421, o19x1114,
   o19x1115, o19x1376, o19x1587, o19x779, o19x963, o19x1066, o19x833, o19x1067, o19x837, o19x910,
   o19x789, o19x1581, o19x1068, o19x1070, o19x1588, o19x794, o19x1530, o19x1542, o19x1053,
   o19x1095, o19x1589, o19x1590, o19x1383, o19x999, o19x1591, o19x1562, o19x1073] q19x1f4_part_0061
    q19x1f4_part_0082 q19x1f4_part_0103 q19x1f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0126 : Tree := (.leaf [o19x811, o19x840, o19x843, o19x1077,
    o19x1169, o19x817, o19x822, o19x1174, o19x834, o19x836,
   o19x1574, o19x1186, o19x1575])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0127 : Tree := (.leaf [o19x811, o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0128 : Tree := (.leaf [o19x813,o19x1134,o19x830])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0129 : Tree := (.leaf [o19x811,o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0130 : Tree := (.leaf
    [o19x843,o19x1122,o19x1058,o19x837,o19x1182])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0131 : Tree := (.split [o19x840, o19x841, o19x1005, o19x888,
    o19x817, o19x1074, o19x821, o19x1046,
   o19x1174, o19x1318, o19x1585, o19x834, o19x836, o19x1577, o19x1186] q19x1f4_part_0127
    q19x1f4_part_0128 q19x1f4_part_0129 q19x1f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0132 : Tree := (.leaf [o19x821,
   o19x1318, o19x1585, o19x1612, o19x834])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0133 : Tree := (.leaf [o19x1303,o19x969,o19x834])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0134 : Tree := (.leaf
    [o19x1005,o19x816,o19x1122,o19x1174,o19x1585,o19x834])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0135 : Tree := (.leaf [o19x1303,o19x1102,o19x1377,o19x1613])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0136 : Tree := (.split [o19x840, o19x841, o19x888, o19x1193,
    o19x1058, o19x1074, o19x820, o19x1046, o19x1059,
   o19x1116, o19x1134, o19x1181, o19x837, o19x1182, o19x1541, o19x1562] q19x1f4_part_0132
    q19x1f4_part_0133 q19x1f4_part_0134 q19x1f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0137 : Tree := (.leaf [o19x1046, o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0138 : Tree := (.leaf
    [o19x1193,o19x1195,o19x1058,o19x1074,o19x1046])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0139 : Tree := (.leaf [o19x1193,o19x1195,o19x831,o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0140 : Tree := (.leaf [o19x1193,o19x1195,o19x1058,o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0141 : Tree := (.split [o19x840, o19x843, o19x1122, o19x817,
    o19x1174, o19x1304, o19x1127, o19x1377, o19x1585,
   o19x836, o19x1182, o19x1153] q19x1f4_part_0137 q19x1f4_part_0138 q19x1f4_part_0139
    q19x1f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0142 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0143 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0144 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0145 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0146 : Tree := (.split [o19x840, o19x1005, o19x816, o19x888,
    o19x1122, o19x1193, o19x1195, o19x1058, o19x1304,
   o19x1059, o19x1116, o19x1201, o19x1377, o19x1181, o19x1585, o19x837, o19x1182, o19x1527,
   o19x1153] q19x1f4_part_0142 q19x1f4_part_0143 q19x1f4_part_0144 q19x1f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0147 : Tree := (.split [o19x1077, o19x1231, o19x1169,
    o19x1098, o19x1172, o19x1386, o19x1405, o19x1525,
   o19x891, o19x1135, o19x779, o19x1180, o19x1566, o19x1580, o19x1112, o19x1609, o19x1610,
   o19x1574, o19x1611, o19x1530, o19x1572, o19x1252, o19x1544, o19x1578, o19x1439, o19x1187,
   o19x1575] q19x1f4_part_0131 q19x1f4_part_0136 q19x1f4_part_0141 q19x1f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0148 : Tree := (.leaf [o19x811, o19x1423])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0149 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0150 : Tree := (.leaf [o19x1574])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0151 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0152 : Tree := (.leaf [o19x1076])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0153 : Tree := (.split [o19x1439,o19x1575] q19x1f4_part_0149
    q19x1f4_part_0150 q19x1f4_part_0151 q19x1f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0154 : Tree := (.leaf [o19x811,o19x1423])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0155 : Tree := (.leaf [o19x1076,o19x1575])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0156 : Tree := (.split [o19x840, o19x843, o19x1077, o19x1231,
    o19x1121, o19x1122, o19x1123, o19x1172, o19x1174,
   o19x1127, o19x1228, o19x1135, o19x1377, o19x1138, o19x1442, o19x836, o19x1182, o19x1153,
   o19x1457, o19x1167, o19x1186, o19x1187] q19x1f4_part_0148 q19x1f4_part_0153 q19x1f4_part_0154
    q19x1f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0157 : Tree := (.leaf [o19x1574, o19x1186])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0158 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0159 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0160 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0161 : Tree := (.split [o19x843, o19x1077,
   o19x1174, o19x1140, o19x1167] q19x1f4_part_0157 q19x1f4_part_0158 q19x1f4_part_0159
    q19x1f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0162 : Tree := (.leaf
    [o19x1303,o19x1191,o19x1058,o19x1201,o19x779])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0165 : Tree := (.leaf [o19x1076])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0166 : Tree := (.leaf [o19x1179])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0167 : Tree := (.split
    [o19x843,o19x1191,o19x1077,o19x1174,o19x1167] q19x1f4_part_0163 q19x1f4_part_0164
    q19x1f4_part_0165 q19x1f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0168 : Tree := (.leaf [o19x1303,o19x843,o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0169 : Tree := (.split [o19x840, o19x1005, o19x816, o19x1231,
    o19x1122, o19x1193, o19x1195, o19x1123, o19x1172,
   o19x1304, o19x1127, o19x891, o19x1135, o19x1137, o19x1178, o19x1181, o19x1585, o19x1580,
   o19x1493, o19x1442, o19x1613, o19x1182, o19x1611, o19x1527, o19x1557, o19x1151, o19x1153,
   o19x1253, o19x1072, o19x1373, o19x1185, o19x1187, o19x1575] q19x1f4_part_0161 q19x1f4_part_0162
    q19x1f4_part_0167 q19x1f4_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0170 : Tree := (.split [o19x812, o19x1189, o19x814, o19x815,
    o19x1170, o19x1362, o19x1440, o19x818, o19x1075,
   o19x828, o19x1379, o19x1066, o19x1139, o19x833, o19x1483, o19x1234, o19x1394, o19x1427,
   o19x1509, o19x1581, o19x1147, o19x1604, o19x1205, o19x1511, o19x1605, o19x1512, o19x869,
   o19x1606, o19x1593, o19x1607, o19x1584, o19x1339, o19x1184, o19x1437, o19x1608] q19x1f4_part_0126
    q19x1f4_part_0147 q19x1f4_part_0156 q19x1f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0173 : Tree := (.leaf [o19x1377,o19x1613])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0174 : Tree := (.leaf [o19x1377,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0175 : Tree := (.split [o19x840, o19x969, o19x849, o19x1184]
    q19x1f4_part_0171 q19x1f4_part_0172 q19x1f4_part_0173 q19x1f4_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0176 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0177 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0178 : Tree := (.leaf [o19x1263])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0179 : Tree := (.leaf [o19x1263])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0180 : Tree := (.split [o19x969, o19x815, o19x820, o19x849,
    o19x1115, o19x1587, o19x1377, o19x1537, o19x1543,
   o19x999, o19x1620, o19x1621] q19x1f4_part_0176 q19x1f4_part_0177 q19x1f4_part_0178
    q19x1f4_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0181 : Tree := (.leaf [o19x816, o19x888])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0182 : Tree := (.leaf [o19x969,o19x1587])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0183 : Tree := (.leaf [o19x1191,o19x1493])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0184 : Tree := (.leaf [o19x1191,o19x1149])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0185 : Tree := (.split [o19x1263, o19x815, o19x1170,
    o19x1377, o19x1378, o19x1537, o19x1066, o19x1613,
   o19x1527, o19x999, o19x1085, o19x1578, o19x1184, o19x1622] q19x1f4_part_0181 q19x1f4_part_0182
    q19x1f4_part_0183 q19x1f4_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0186 : Tree := (.leaf [o19x815, o19x1587, o19x999])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0187 : Tree := (.leaf [o19x815,o19x1587,o19x999])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0188 : Tree := (.leaf [o19x1191,o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0189 : Tree := (.leaf [o19x1191,o19x1388])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0190 : Tree := (.split [o19x969, o19x1263, o19x849, o19x1374,
    o19x1131, o19x1375, o19x1377, o19x1537, o19x1613,
   o19x1043, o19x1184] q19x1f4_part_0186 q19x1f4_part_0187 q19x1f4_part_0188 q19x1f4_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0191 : Tree := (.split [o19x812, o19x1077, o19x1102, o19x814,
    o19x1231, o19x1193, o19x1098,
   o19x1616, o19x1047, o19x779, o19x1617, o19x1180, o19x832, o19x833, o19x1503, o19x1394,
   o19x1618, o19x837, o19x1604, o19x1401, o19x1611, o19x1541, o19x1545, o19x1258, o19x1619,
   o19x1339, o19x930] q19x1f4_part_0175 q19x1f4_part_0180 q19x1f4_part_0185 q19x1f4_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0192 : Tree := (.leaf [o19x1078, o19x1435])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0193 : Tree := (.leaf [o19x1078,o19x1435])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0194 : Tree := (.leaf [o19x1435])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0196 : Tree := (.split [o19x812, o19x1077, o19x962, o19x1114,
    o19x1587, o19x999] q19x1f4_part_0192 q19x1f4_part_0193 q19x1f4_part_0194 q19x1f4_part_0195)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0198 : Tree := (.leaf [o19x1031])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0199 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0200 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0201 : Tree := (.split
    [o19x1078,o19x1077,o19x945,o19x962,o19x1114,o19x999] q19x1f4_part_0197 q19x1f4_part_0198
    q19x1f4_part_0199 q19x1f4_part_0200)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0202 : Tree := (.leaf [o19x1077,o19x1587,o19x999])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0203 : Tree := (.leaf [o19x1079,o19x1587,o19x999])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0204 : Tree := (.leaf [o19x1191,o19x1077])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0205 : Tree := (.leaf [o19x1191,o19x1274])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0206 : Tree := (.split [o19x812,o19x1263,o19x814]
    q19x1f4_part_0202 q19x1f4_part_0203 q19x1f4_part_0204 q19x1f4_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0207 : Tree := (.leaf [o19x1289,o19x1587])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0208 : Tree := (.leaf [o19x1078,o19x1289,o19x962])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0209 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0210 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0211 : Tree := (.split [o19x812,o19x1231,o19x1274,o19x945]
    q19x1f4_part_0207 q19x1f4_part_0208 q19x1f4_part_0209 q19x1f4_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0212 : Tree := (.split [o19x969, o19x1387, o19x1388,
    o19x1193, o19x1395, o19x1074, o19x1088, o19x849, o19x852,
   o19x1081, o19x1374, o19x1198, o19x1131, o19x1375, o19x1115, o19x1047, o19x1118, o19x779,
   o19x963, o19x1377, o19x1378, o19x1537, o19x1180, o19x837, o19x1623, o19x1070, o19x1624,
   o19x1543, o19x1558, o19x1100, o19x1545, o19x1544, o19x1043, o19x1620, o19x930] q19x1f4_part_0196
    q19x1f4_part_0201 q19x1f4_part_0206 q19x1f4_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0213 : Tree := (.leaf [o19x1077])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0214 : Tree := (.leaf [o19x1567])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0215 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0217 : Tree := (.split [o19x1102, o19x815, o19x816,
   o19x779, o19x1066, o19x1493] q19x1f4_part_0213 q19x1f4_part_0214 q19x1f4_part_0215
    q19x1f4_part_0216)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0218 : Tree := (.leaf [o19x815,o19x1567])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0219 : Tree := (.leaf [o19x1388,o19x1567])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0220 : Tree := (.leaf [o19x815,o19x1388])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0221 : Tree := (.leaf [o19x1388,o19x1567,o19x1396])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0222 : Tree := (.split
    [o19x1102,o19x1395,o19x943,o19x1047,o19x1248,o19x1619] q19x1f4_part_0218 q19x1f4_part_0219
    q19x1f4_part_0220 q19x1f4_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0223 : Tree := (.leaf [o19x840,o19x1119,o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0224 : Tree := (.leaf [o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0226 : Tree := (.leaf [o19x840,o19x1119])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0227 : Tree := (.leaf [o19x1119])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0228 : Tree := (.split [o19x1102, o19x1388, o19x1395,
    o19x1363, o19x943, o19x1149, o19x1248, o19x1165,
   o19x1396] q19x1f4_part_0224 q19x1f4_part_0225 q19x1f4_part_0226 q19x1f4_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0229 : Tree := (.split [o19x812, o19x1191, o19x814, o19x1231,
    o19x1193, o19x1170, o19x1125, o19x1175, o19x1374,
   o19x1616, o19x1131, o19x1375, o19x828, o19x1377, o19x1378, o19x1537, o19x1394, o19x1527,
   o19x1151, o19x1368, o19x1085, o19x1373, o19x1167] q19x1f4_part_0217 q19x1f4_part_0222
    q19x1f4_part_0223 q19x1f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0230 : Tree := (.leaf [o19x969, o19x814, o19x1394, o19x1624])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0231 : Tree := (.leaf [o19x969,o19x814,o19x1274,o19x1624])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0232 : Tree := (.leaf [o19x814,o19x1394])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0233 : Tree := (.leaf [o19x969,o19x1274])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0234 : Tree := (.split [o19x812, o19x1102, o19x1567]
    q19x1f4_part_0230 q19x1f4_part_0231 q19x1f4_part_0232 q19x1f4_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0235 : Tree := (.leaf [o19x1624])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0236 : Tree := (.leaf [o19x945,o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0238 : Tree := (.leaf [o19x945,o19x1536])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0239 : Tree := (.split [o19x969,o19x1274] q19x1f4_part_0235
    q19x1f4_part_0236 q19x1f4_part_0237 q19x1f4_part_0238)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0240 : Tree := (.leaf [o19x814,o19x1282,o19x1394])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0241 : Tree := (.leaf [o19x1274,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0242 : Tree := (.leaf [o19x1119,o19x1282,o19x1394,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0243 : Tree := (.leaf [o19x1119,o19x1282,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0244 : Tree := (.split [o19x812,o19x1102] q19x1f4_part_0240
    q19x1f4_part_0241 q19x1f4_part_0242 q19x1f4_part_0243)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0245 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0246 : Tree := (.leaf [o19x969,o19x945])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0247 : Tree := (.leaf [o19x1119,o19x828,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0248 : Tree := (.leaf [o19x969,o19x945])
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0249 : Tree := (.split [o19x1274,o19x1282,o19x856,o19x1311]
    q19x1f4_part_0245 q19x1f4_part_0246 q19x1f4_part_0247 q19x1f4_part_0248)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0250 : Tree := (.split [o19x1191, o19x1221, o19x1387,
    o19x1388, o19x1231, o19x1193, o19x1395, o19x1125,
   o19x1175, o19x1197, o19x1306, o19x1374, o19x1198, o19x1131, o19x1375, o19x943, o19x1047,
   o19x963, o19x1377, o19x1378, o19x1537, o19x1411, o19x1248, o19x1527, o19x1369, o19x1619]
    q19x1f4_part_0234 q19x1f4_part_0239 q19x1f4_part_0244 q19x1f4_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0251 : Tree := (.split [o19x1303, o19x1297, o19x1362,
    o19x1440, o19x1195, o19x1058, o19x1172, o19x1386,
   o19x1405, o19x1059, o19x1419, o19x1113, o19x1063, o19x1420, o19x1600, o19x824, o19x1390,
   o19x1376, o19x1201, o19x891, o19x1134, o19x1299, o19x1135, o19x1379, o19x1181, o19x1380,
   o19x1068, o19x1614, o19x1324, o19x1366, o19x1402, o19x1588, o19x1615, o19x1530, o19x1589,
   o19x1383, o19x1384, o19x1572, o19x1157, o19x1252, o19x1160, o19x1562, o19x1563, o19x1385,
   o19x1187] q19x1f4_part_0191 q19x1f4_part_0212 q19x1f4_part_0229 q19x1f4_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x1f4_part_0252 : Tree := (.split [] q19x1f4_part_0044 q19x1f4_part_0125
    q19x1f4_part_0170 q19x1f4_part_0251)

/-- Generated certificate tree. -/
noncomputable def q19x1f4 : Tree := q19x1f4_part_0252
theorem okq19x1f4 : (covered 19 dirs19 (0, 4, 4) (0, 0, 1) (1, 1, 0) q19x1f4 |||
  (sunMask% [
      "5z40/8z155/412z16/48z178/108z104/1800000002z11/200800000004z33/1z39/8z132/6z12",
      "/2z128/1z222/4048000009z16/100000000082z21/4z80/1z80/8z40/1z55/4z91/4000000001",
      "00180000000200cz55/2z10/200442000000004z10/20000008z161/1404z13/1010000002z49/",
      "1z70/220800000104z12/1z58/80020011288z18/8z28/cz25/6z12/4z381/c08z20/4z117/180",
      "01z15/1z175/404z22/2z173/4z33/1z164/1z67/30000001z52/2008400000042z25/1z44/4z2",
      "73/1z15/8z183/c0001z21/4040000008z49/41z12/2z66/12z79/8042z18/42z70/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
