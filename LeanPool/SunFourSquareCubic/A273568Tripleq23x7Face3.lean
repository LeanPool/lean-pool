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


/-- Subdivision tree `q23x7f3` for the tripleq23x7face3 case. -/
noncomputable def q23x7f3_part_0000 : Tree := (.leaf [o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0001 : Tree := (.leaf [o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0002 : Tree := (.leaf [o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0004 : Tree := (.split [o23x1608, o23x6183] q23x7f3_part_0000
    q23x7f3_part_0001 q23x7f3_part_0002 q23x7f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0005 : Tree := (.leaf [o23x6183,o23x6213,o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0010 : Tree := (.split [o23x6209] q23x7f3_part_0006
    q23x7f3_part_0007 q23x7f3_part_0008 q23x7f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0014 : Tree := (.leaf [o23x6249])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0015 : Tree := (.split [o23x6209] q23x7f3_part_0011
    q23x7f3_part_0012 q23x7f3_part_0013 q23x7f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0016 : Tree := (.split [o23x1119, o23x6165, o23x1092,
    o23x1115, o23x6197, o23x1002,
    o23x6143, o23x1077, o23x6240, o23x1120, o23x6062, o23x1079, o23x1332, o23x1684, o23x1334,
    o23x6119, o23x1082, o23x6447, o23x1870, o23x1890, o23x6208, o23x1177, o23x6375, o23x1550,
    o23x1363, o23x6228, o23x6229, o23x1818, o23x6176] q23x7f3_part_0004 q23x7f3_part_0005
    q23x7f3_part_0010 q23x7f3_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0017 : Tree := (.leaf [o23x6165, o23x956, o23x1246, o23x6123,
    o23x6119, o23x978,
   o23x1138, o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0018 : Tree := (.leaf [o23x6165,
   o23x1246])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0019 : Tree := (.leaf [o23x6165,o23x1246])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0020 : Tree := (.leaf [o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0021 : Tree := (.leaf [o23x6165,o23x1246])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0022 : Tree := (.split [o23x956, o23x6123, o23x1609,
    o23x6208, o23x1060, o23x978, o23x1138] q23x7f3_part_0018 q23x7f3_part_0019 q23x7f3_part_0020
    q23x7f3_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0023 : Tree := (.leaf [o23x6165,
   o23x1079, o23x978, o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0024 : Tree := (.leaf [o23x1079,o23x1509,o23x6532,o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0025 : Tree := (.leaf [o23x1509,o23x6532,o23x978])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0026 : Tree := (.leaf [o23x1079,o23x1509,o23x6532,o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0027 : Tree := (.split [o23x956, o23x1609, o23x6461,
    o23x1815, o23x6239, o23x6208, o23x1138] q23x7f3_part_0023 q23x7f3_part_0024 q23x7f3_part_0025
    q23x7f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0028 : Tree := (.leaf [o23x1246, o23x978,
   o23x1138])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0029 : Tree := (.leaf [o23x1246,o23x978,o23x1138])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0030 : Tree := (.leaf [o23x956,o23x1246,o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0031 : Tree := (.leaf [o23x1246,o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0032 : Tree := (.split [o23x6165, o23x1079, o23x6119,
    o23x1890, o23x1363, o23x6229] q23x7f3_part_0028 q23x7f3_part_0029 q23x7f3_part_0030
    q23x7f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0033 : Tree := (.split [o23x6209, o23x1349, o23x1115,
    o23x6197, o23x6143, o23x1077, o23x6062, o23x1225,
   o23x6530, o23x1231, o23x6215, o23x1822, o23x1900, o23x6531, o23x6354, o23x6189, o23x6227,
   o23x6228, o23x1220] q23x7f3_part_0017 q23x7f3_part_0022 q23x7f3_part_0027 q23x7f3_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0034 : Tree := (.leaf [o23x1246, o23x6531])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0035 : Tree := (.leaf [o23x6530,o23x1509,o23x6532,o23x6531])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0036 : Tree := (.leaf [o23x1509,o23x6534,o23x6535,o23x6532])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0037 : Tree := (.leaf [o23x1509,o23x6532,o23x6531])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0038 : Tree := (.split [o23x6165, o23x6197, o23x1079,
   o23x1818] q23x7f3_part_0034 q23x7f3_part_0035 q23x7f3_part_0036 q23x7f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0039 : Tree := (.leaf [o23x6165, o23x6530,
   o23x6536])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0040 : Tree := (.leaf [o23x956,o23x6536,o23x6189])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0041 : Tree := (.leaf [o23x6165,o23x6322,o23x6534,o23x6536])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0042 : Tree := (.leaf [o23x6165,o23x6530,o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0043 : Tree := (.split [o23x6197, o23x6395, o23x1509,
    o23x1231, o23x6532, o23x6531] q23x7f3_part_0039 q23x7f3_part_0040 q23x7f3_part_0041
    q23x7f3_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0044 : Tree := (.leaf [o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0047 : Tree := (.leaf [o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0048 : Tree := (.split [o23x6165, o23x6154, o23x6395,
    o23x6322, o23x1509, o23x6534, o23x6535, o23x6532] q23x7f3_part_0044 q23x7f3_part_0045
    q23x7f3_part_0046 q23x7f3_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0049 : Tree := (.leaf [o23x1079,
   o23x6253])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0052 : Tree := (.leaf [o23x6253])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0053 : Tree := (.split [o23x6165, o23x6197, o23x1509,
    o23x6534, o23x6535, o23x6532, o23x1818] q23x7f3_part_0049 q23x7f3_part_0050 q23x7f3_part_0051
    q23x7f3_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0054 : Tree := (.split [o23x6209, o23x1119, o23x6357,
    o23x1115, o23x6143, o23x1077, o23x1225, o23x1609,
   o23x6461, o23x6360, o23x1334, o23x6281, o23x6215, o23x1815, o23x1822, o23x1890, o23x1514,
   o23x6208, o23x6533, o23x6354, o23x1363, o23x6228] q23x7f3_part_0038 q23x7f3_part_0043
    q23x7f3_part_0048 q23x7f3_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0055 : Tree := (.leaf [o23x6143, o23x6068])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0056 : Tree := (.leaf [o23x6143,o23x6068])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0059 : Tree := (.split [o23x1002, o23x6249,
   o23x1463, o23x1357, o23x6228] q23x7f3_part_0055 q23x7f3_part_0056 q23x7f3_part_0057
    q23x7f3_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0060 : Tree := (.leaf [o23x6143])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0061 : Tree := (.leaf [o23x6143])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0063 : Tree := (.leaf [o23x6249,o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0064 : Tree := (.split [o23x1002,o23x6210,o23x6447,o23x6228]
    q23x7f3_part_0060 q23x7f3_part_0061 q23x7f3_part_0062 q23x7f3_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0065 : Tree := (.leaf [o23x1002,o23x1463,o23x6447])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0066 : Tree := (.leaf [o23x1077,o23x1509,o23x6447])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0067 : Tree := (.leaf [o23x1433,o23x1463,o23x1509,o23x6535])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0068 : Tree := (.leaf [o23x1463,o23x6447,o23x6535])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0069 : Tree := (.split [o23x6249,o23x6253,o23x6228]
    q23x7f3_part_0065 q23x7f3_part_0066 q23x7f3_part_0067 q23x7f3_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0070 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0071 : Tree := (.leaf [o23x6228])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0072 : Tree := (.leaf [o23x6228])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0074 : Tree := (.split [o23x1002,o23x6249,o23x1463,o23x6447]
    q23x7f3_part_0070 q23x7f3_part_0071 q23x7f3_part_0072 q23x7f3_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0075 : Tree := (.split [o23x6209, o23x1119, o23x6165,
    o23x1115, o23x6197, o23x1326, o23x6358, o23x6062,
   o23x1079, o23x1332, o23x6281, o23x1870, o23x1363, o23x1818] q23x7f3_part_0059 q23x7f3_part_0064
    q23x7f3_part_0069 q23x7f3_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0076 : Tree := (.split [o23x1191, o23x6179, o23x6192,
    o23x1364, o23x6181, o23x1211, o23x6225,
    o23x1044, o23x1049, o23x6521, o23x6522, o23x1081, o23x6235, o23x1345, o23x6114, o23x6243,
    o23x1351, o23x6212, o23x1352, o23x1212, o23x6523, o23x1807, o23x6524, o23x1335, o23x1876,
    o23x1599, o23x6525, o23x6069, o23x6526, o23x1129, o23x6146, o23x1809, o23x6527, o23x6242,
    o23x1810, o23x1606, o23x1365, o23x6528, o23x1361, o23x1811, o23x1164, o23x6238, o23x1141,
    o23x6529, o23x1812] q23x7f3_part_0016 q23x7f3_part_0033 q23x7f3_part_0054 q23x7f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0077 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0078 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0079 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0080 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0081 : Tree := (.split [o23x1191, o23x956, o23x1115,
    o23x6542, o23x6181, o23x1044, o23x1657, o23x1280, o23x6114,
   o23x1231, o23x1807, o23x6536, o23x1307, o23x1900, o23x1902, o23x1599, o23x978, o23x6543,
   o23x1139, o23x6228, o23x1220] q23x7f3_part_0077 q23x7f3_part_0078 q23x7f3_part_0079
    q23x7f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0082 : Tree := (.leaf [o23x1276,o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0083 : Tree := (.leaf [o23x1276, o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0084 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0085 : Tree := (.leaf [o23x1201])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0086 : Tree := (.leaf [o23x1206])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0087 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0088 : Tree := (.split
    [o23x1276,o23x1037,o23x1048,o23x1572,o23x6167,o23x6335,o23x6173] q23x7f3_part_0084
    q23x7f3_part_0085 q23x7f3_part_0086 q23x7f3_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0093 : Tree := (.split
    [o23x1035,o23x6282,o23x6134,o23x6429,o23x1572,o23x6546] q23x7f3_part_0089 q23x7f3_part_0090
    q23x7f3_part_0091 q23x7f3_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0094 : Tree := (.leaf [o23x1191,o23x6134,o23x1351,o23x6367])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0095 : Tree := (.split [o23x1261, o23x956, o23x1690,
    o23x1691, o23x6135, o23x1230, o23x6307, o23x1046,
   o23x1657, o23x1509, o23x6461, o23x6369, o23x1510, o23x6226, o23x1579, o23x1576, o23x6386,
   o23x6544, o23x1087, o23x1363, o23x1140, o23x1220, o23x1655, o23x6339, o23x6545, o23x1911]
    q23x7f3_part_0083 q23x7f3_part_0088 q23x7f3_part_0093 q23x7f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0096 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0097 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0098 : Tree := (.leaf [o23x1140,o23x1655,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0099 : Tree := (.leaf [o23x1655])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0100 : Tree := (.split [o23x956, o23x6357, o23x1044,
   o23x1231, o23x1510, o23x6523, o23x6536, o23x1900, o23x1361, o23x6529, o23x1220] q23x7f3_part_0096
    q23x7f3_part_0097 q23x7f3_part_0098 q23x7f3_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0101 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0102 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0103 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0105 : Tree := (.split [o23x1035, o23x956, o23x1044,
    o23x1231, o23x6536, o23x1900, o23x1361, o23x1140,
   o23x1655, o23x1565] q23x7f3_part_0101 q23x7f3_part_0102 q23x7f3_part_0103 q23x7f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0106 : Tree := (.leaf [o23x956, o23x6523,
   o23x6533, o23x1220])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0107 : Tree := (.leaf [o23x1035,o23x1261,o23x956])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0108 : Tree := (.leaf [o23x1431,o23x956,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0109 : Tree := (.leaf [o23x1431,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0110 : Tree := (.split [o23x6357, o23x6307, o23x6373,
    o23x1510, o23x6536, o23x6547, o23x1529, o23x1363,
   o23x6335, o23x1361, o23x1140, o23x6415, o23x1655, o23x1565] q23x7f3_part_0106 q23x7f3_part_0107
    q23x7f3_part_0108 q23x7f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0111 : Tree := (.leaf [o23x6165, o23x1510, o23x6536])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0112 : Tree := (.leaf
    [o23x1231,o23x1510,o23x6536,o23x1529,o23x1140,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0113 : Tree := (.leaf
    [o23x6165,o23x6373,o23x1510,o23x1542,o23x6536,o23x1529])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0114 : Tree := (.leaf
    [o23x6165,o23x6373,o23x6534,o23x1542,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0115 : Tree := (.split [o23x6357, o23x6307, o23x1044,
    o23x6523, o23x6533, o23x1363, o23x1361, o23x1220,
   o23x1655] q23x7f3_part_0111 q23x7f3_part_0112 q23x7f3_part_0113 q23x7f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0116 : Tree := (.split [o23x1191, o23x1115, o23x6135,
    o23x6181, o23x1049, o23x6439, o23x1657, o23x1509,
   o23x1351, o23x6461, o23x6226, o23x1815, o23x1890, o23x1307, o23x1514, o23x6323, o23x1576,
   o23x1599, o23x6532, o23x1365, o23x1087, o23x6228] q23x7f3_part_0100 q23x7f3_part_0105
    q23x7f3_part_0110 q23x7f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0117 : Tree := (.split [o23x6209, o23x1119, o23x6390,
    o23x6143, o23x1077, o23x6225, o23x6431, o23x1225,
   o23x6395, o23x1184, o23x6304, o23x1609, o23x6360, o23x1212, o23x6214, o23x6537, o23x6144,
   o23x6215, o23x1822, o23x6216, o23x1306, o23x6146, o23x6538, o23x6539, o23x6354, o23x6528,
   o23x6174, o23x6378, o23x6540, o23x1702, o23x1824, o23x1825, o23x1149, o23x6541] q23x7f3_part_0081
    q23x7f3_part_0082 q23x7f3_part_0095 q23x7f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0118 : Tree := (.leaf [o23x6214, o23x1822])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0119 : Tree := (.leaf [o23x6214,o23x1822])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0120 : Tree := (.leaf [o23x1379,o23x6214])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0121 : Tree := (.leaf [o23x1379])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0122 : Tree := (.split [o23x6209,
   o23x6165, o23x6358, o23x6534, o23x1306] q23x7f3_part_0118 q23x7f3_part_0119 q23x7f3_part_0120
    q23x7f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0123 : Tree := (.leaf [o23x6165, o23x1822])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0124 : Tree := (.leaf [o23x6134,o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0125 : Tree := (.leaf [o23x6134,o23x6165])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0126 : Tree := (.leaf [o23x6165])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0127 : Tree := (.split [o23x6209, o23x1049, o23x1657,
    o23x1510, o23x6214, o23x1306, o23x6367, o23x6335,
   o23x1140] q23x7f3_part_0123 q23x7f3_part_0124 q23x7f3_part_0125 q23x7f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0128 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0129 : Tree := (.leaf [o23x6209,o23x6310,o23x6214])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0130 : Tree := (.leaf [o23x6310,o23x1512])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0131 : Tree := (.leaf [o23x6209,o23x6310])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0132 : Tree := (.split
    [o23x1368,o23x6366,o23x6358,o23x6343,o23x6321,o23x1510,o23x1550] q23x7f3_part_0128
    q23x7f3_part_0129 q23x7f3_part_0130 q23x7f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0137 : Tree := (.split
    [o23x6209,o23x6165,o23x6358,o23x1379,o23x6534] q23x7f3_part_0133 q23x7f3_part_0134
    q23x7f3_part_0135 q23x7f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0138 : Tree := (.split [o23x1191, o23x1119, o23x6357,
    o23x1115, o23x1364, o23x6143,
   o23x1608, o23x6181, o23x6395, o23x1509, o23x1572, o23x1609, o23x1351, o23x6461, o23x6373,
   o23x6360, o23x1542, o23x1890, o23x6549, o23x1602, o23x6381, o23x6550] q23x7f3_part_0122
    q23x7f3_part_0127 q23x7f3_part_0132 q23x7f3_part_0137)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0139 : Tree := (.leaf [o23x6209, o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0140 : Tree := (.leaf [o23x6209,o23x1230,o23x1911])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0141 : Tree := (.leaf [o23x1191,o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0142 : Tree := (.leaf [o23x6209,o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0143 : Tree := (.split [o23x6134, o23x1092, o23x6143,
    o23x1609, o23x1351,
   o23x6190, o23x6378, o23x6545] q23x7f3_part_0139 q23x7f3_part_0140 q23x7f3_part_0141
    q23x7f3_part_0142)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0144 : Tree := (.leaf [o23x1230, o23x1351])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0145 : Tree := (.leaf [o23x6429,o23x1230])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0146 : Tree := (.leaf [o23x1472,o23x1351])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0147 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0148 : Tree := (.split [o23x6134, o23x1486, o23x1092,
    o23x6143, o23x6552, o23x1609, o23x6378, o23x1911] q23x7f3_part_0144 q23x7f3_part_0145
    q23x7f3_part_0146 q23x7f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0149 : Tree := (.leaf [o23x6358])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0150 : Tree := (.leaf [o23x6360])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0151 : Tree := (.leaf [o23x6358,o23x1703])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0152 : Tree := (.leaf [o23x6358,o23x6316,o23x1703])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0153 : Tree := (.split [o23x1191,o23x1497,o23x1486,o23x6378]
    q23x7f3_part_0149 q23x7f3_part_0150 q23x7f3_part_0151 q23x7f3_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0154 : Tree := (.leaf [o23x6134, o23x1092,
   o23x6181, o23x6440])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0155 : Tree := (.leaf [o23x6134,o23x1092,o23x6378])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0156 : Tree := (.leaf [o23x6134,o23x1486,o23x6316,o23x6378])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0157 : Tree := (.leaf [o23x1364,o23x1469,o23x6214,o23x6370])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0158 : Tree := (.split [o23x1191, o23x6357, o23x6358,
    o23x1542, o23x6291, o23x1512] q23x7f3_part_0154 q23x7f3_part_0155 q23x7f3_part_0156
    q23x7f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0159 : Tree := (.split [o23x1119, o23x1368, o23x1690,
    o23x1115, o23x6135, o23x6366, o23x6431, o23x6310,
   o23x6321, o23x6395, o23x1509, o23x6304, o23x1572, o23x6461, o23x6373, o23x1510, o23x6551,
   o23x1890, o23x1809, o23x6549, o23x6232, o23x6349, o23x1828, o23x6381, o23x6550, o23x6415,
   o23x6339, o23x1702, o23x1920] q23x7f3_part_0143 q23x7f3_part_0148 q23x7f3_part_0153
    q23x7f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0160 : Tree := (.leaf [o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0162 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0163 : Tree := (.leaf [o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0164 : Tree := (.split [o23x1364, o23x1608] q23x7f3_part_0160
    q23x7f3_part_0161 q23x7f3_part_0162 q23x7f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0165 : Tree := (.leaf [o23x6316])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0167 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0168 : Tree := (.leaf [o23x1574])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0169 : Tree := (.split [o23x1497,o23x6539] q23x7f3_part_0165
    q23x7f3_part_0166 q23x7f3_part_0167 q23x7f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0171 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0172 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0173 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0174 : Tree := (.split [o23x1497,o23x1574,o23x6301]
    q23x7f3_part_0170 q23x7f3_part_0171 q23x7f3_part_0172 q23x7f3_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0175 : Tree := (.leaf [o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0177 : Tree := (.leaf [o23x1545])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0178 : Tree := (.leaf [o23x1469])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0179 : Tree := (.split [o23x1364,o23x1608] q23x7f3_part_0175
    q23x7f3_part_0176 q23x7f3_part_0177 q23x7f3_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0180 : Tree := (.split [o23x1191, o23x6245, o23x1486,
    o23x1368, o23x6366, o23x1434, o23x6358, o23x6286,
   o23x1578, o23x6343, o23x6310, o23x6321, o23x6395, o23x1509, o23x1572, o23x1351, o23x1564,
   o23x6290, o23x6373, o23x1510, o23x6551, o23x6291, o23x6361, o23x6255, o23x1703, o23x6389,
   o23x6549, o23x1602, o23x1550, o23x6381, o23x6294, o23x6378] q23x7f3_part_0164 q23x7f3_part_0169
    q23x7f3_part_0174 q23x7f3_part_0179)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0181 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0182 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0183 : Tree := (.leaf [o23x6366,o23x1512,o23x6332])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0184 : Tree := (.leaf [o23x6209,o23x6332])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0185 : Tree := (.split [o23x1349, o23x6394, o23x1509,
    o23x1383, o23x1177,
   o23x6549] q23x7f3_part_0181 q23x7f3_part_0182 q23x7f3_part_0183 q23x7f3_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0186 : Tree := (.leaf [o23x1177])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0187 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0188 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0189 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0190 : Tree := (.split
    [o23x1349,o23x6366,o23x6286,o23x6394,o23x6310,o23x1512,o23x6549] q23x7f3_part_0186
    q23x7f3_part_0187 q23x7f3_part_0188 q23x7f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0191 : Tree := (.leaf
    [o23x1349,o23x6366,o23x6286,o23x1578,o23x6310,o23x6395,o23x1512,o23x1489])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0193 : Tree := (.leaf [o23x6366])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0194 : Tree := (.leaf [o23x6366])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0195 : Tree := (.leaf [o23x6328])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0196 : Tree := (.split
    [o23x6180,o23x6286,o23x6394,o23x1512,o23x1177,o23x6241,o23x6298,o23x6332] q23x7f3_part_0192
    q23x7f3_part_0193 q23x7f3_part_0194 q23x7f3_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0197 : Tree := (.split [o23x1191, o23x6245, o23x1368,
    o23x6357, o23x1115, o23x1364, o23x6358, o23x1608,
   o23x6301, o23x1469, o23x1504, o23x6225, o23x6343, o23x6321, o23x1572, o23x1609, o23x1351,
   o23x1564, o23x6290, o23x1510, o23x1542, o23x6361, o23x6399, o23x6392, o23x1602, o23x1550,
   o23x1483, o23x6553, o23x1534] q23x7f3_part_0185 q23x7f3_part_0190 q23x7f3_part_0191
    q23x7f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0198 : Tree := (.split [o23x1431, o23x6179, o23x1691,
    o23x1433, o23x6390, o23x6425, o23x6307, o23x1658,
   o23x6287, o23x6236, o23x6445, o23x6320, o23x6322, o23x6439, o23x6305, o23x1830, o23x1352,
   o23x1212, o23x6226, o23x1597, o23x1514, o23x6217, o23x1576, o23x1598, o23x1599, o23x6396,
   o23x1573, o23x6391, o23x6527, o23x6375, o23x6548, o23x1529, o23x6354, o23x1137, o23x6368,
   o23x1363, o23x6376, o23x1218, o23x6220, o23x6227, o23x6377, o23x6228, o23x1454, o23x6204,
   o23x6541, o23x1893] q23x7f3_part_0138 q23x7f3_part_0159 q23x7f3_part_0180 q23x7f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0199 : Tree := (.leaf [o23x1002, o23x6447])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0200 : Tree := (.leaf [o23x6535])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0201 : Tree := (.leaf [o23x6535,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0202 : Tree := (.leaf [o23x6535,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0203 : Tree := (.split [o23x1079, o23x1463, o23x6522,
   o23x6214, o23x1876, o23x6529] q23x7f3_part_0199 q23x7f3_part_0200 q23x7f3_part_0201
    q23x7f3_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0204 : Tree := (.leaf [o23x1079,o23x1599])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0205 : Tree := (.leaf [o23x1433,o23x1599])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0206 : Tree := (.leaf [o23x1433,o23x1599,o23x6560])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0207 : Tree := (.leaf [o23x6560])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0208 : Tree := (.split
    [o23x1463,o23x6522,o23x6114,o23x6535,o23x1876,o23x6525] q23x7f3_part_0204 q23x7f3_part_0205
    q23x7f3_part_0206 q23x7f3_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0209 : Tree := (.leaf [o23x1463,o23x6522,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0210 : Tree := (.leaf [o23x1433,o23x1463,o23x6522,o23x1599])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0211 : Tree := (.leaf [o23x1433,o23x1599,o23x1383])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0212 : Tree := (.leaf
    [o23x6307,o23x1463,o23x1599,o23x1383,o23x6315])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0213 : Tree := (.split [o23x1431,o23x1671,o23x6534,o23x6311]
    q23x7f3_part_0209 q23x7f3_part_0210 q23x7f3_part_0211 q23x7f3_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0214 : Tree := (.leaf [o23x1079,
   o23x6214, o23x6561])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0215 : Tree := (.leaf [o23x1079,o23x6214])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0216 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0217 : Tree := (.leaf [o23x1431,o23x1079,o23x6214,o23x6447])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0218 : Tree := (.split [o23x6390, o23x1463, o23x1671,
    o23x6522, o23x6560, o23x6311, o23x6529] q23x7f3_part_0214 q23x7f3_part_0215 q23x7f3_part_0216
    q23x7f3_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0219 : Tree := (.split [o23x6209, o23x1119, o23x6165,
    o23x1369, o23x1364,
   o23x6180, o23x1326, o23x6249, o23x6154, o23x6558, o23x6484, o23x6253, o23x1345, o23x6559,
   o23x1870, o23x1514, o23x1129, o23x1810, o23x1818] q23x7f3_part_0203 q23x7f3_part_0208
    q23x7f3_part_0213 q23x7f3_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0220 : Tree := (.leaf [o23x1509, o23x6525])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0221 : Tree := (.leaf [o23x1509,o23x6525])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0222 : Tree := (.leaf [o23x1431,o23x6322,o23x1509])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0223 : Tree := (.leaf [o23x1431,o23x6525])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0224 : Tree := (.split [o23x1369,
   o23x6180, o23x1326, o23x6249, o23x6154, o23x6522, o23x6253, o23x6114, o23x6354, o23x1810,
   o23x1818] q23x7f3_part_0220 q23x7f3_part_0221 q23x7f3_part_0222 q23x7f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0225 : Tree := (.leaf [o23x6154, o23x6525, o23x1818])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0226 : Tree := (.leaf [o23x1431,o23x6395,o23x6525])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0227 : Tree := (.leaf [o23x1431,o23x6395])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0228 : Tree := (.leaf [o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0229 : Tree := (.split [o23x6143, o23x6307, o23x1044,
    o23x6521, o23x6322, o23x1509, o23x6523, o23x1306,
   o23x6346, o23x6146, o23x6354] q23x7f3_part_0225 q23x7f3_part_0226 q23x7f3_part_0227
    q23x7f3_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0230 : Tree := (.leaf [o23x1326, o23x6154, o23x1509])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0231 : Tree := (.leaf [o23x6395,o23x1509])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0232 : Tree := (.leaf [o23x6395,o23x1509])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0233 : Tree := (.leaf [o23x1326,o23x1685,o23x1529])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0234 : Tree := (.split [o23x1431, o23x6180, o23x6143,
    o23x6307, o23x6343, o23x6322, o23x1379, o23x6354] q23x7f3_part_0230 q23x7f3_part_0231
    q23x7f3_part_0232 q23x7f3_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0236 : Tree := (.leaf [o23x6143,o23x6322])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0237 : Tree := (.leaf [o23x6143,o23x6322])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0238 : Tree := (.leaf [o23x1383])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0239 : Tree := (.split [o23x1431, o23x1369, o23x6180,
    o23x1326, o23x6154, o23x6307, o23x1379, o23x6253,
   o23x6354] q23x7f3_part_0235 q23x7f3_part_0236 q23x7f3_part_0237 q23x7f3_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0240 : Tree := (.split [o23x6209, o23x1119, o23x6165,
    o23x1115, o23x1364, o23x1433, o23x6390, o23x6439,
   o23x6534, o23x1514, o23x1599, o23x6562, o23x6532, o23x1365, o23x6228] q23x7f3_part_0224
    q23x7f3_part_0229 q23x7f3_part_0234 q23x7f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0243 : Tree := (.leaf [o23x1464,o23x1529])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0244 : Tree := (.leaf [o23x6397,o23x1464])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0245 : Tree := (.split [o23x6209, o23x6165, o23x6563]
    q23x7f3_part_0241 q23x7f3_part_0242 q23x7f3_part_0243 q23x7f3_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0246 : Tree := (.leaf [o23x1685])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0247 : Tree := (.leaf [o23x6332])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0248 : Tree := (.leaf [o23x6332])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0249 : Tree := (.leaf [o23x1685])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0250 : Tree := (.split [o23x6209,o23x6165,o23x1507,o23x1529]
    q23x7f3_part_0246 q23x7f3_part_0247 q23x7f3_part_0248 q23x7f3_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0251 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0252 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0253 : Tree := (.leaf [o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0254 : Tree := (.leaf [o23x6462])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0255 : Tree := (.split [o23x6165, o23x6179, o23x1464,
    o23x6322, o23x1507, o23x6345, o23x1602, o23x6332,
   o23x6336] q23x7f3_part_0251 q23x7f3_part_0252 q23x7f3_part_0253 q23x7f3_part_0254)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0257 : Tree := (.leaf [o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0258 : Tree := (.leaf [o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0259 : Tree := (.leaf [o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0260 : Tree := (.split
    [o23x6209,o23x6165,o23x6397,o23x1464,o23x1685] q23x7f3_part_0256 q23x7f3_part_0257
    q23x7f3_part_0258 q23x7f3_part_0259)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0261 : Tree := (.split [o23x1431, o23x6245, o23x1115,
    o23x1364, o23x6180, o23x1433, o23x6390, o23x1326,
   o23x6307, o23x6343, o23x1379, o23x6253, o23x1541, o23x1446, o23x1351, o23x1561, o23x1510,
   o23x1542, o23x1597, o23x6443, o23x1870, o23x1514, o23x6399, o23x1599, o23x1383, o23x6327,
   o23x6278, o23x6329, o23x1584, o23x1312, o23x1479, o23x6298, o23x1828, o23x1530, o23x6354,
   o23x6294, o23x1483, o23x6264] q23x7f3_part_0245 q23x7f3_part_0250 q23x7f3_part_0255
    q23x7f3_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0263 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0264 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0266 : Tree := (.split [o23x1463, o23x6447, o23x6239,
    o23x1810] q23x7f3_part_0262 q23x7f3_part_0263 q23x7f3_part_0264 q23x7f3_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0267 : Tree := (.leaf [o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0269 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0270 : Tree := (.leaf [o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0271 : Tree := (.split [o23x6307,o23x1514,o23x1599]
    q23x7f3_part_0267 q23x7f3_part_0268 q23x7f3_part_0269 q23x7f3_part_0270)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0272 : Tree := (.leaf [o23x1463,o23x6239])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0273 : Tree := (.leaf [o23x1514])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0274 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0275 : Tree := (.leaf [o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0276 : Tree := (.split [o23x6307,o23x6397,o23x6447]
    q23x7f3_part_0272 q23x7f3_part_0273 q23x7f3_part_0274 q23x7f3_part_0275)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0278 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0279 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0280 : Tree := (.leaf [o23x6397])
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0281 : Tree := (.split [o23x6307,o23x1463,o23x6447,o23x6315]
    q23x7f3_part_0277 q23x7f3_part_0278 q23x7f3_part_0279 q23x7f3_part_0280)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0282 : Tree := (.split [o23x6209, o23x1431, o23x6165,
    o23x6245, o23x1369, o23x1364, o23x6180, o23x6390,
   o23x1326, o23x6184, o23x1671, o23x1464, o23x6484, o23x1379, o23x6253, o23x6534, o23x6446,
   o23x1870, o23x1383, o23x6311, o23x6279] q23x7f3_part_0266 q23x7f3_part_0271 q23x7f3_part_0276
    q23x7f3_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0283 : Tree := (.split [o23x1191, o23x6357, o23x6358,
    o23x1608, o23x1469, o23x6240, o23x1658, o23x6394,
   o23x6225, o23x6236, o23x6235, o23x1572, o23x1609, o23x6461, o23x1830, o23x1564, o23x6360,
   o23x6554, o23x6226, o23x6555, o23x6281, o23x6215, o23x1815, o23x6361, o23x1902, o23x1517,
   o23x1309, o23x1177, o23x6391, o23x6241, o23x6556, o23x6557, o23x6198, o23x1550, o23x1363,
   o23x6553, o23x6190, o23x6410] q23x7f3_part_0219 q23x7f3_part_0240 q23x7f3_part_0261
    q23x7f3_part_0282)
/-- Generated certificate helper. -/
noncomputable def q23x7f3_part_0284 : Tree := (.split [] q23x7f3_part_0076 q23x7f3_part_0117
    q23x7f3_part_0198 q23x7f3_part_0283)

/-- Generated certificate tree. -/
noncomputable def q23x7f3 : Tree := q23x7f3_part_0284
theorem okq23x7f3 : (covered 23 dirs23 (3, 3, 5) (0, -1, 0) (1, 0, 1) q23x7f3 |||
  (sunMask% [
      "2001z603/1001080000002z323/40008z18/4a82z11/8010000002z45/2z114/56z21/10000000",
      "00200160000200008z22/ez42/1c0c08z41/4280000004z13/8z142/8z40/40800000141000220",
      "04000002z90/4z68/40az22/8z20/8z160/424z21/1z16/80000001z135/1z1155/4z413/1z244",
      "2/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
