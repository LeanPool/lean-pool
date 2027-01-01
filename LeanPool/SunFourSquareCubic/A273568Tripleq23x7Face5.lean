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


/-- Subdivision tree `q23x7f5` for the tripleq23x7face5 case. -/
noncomputable def q23x7f5_part_0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0001 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0002 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0004 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0005 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0006 : Tree := (.leaf [o23x6131,o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0007 : Tree := (.leaf [o23x6595,o23x1391,o23x6507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0008 : Tree := (.split
    [o23x6416,o23x6594,o23x1602,o23x1730,o23x1772,o23x6510] q23x7f5_part_0004 q23x7f5_part_0005
    q23x7f5_part_0006 q23x7f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0009 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0010 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0011 : Tree := (.leaf [o23x6416,o23x6431,o23x1730,o23x6507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0012 : Tree := (.leaf [o23x1037,o23x1199,o23x1565])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0013 : Tree := (.split
    [o23x6594,o23x6595,o23x6373,o23x1602,o23x1772,o23x6510] q23x7f5_part_0009 q23x7f5_part_0010
    q23x7f5_part_0011 q23x7f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0014 : Tree := (.split [o23x1497, o23x6429, o23x1244,
    o23x960, o23x6423, o23x6275, o23x6466, o23x6297,
   o23x1914, o23x6201, o23x6468, o23x6384, o23x1475, o23x6213, o23x1763, o23x6388, o23x6592,
   o23x6122, o23x1663, o23x1766, o23x1535, o23x1151, o23x6593, o23x1536, o23x6511] q23x7f5_part_0002
    q23x7f5_part_0003 q23x7f5_part_0008 q23x7f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0015 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0016 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0017 : Tree := (.leaf [o23x6600, o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0018 : Tree := (.leaf [o23x6600])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0019 : Tree := (.leaf [o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0020 : Tree := (.leaf [o23x6600])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0021 : Tree := (.split [o23x1244, o23x960, o23x6423,
    o23x6275, o23x6297, o23x1914, o23x6468, o23x6384,
   o23x1766, o23x1565, o23x6593] q23x7f5_part_0017 q23x7f5_part_0018 q23x7f5_part_0019
    q23x7f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0022 : Tree := (.leaf [o23x960, o23x6275])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0023 : Tree := (.leaf [o23x1035,o23x1198,o23x6602])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0024 : Tree := (.leaf [o23x960,o23x6397,o23x6275])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0025 : Tree := (.leaf [o23x6397,o23x6275,o23x6602])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0026 : Tree := (.split [o23x1155, o23x6423, o23x6600,
    o23x1442, o23x6297, o23x6383, o23x6468, o23x6551,
   o23x6601, o23x1565] q23x7f5_part_0022 q23x7f5_part_0023 q23x7f5_part_0024 q23x7f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0027 : Tree := (.split [o23x1497, o23x1037, o23x6596,
    o23x6594, o23x6431, o23x6595, o23x6201, o23x1475,
   o23x6373, o23x6213, o23x1763, o23x6490, o23x6389, o23x1602, o23x1199, o23x6597, o23x1535,
   o23x6598, o23x1151, o23x6599] q23x7f5_part_0015 q23x7f5_part_0016 q23x7f5_part_0021
    q23x7f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0028 : Tree := (.split [o23x1276, o23x6060, o23x6110,
    o23x6306, o23x6366, o23x1277, o23x1285,
    o23x1074, o23x1208, o23x6584, o23x1181, o23x6137, o23x6477, o23x6140, o23x6160, o23x1734,
    o23x6370, o23x6585, o23x1249, o23x6586, o23x6587, o23x6409, o23x1163, o23x6505, o23x6588,
    o23x1664, o23x6589, o23x1621, o23x6590, o23x6498, o23x1744, o23x6591] q23x7f5_part_0000
    q23x7f5_part_0001 q23x7f5_part_0014 q23x7f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0029 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0030 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0031 : Tree := (.leaf [o23x6131, o23x6060, o23x6110,
   o23x6363, o23x6124])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0032 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0033 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0034 : Tree := (.leaf [o23x6110])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0035 : Tree := (.leaf [o23x1486,o23x6608])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0036 : Tree := (.split [o23x6131, o23x6363, o23x6124,
    o23x1572, o23x1609, o23x6141, o23x1127, o23x6587] q23x7f5_part_0032 q23x7f5_part_0033
    q23x7f5_part_0034 q23x7f5_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0037 : Tree := (.leaf [o23x1442,o23x6124])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0038 : Tree := (.leaf [o23x6131,o23x6363])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0039 : Tree := (.leaf [o23x6397,o23x1442,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0040 : Tree := (.leaf [o23x6394,o23x1442,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0041 : Tree := (.split
    [o23x6060,o23x6110,o23x6366,o23x6423,o23x6297,o23x6587] q23x7f5_part_0037 q23x7f5_part_0038
    q23x7f5_part_0039 q23x7f5_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0042 : Tree := (.leaf [o23x6131, o23x6110,
   o23x6363])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0043 : Tree := (.leaf [o23x6131,o23x6390,o23x6124])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0044 : Tree := (.leaf [o23x6131,o23x6110])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0045 : Tree := (.leaf [o23x956,o23x6390,o23x6124,o23x6461])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0046 : Tree := (.split [o23x1486, o23x6357, o23x6366,
    o23x6394, o23x6310, o23x1572, o23x1609, o23x6243,
   o23x6497, o23x6388, o23x1529, o23x6335, o23x1535, o23x6608] q23x7f5_part_0042 q23x7f5_part_0043
    q23x7f5_part_0044 q23x7f5_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0047 : Tree := (.split [o23x1276, o23x1497, o23x1095,
    o23x1494, o23x6596, o23x1285, o23x1074, o23x1208,
   o23x6595, o23x6530, o23x6321, o23x1209, o23x1184, o23x6477, o23x1124, o23x1475, o23x6536,
   o23x6490, o23x6606, o23x1915, o23x6389, o23x6592, o23x6438, o23x1198, o23x1199, o23x6601,
   o23x1483, o23x1908, o23x6607, o23x6339, o23x1746] q23x7f5_part_0031 q23x7f5_part_0036
    q23x7f5_part_0041 q23x7f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0048 : Tree := (.leaf [o23x1095, o23x6141])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0049 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0050 : Tree := (.leaf [o23x1486])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0051 : Tree := (.leaf [o23x1486,o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0052 : Tree := (.split [o23x1276, o23x6131, o23x6595,
    o23x1475, o23x6613, o23x6104, o23x6587] q23x7f5_part_0048 q23x7f5_part_0049 q23x7f5_part_0050
    q23x7f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0053 : Tree := (.leaf
    [o23x1276,o23x6209,o23x1119,o23x6143,o23x6335])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0054 : Tree := (.leaf [o23x1276, o23x6131, o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0055 : Tree := (.leaf [o23x1276,o23x1092])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0056 : Tree := (.leaf [o23x1276,o23x6282,o23x1368])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0057 : Tree := (.leaf [o23x6282,o23x1368,o23x6125])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0058 : Tree := (.split [o23x1486, o23x6366, o23x6351,
    o23x1285, o23x6595, o23x6487, o23x6388, o23x6335,
   o23x6508] q23x7f5_part_0054 q23x7f5_part_0055 q23x7f5_part_0056 q23x7f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0059 : Tree := (.leaf [o23x1276, o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0060 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0061 : Tree := (.leaf [o23x6282,o23x1368,o23x1512])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0062 : Tree := (.leaf [o23x1119,o23x1512])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0063 : Tree := (.split [o23x1486, o23x1092, o23x6192,
    o23x6143, o23x6366, o23x1306, o23x6335, o23x6572] q23x7f5_part_0059 q23x7f5_part_0060
    q23x7f5_part_0061 q23x7f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0064 : Tree := (.split [o23x1497, o23x1260, o23x956,
    o23x6429, o23x6390, o23x1494, o23x6609, o23x6394,
   o23x6310, o23x6124, o23x6610, o23x6322, o23x6304, o23x1572, o23x1609, o23x6461, o23x6305,
   o23x1124, o23x6144, o23x6536, o23x6490, o23x6497, o23x1822, o23x6367, o23x1809, o23x6328,
   o23x6611, o23x6606, o23x1198, o23x6601, o23x6528, o23x6553, o23x6507, o23x6612, o23x6608,
   o23x6573] q23x7f5_part_0052 q23x7f5_part_0053 q23x7f5_part_0058 q23x7f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0065 : Tree := (.split [o23x1035, o23x6134, o23x1261,
    o23x6135, o23x1037, o23x6600, o23x1277, o23x6431,
   o23x6552, o23x1657, o23x1904, o23x6382, o23x6369, o23x6137, o23x6383, o23x1579, o23x6546,
   o23x1783, o23x6504, o23x1598, o23x6603, o23x6419, o23x1347, o23x1587, o23x1531, o23x6173,
   o23x1140, o23x6602, o23x6604, o23x6177, o23x1911, o23x1204, o23x6590, o23x1205, o23x6605,
   o23x6509, o23x6598, o23x1151, o23x1206] q23x7f5_part_0029 q23x7f5_part_0030 q23x7f5_part_0047
    q23x7f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0066 : Tree := (.leaf [o23x6131])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0067 : Tree := (.leaf [o23x1277])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0069 : Tree := (.leaf [o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0070 : Tree := (.split [o23x6060, o23x6110,
   o23x1405, o23x6416, o23x960, o23x1070, o23x6486, o23x6509, o23x1169] q23x7f5_part_0066
    q23x7f5_part_0067 q23x7f5_part_0068 q23x7f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0071 : Tree := (.leaf [o23x6416, o23x1277,
   o23x6373])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0072 : Tree := (.leaf [o23x1037,o23x1277,o23x6373,o23x6213])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0073 : Tree := (.leaf [o23x1405,o23x6416,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0074 : Tree := (.leaf [o23x6373,o23x6213,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0075 : Tree := (.split [o23x6060, o23x6110, o23x960,
    o23x6431, o23x1074, o23x6587] q23x7f5_part_0071 q23x7f5_part_0072 q23x7f5_part_0073
    q23x7f5_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0076 : Tree := (.leaf [o23x6509])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0078 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0079 : Tree := (.leaf [o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0080 : Tree := (.split [o23x6060, o23x6110, o23x1405,
    o23x6416, o23x960, o23x1504, o23x6486, o23x6265,
   o23x1169] q23x7f5_part_0076 q23x7f5_part_0077 q23x7f5_part_0078 q23x7f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0081 : Tree := (.leaf [o23x6060,
   o23x6110, o23x960, o23x6431, o23x1074])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0082 : Tree := (.leaf
    [o23x6060,o23x6110,o23x6431,o23x1074,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0083 : Tree := (.leaf [o23x6282,o23x1008,o23x1542,o23x6433])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0084 : Tree := (.leaf
    [o23x6282,o23x1008,o23x1440,o23x1542,o23x6433,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0085 : Tree := (.split [o23x1405, o23x1504, o23x6343,
    o23x1285, o23x6486, o23x6513, o23x6265] q23x7f5_part_0081 q23x7f5_part_0082 q23x7f5_part_0083
    q23x7f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0086 : Tree := (.split [o23x1497, o23x6429,
   o23x1244, o23x1494, o23x6366, o23x6594, o23x1471, o23x1208, o23x6321, o23x1638, o23x1158,
   o23x6140, o23x6468, o23x6384, o23x1734, o23x6617, o23x6592, o23x1727, o23x1391, o23x1163,
   o23x6618, o23x6122, o23x1664, o23x1766, o23x6507, o23x6593] q23x7f5_part_0070 q23x7f5_part_0075
    q23x7f5_part_0080 q23x7f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0087 : Tree := (.leaf [o23x1244, o23x1037, o23x960, o23x1277,
    o23x6587, o23x1391, o23x6122, o23x6507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0088 : Tree := (.leaf
    [o23x1037,o23x960,o23x6600,o23x1277,o23x6534,o23x6587,o23x1199])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0089 : Tree := (.leaf
    [o23x1244,o23x1504,o23x6136,o23x1391,o23x1528])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0090 : Tree := (.leaf
    [o23x1504,o23x1542,o23x6551,o23x1391,o23x1528])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0091 : Tree := (.split [o23x6060,
   o23x6110, o23x6429, o23x1158, o23x6384, o23x6213, o23x6434, o23x6380, o23x6505, o23x6593]
    q23x7f5_part_0087 q23x7f5_part_0088 q23x7f5_part_0089 q23x7f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0092 : Tree := (.leaf [o23x6110, o23x1037, o23x6600,
    o23x6587])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0093 : Tree := (.leaf [o23x6110,o23x1155,o23x1037,o23x6602])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0094 : Tree := (.leaf
    [o23x6110,o23x1504,o23x6379,o23x6384,o23x1542])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0095 : Tree := (.leaf [o23x6282,o23x1155,o23x1572])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0096 : Tree := (.split [o23x6596, o23x6477, o23x6534,
    o23x6213, o23x6551, o23x6380, o23x6505, o23x1199,
   o23x1139, o23x6604, o23x6378, o23x6507] q23x7f5_part_0092 q23x7f5_part_0093 q23x7f5_part_0094
    q23x7f5_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0097 : Tree := (.leaf [o23x6060, o23x6110])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0098 : Tree := (.leaf [o23x6378])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0099 : Tree := (.leaf [o23x1683,o23x6378])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0100 : Tree := (.leaf [o23x1671,o23x6378])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0101 : Tree := (.split [o23x6282, o23x6429, o23x1504,
    o23x1638, o23x6477, o23x6384, o23x6534, o23x1542,
   o23x6433, o23x6618, o23x6265] q23x7f5_part_0097 q23x7f5_part_0098 q23x7f5_part_0099
    q23x7f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0102 : Tree := (.leaf [o23x1638, o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0103 : Tree := (.leaf [o23x6477,o23x6604])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0104 : Tree := (.leaf [o23x6247,o23x6477])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0105 : Tree := (.leaf [o23x1368,o23x6559])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0106 : Tree := (.split [o23x6282, o23x1504, o23x6379,
    o23x6384, o23x6534, o23x1542, o23x6551, o23x1694,
   o23x1531, o23x6618, o23x6378] q23x7f5_part_0102 q23x7f5_part_0103 q23x7f5_part_0104
    q23x7f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0107 : Tree := (.split [o23x1497, o23x1494, o23x6366,
    o23x6594, o23x6343, o23x1285, o23x6431, o23x6397,
   o23x6275, o23x1074, o23x1472, o23x6321, o23x6137, o23x6140, o23x1734, o23x6373, o23x1102,
   o23x6617, o23x6389, o23x1163, o23x6539, o23x6513, o23x1483, o23x6599] q23x7f5_part_0091
    q23x7f5_part_0096 q23x7f5_part_0101 q23x7f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0108 : Tree := (.leaf [o23x6617])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0109 : Tree := (.leaf [o23x6617])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0110 : Tree := (.leaf [o23x6290])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0111 : Tree := (.leaf [o23x6617])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0112 : Tree := (.split [o23x6321, o23x1507, o23x6468,
    o23x1461] q23x7f5_part_0108 q23x7f5_part_0109 q23x7f5_part_0110 q23x7f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0113 : Tree := (.leaf [o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0114 : Tree := (.leaf [o23x1440,o23x1671])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0115 : Tree := (.leaf [o23x1671,o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0116 : Tree := (.leaf [o23x6288,o23x1671,o23x1507])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0117 : Tree := (.split [o23x6321,o23x6617,o23x6433,o23x6539]
    q23x7f5_part_0113 q23x7f5_part_0114 q23x7f5_part_0115 q23x7f5_part_0116)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0118 : Tree := (.leaf [o23x6416,o23x6321,o23x6402])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0119 : Tree := (.leaf [o23x6321,o23x1671,o23x6468])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0120 : Tree := (.leaf [o23x6416,o23x1626,o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0121 : Tree := (.leaf [o23x1368,o23x1438,o23x6402,o23x6539])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0122 : Tree := (.split
    [o23x6288,o23x1507,o23x6290,o23x1461,o23x6341] q23x7f5_part_0118 q23x7f5_part_0119
    q23x7f5_part_0120 q23x7f5_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0123 : Tree := (.leaf
    [o23x1368,o23x6321,o23x1671,o23x1507,o23x6433,o23x6539,o23x1833])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0124 : Tree := (.split [o23x1497, o23x6282, o23x1405,
    o23x6429, o23x6247, o23x1494, o23x1008, o23x1504,
   o23x6343, o23x6310, o23x6397, o23x1471, o23x6136, o23x6384, o23x1542, o23x1745, o23x6262,
   o23x1391, o23x1675, o23x6513, o23x6618, o23x1664, o23x6265, o23x1767, o23x1402, o23x1459,
   o23x1460] q23x7f5_part_0112 q23x7f5_part_0117 q23x7f5_part_0122 q23x7f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0125 : Tree := (.leaf [o23x1683, o23x6140])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0126 : Tree := (.leaf [o23x1368,o23x1683])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0127 : Tree := (.leaf [o23x1368,o23x1683,o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0128 : Tree := (.leaf [o23x1368,o23x1683,o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0129 : Tree := (.split [o23x1497, o23x6429, o23x6136,
    o23x6617, o23x6389,
   o23x1402, o23x1460] q23x7f5_part_0125 q23x7f5_part_0126 q23x7f5_part_0127 q23x7f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0130 : Tree := (.leaf [o23x6429, o23x1124, o23x6551,
   o23x1402])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0131 : Tree := (.leaf [o23x1411,o23x6137,o23x1124,o23x6551])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0132 : Tree := (.leaf [o23x6274,o23x1460,o23x1461])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0133 : Tree := (.leaf [o23x6274,o23x6320,o23x6551,o23x1483])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0134 : Tree := (.split [o23x1497, o23x1368, o23x1734,
    o23x6373, o23x6389] q23x7f5_part_0130 q23x7f5_part_0131 q23x7f5_part_0132 q23x7f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0136 : Tree := (.leaf [o23x1497])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0138 : Tree := (.leaf [o23x6287])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0139 : Tree := (.split [o23x1368, o23x6429, o23x1683,
    o23x6288, o23x6136, o23x1734, o23x1460, o23x1461,
   o23x1403] q23x7f5_part_0135 q23x7f5_part_0136 q23x7f5_part_0137 q23x7f5_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0140 : Tree := (.leaf [o23x1683,
   o23x6136, o23x1460])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0141 : Tree := (.leaf [o23x1734,o23x6373])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0142 : Tree := (.leaf [o23x1683,o23x6136])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0143 : Tree := (.leaf [o23x1683])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0144 : Tree := (.split [o23x1497, o23x1368, o23x6274,
    o23x6320, o23x6389, o23x6410, o23x1461] q23x7f5_part_0140 q23x7f5_part_0141 q23x7f5_part_0142
    q23x7f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0145 : Tree := (.split [o23x6282, o23x1656, o23x6247,
    o23x1494, o23x6366, o23x6594, o23x1504, o23x1440,
   o23x6343, o23x1285, o23x6431, o23x6310, o23x6397, o23x6275, o23x6321, o23x1671, o23x6252,
   o23x6384, o23x6534, o23x1542, o23x6418, o23x6619, o23x6433, o23x1803, o23x6539, o23x6513,
   o23x6618, o23x6265, o23x6378] q23x7f5_part_0129 q23x7f5_part_0134 q23x7f5_part_0139
    q23x7f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0146 : Tree := (.split [o23x1276, o23x6284, o23x6319,
    o23x6306, o23x6423, o23x1578, o23x1442, o23x6595,
   o23x6297, o23x1096, o23x6159, o23x1657, o23x6303, o23x6500, o23x6369, o23x1914, o23x1475,
   o23x6614, o23x1763, o23x1579, o23x6585, o23x6497, o23x6494, o23x1915, o23x6388, o23x6438,
   o23x1602, o23x6413, o23x1916, o23x6332, o23x1790, o23x6544, o23x1551, o23x1785, o23x6336,
   o23x6338, o23x1663, o23x1917, o23x1535, o23x6411, o23x6340, o23x6309, o23x1772, o23x1301,
   o23x6412, o23x6615, o23x1536, o23x6616, o23x6510, o23x1206] q23x7f5_part_0086 q23x7f5_part_0107
    q23x7f5_part_0124 q23x7f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0147 : Tree := (.leaf [o23x6060,
   o23x6110, o23x6599])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0148 : Tree := (.leaf
    [o23x1184,o23x1198,o23x1529,o23x1140,o23x6177])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0149 : Tree := (.leaf [o23x6282,o23x6275,o23x1671])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0150 : Tree := (.leaf [o23x6282,o23x1671,o23x1140])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0151 : Tree := (.split [o23x1155, o23x6306, o23x1442,
    o23x1208, o23x6297, o23x6477, o23x6201,
   o23x1475, o23x6213, o23x1763, o23x1163, o23x6413, o23x1790, o23x6173] q23x7f5_part_0147
    q23x7f5_part_0148 q23x7f5_part_0149 q23x7f5_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0152 : Tree := (.leaf [o23x1035, o23x6306, o23x1442])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0153 : Tree := (.leaf [o23x1035,o23x1368,o23x6390])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0154 : Tree := (.leaf [o23x1368,o23x1442,o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0155 : Tree := (.leaf [o23x1368,o23x1691,o23x6390])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0156 : Tree := (.split [o23x6282, o23x1155, o23x6135,
    o23x6600, o23x6290, o23x1475, o23x6446, o23x1529,
   o23x1790, o23x1140, o23x1220] q23x7f5_part_0152 q23x7f5_part_0153 q23x7f5_part_0154
    q23x7f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0157 : Tree := (.leaf [o23x6275])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0158 : Tree := (.leaf [o23x6622])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0159 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0160 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0161 : Tree := (.split [o23x6282, o23x1368, o23x1504,
    o23x1442, o23x6297, o23x1671, o23x6384, o23x6213,
   o23x1542, o23x1790, o23x1301] q23x7f5_part_0157 q23x7f5_part_0158 q23x7f5_part_0159
    q23x7f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0162 : Tree := (.leaf [o23x1155])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0163 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0164 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0165 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0166 : Tree := (.split [o23x6282, o23x1368, o23x6394,
    o23x1442, o23x1671, o23x6290, o23x1529, o23x1790,
   o23x1220, o23x6622] q23x7f5_part_0162 q23x7f5_part_0163 q23x7f5_part_0164 q23x7f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0167 : Tree := (.split [o23x1276,
   o23x6319, o23x6357, o23x1494, o23x6594, o23x6343, o23x6431, o23x6397, o23x6595, o23x6364,
   o23x6137, o23x1124, o23x6379, o23x1734, o23x6559, o23x6385, o23x6585, o23x6617, o23x6380,
   o23x6349, o23x1199, o23x6513, o23x6602, o23x1483, o23x1663, o23x6604, o23x6607, o23x1151,
   o23x1296] q23x7f5_part_0151 q23x7f5_part_0156 q23x7f5_part_0161 q23x7f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0168 : Tree := (.leaf [o23x6595, o23x6605])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0169 : Tree := (.leaf [o23x6595,o23x6605])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0170 : Tree := (.leaf [o23x6595,o23x1296])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0171 : Tree := (.leaf [o23x6553])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0172 : Tree := (.split [o23x1276, o23x1155, o23x1494,
   o23x1151] q23x7f5_part_0168 q23x7f5_part_0169 q23x7f5_part_0170 q23x7f5_part_0171)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0173 : Tree := (.leaf [o23x6143, o23x6166, o23x6624,
    o23x6546, o23x6605, o23x1151])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0174 : Tree := (.leaf [o23x1119,o23x6429,o23x6143,o23x6546])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0175 : Tree := (.leaf [o23x6364,o23x1507,o23x6546,o23x6412])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0176 : Tree := (.leaf [o23x1119,o23x6143,o23x6364,o23x1597])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0177 : Tree := (.split [o23x1494, o23x1230, o23x1658,
    o23x1609, o23x6360, o23x1630, o23x6354, o23x6553,
   o23x1746] q23x7f5_part_0173 q23x7f5_part_0174 q23x7f5_part_0175 q23x7f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0178 : Tree := (.leaf [o23x1276,o23x1191,o23x1494])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0179 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0180 : Tree := (.leaf [o23x6360,o23x1630])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0181 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0182 : Tree := (.leaf [o23x1703])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0183 : Tree := (.split [o23x1191,o23x1658,o23x1609,o23x6354]
    q23x7f5_part_0179 q23x7f5_part_0180 q23x7f5_part_0181 q23x7f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0184 : Tree := (.split [o23x6282, o23x1260, o23x1368,
    o23x1691, o23x6357, o23x6390, o23x6302, o23x6594,
   o23x6394, o23x6287, o23x1626, o23x6322, o23x6461, o23x1124, o23x6379, o23x6290, o23x1212,
   o23x6446, o23x6226, o23x6623, o23x6380, o23x6349, o23x1529, o23x6381, o23x1137, o23x6602,
   o23x1483, o23x6415, o23x1220, o23x6583, o23x6598] q23x7f5_part_0172 q23x7f5_part_0177
    q23x7f5_part_0178 q23x7f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0185 : Tree := (.leaf [o23x1191, o23x1124, o23x6379,
    o23x1734, o23x6619])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0186 : Tree := (.leaf [o23x1734])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0187 : Tree := (.leaf [o23x6374])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0189 : Tree := (.leaf [o23x6374])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0190 : Tree := (.split [o23x1191,o23x1658,o23x1124,o23x6379]
    q23x7f5_part_0186 q23x7f5_part_0187 q23x7f5_part_0188 q23x7f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0191 : Tree := (.leaf
    [o23x1191,o23x6247,o23x1658,o23x6338,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0194 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0196 : Tree := (.split [o23x1191,o23x1658,o23x1124,o23x6380]
    q23x7f5_part_0192 q23x7f5_part_0193 q23x7f5_part_0194 q23x7f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0197 : Tree := (.split [o23x1276, o23x6282, o23x1368,
    o23x6319, o23x6357, o23x1494, o23x6594, o23x1504,
   o23x6343, o23x6431, o23x6397, o23x1442, o23x6320, o23x6595, o23x1190, o23x1671, o23x6322,
   o23x1651, o23x6384, o23x1542, o23x6559, o23x6385, o23x6349, o23x6413, o23x6264, o23x6463,
   o23x6412, o23x6456, o23x6464] q23x7f5_part_0185 q23x7f5_part_0190 q23x7f5_part_0191
    q23x7f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0198 : Tree := (.leaf [o23x1276, o23x1191, o23x6282,
    o23x1368, o23x6357, o23x1433, o23x1658, o23x6394,
   o23x1504, o23x1124, o23x6379, o23x6290, o23x6559, o23x6385, o23x6370, o23x6374, o23x1602])
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0199 : Tree := (.split [o23x1497, o23x1486, o23x6366,
    o23x6442, o23x1578, o23x1285, o23x6310, o23x1472,
   o23x6552, o23x6321, o23x1209, o23x1572, o23x6383, o23x6373, o23x6534, o23x6551, o23x6536,
   o23x6490, o23x1579, o23x6497, o23x1512, o23x1576, o23x6367, o23x6620, o23x1274, o23x1919,
   o23x6388, o23x6389, o23x6601, o23x6621, o23x6539, o23x1531, o23x6512, o23x6378, o23x6507,
   o23x6339, o23x1911, o23x1623, o23x1920, o23x6612, o23x6341, o23x6591] q23x7f5_part_0167
    q23x7f5_part_0184 q23x7f5_part_0197 q23x7f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x7f5_part_0200 : Tree := (.split [] q23x7f5_part_0028 q23x7f5_part_0065
    q23x7f5_part_0146 q23x7f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q23x7f5 : Tree := q23x7f5_part_0200
theorem okq23x7f5 : (covered 23 dirs23 (3, 3, 5) (0, 0, -1) (1, 1, 0) q23x7f5 |||
  (sunMask% [
      "3001040040002z564/2z908/1z1541/2z38/10000004z52/1z22/80000000002z69/10000az32/",
      "20080010100002z22/a6z45/802z19/8z599/2z82/2001z19/4z129/20040001z84/2z15/40001",
      "z13/200001z14/4z66/208z20/1z161/4z10/8z53/10844z12/22z20/844z13/44000000008z40",
      "2/2z156/48080000000804008z52/1z75/80000002z49/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
