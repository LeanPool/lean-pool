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


/-- Subdivision tree `q23x7f1` for the tripleq23x7face1 case. -/
noncomputable def q23x7f1_part_0000 : Tree := (.leaf [o23x993, o23x1492, o23x6280,
    o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0001 : Tree := (.leaf [o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0002 : Tree := (.leaf [o23x6284,o23x1682])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0003 : Tree := (.leaf [o23x993,o23x6285])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0004 : Tree := (.leaf [o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0005 : Tree := (.split [o23x6282,o23x1492,o23x6283,o23x1916]
    q23x7f1_part_0001 q23x7f1_part_0002 q23x7f1_part_0003 q23x7f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0006 : Tree := (.leaf [o23x993,o23x1492,o23x1244,o23x6285])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0007 : Tree := (.leaf
    [o23x1431,o23x1492,o23x6280,o23x1682,o23x6097])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0008 : Tree := (.split [o23x6272, o23x1113, o23x6191,
    o23x1259, o23x999, o23x6086, o23x6087,
    o23x6273, o23x6274, o23x1409, o23x1463, o23x1010, o23x1110, o23x6275, o23x6276, o23x1413,
    o23x1017, o23x1416, o23x6244, o23x6277, o23x6102, o23x6278, o23x1419, o23x1343, o23x1423,
    o23x6157, o23x6279, o23x1697] q23x7f1_part_0000 q23x7f1_part_0005 q23x7f1_part_0006
    q23x7f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0009 : Tree := (.leaf [o23x6086, o23x1409, o23x1010,
   o23x6295, o23x1343])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0010 : Tree := (.leaf [o23x1469,o23x6295,o23x1585])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0011 : Tree := (.leaf [o23x6086,o23x1409,o23x6295,o23x1585])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0012 : Tree := (.leaf [o23x6086,o23x6295,o23x1334])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0013 : Tree := (.split [o23x6272, o23x1113, o23x6191,
    o23x999,
   o23x6273, o23x1682, o23x1463, o23x1017, o23x6294] q23x7f1_part_0009 q23x7f1_part_0010
    q23x7f1_part_0011 q23x7f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0014 : Tree := (.leaf [o23x1113, o23x999, o23x6155, o23x1682,
    o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0015 : Tree := (.leaf
    [o23x1364,o23x6301,o23x6302,o23x1504,o23x6303,o23x6304,o23x1351,o23x6305,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0016 : Tree := (.leaf
    [o23x1113,o23x999,o23x6306,o23x6302,o23x1776])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0017 : Tree := (.leaf
    [o23x1113,o23x999,o23x6155,o23x1364,o23x1469,o23x6307,o23x1504])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0018 : Tree := (.split [o23x6296, o23x1471, o23x1472,
    o23x6297, o23x6295, o23x1475, o23x1510, o23x1542,
   o23x1476, o23x1870, o23x1517, o23x1545, o23x1585, o23x1616, o23x6298, o23x1530, o23x6299,
   o23x6300] q23x7f1_part_0014 q23x7f1_part_0015 q23x7f1_part_0016 q23x7f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0019 : Tree := (.leaf [o23x6273, o23x1463, o23x6309])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0020 : Tree := (.leaf [o23x6310,o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0021 : Tree := (.leaf [o23x6310,o23x1475,o23x6309])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0022 : Tree := (.leaf [o23x1463,o23x6294])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0023 : Tree := (.split [o23x1113, o23x999, o23x6306,
    o23x6296, o23x6302, o23x1471, o23x1472, o23x6297,
   o23x6303, o23x6295, o23x1499, o23x1703, o23x1776, o23x1585, o23x1616, o23x6279, o23x6308]
    q23x7f1_part_0019 q23x7f1_part_0020 q23x7f1_part_0021 q23x7f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0024 : Tree := (.leaf [o23x6272, o23x6191, o23x1334])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0025 : Tree := (.leaf
    [o23x1326,o23x1542,o23x1335,o23x1585,o23x6298,o23x1530,o23x6311])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0026 : Tree := (.leaf
    [o23x1472,o23x6297,o23x1413,o23x1499,o23x1017,o23x1585,o23x1616,o23x6298])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0027 : Tree := (.leaf
    [o23x6272,o23x6191,o23x6180,o23x1326,o23x1685,o23x6298])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0028 : Tree := (.split [o23x1113, o23x999, o23x6155,
    o23x1364, o23x1469, o23x1682, o23x1463, o23x6295,
   o23x1870, o23x6294, o23x1677] q23x7f1_part_0024 q23x7f1_part_0025 q23x7f1_part_0026
    q23x7f1_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0029 : Tree := (.split [o23x6282, o23x6284, o23x6085,
    o23x1433, o23x1434, o23x6286, o23x1437, o23x6287,
   o23x1440, o23x1442, o23x6276, o23x1411, o23x6288, o23x1507, o23x1541, o23x6289, o23x1559,
   o23x6290, o23x6291, o23x6292, o23x6293, o23x1423, o23x6157, o23x1697, o23x1454, o23x1687,
   o23x1623, o23x1459, o23x1460, o23x1461] q23x7f1_part_0013 q23x7f1_part_0018 q23x7f1_part_0023
    q23x7f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0030 : Tree := (.leaf [o23x6272, o23x993, o23x1492, o23x6086,
    o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0031 : Tree := (.leaf [o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0032 : Tree := (.leaf [o23x6296])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0033 : Tree := (.leaf [o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0034 : Tree := (.leaf [o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0035 : Tree := (.split [o23x993, o23x6306, o23x6287,
    o23x1472, o23x1745, o23x1703, o23x1585, o23x1616,
   o23x6122] q23x7f1_part_0031 q23x7f1_part_0032 q23x7f1_part_0033 q23x7f1_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0036 : Tree := (.leaf
    [o23x993,o23x1492,o23x6086,o23x1010,o23x6091,o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0037 : Tree := (.leaf [o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0039 : Tree := (.leaf [o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0040 : Tree := (.leaf [o23x1343])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0041 : Tree := (.split
    [o23x6272,o23x6191,o23x6086,o23x6087,o23x6273,o23x1010] q23x7f1_part_0037 q23x7f1_part_0038
    q23x7f1_part_0039 q23x7f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0042 : Tree := (.split [o23x1113, o23x6282, o23x6284,
    o23x6085, o23x1433, o23x1434, o23x1437, o23x1409,
   o23x1463, o23x6275, o23x6288, o23x6297, o23x1491, o23x1507, o23x6312, o23x6303, o23x6295,
   o23x6290, o23x1499, o23x1449, o23x1776, o23x6313, o23x6293, o23x1423, o23x6157, o23x6314,
   o23x6279, o23x6308, o23x1697, o23x6285, o23x1327, o23x6106, o23x1667, o23x6309, o23x1460]
    q23x7f1_part_0030 q23x7f1_part_0035 q23x7f1_part_0036 q23x7f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0043 : Tree := (.leaf [o23x6280, o23x6086, o23x1658,
    o23x6316, o23x6244,
   o23x1343])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0044 : Tree := (.leaf [o23x6280,o23x6086,o23x1343])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0045 : Tree := (.leaf [o23x6284,o23x6298])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0046 : Tree := (.leaf [o23x6284,o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0047 : Tree := (.leaf [o23x6280,o23x6298,o23x6317])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0048 : Tree := (.split [o23x1364,o23x1658,o23x6311]
    q23x7f1_part_0044 q23x7f1_part_0045 q23x7f1_part_0046 q23x7f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0049 : Tree := (.leaf [o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0050 : Tree := (.leaf [o23x6284])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0051 : Tree := (.leaf [o23x6284])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0052 : Tree := (.leaf [o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0053 : Tree := (.split
    [o23x6086,o23x6275,o23x6244,o23x1343,o23x1697] q23x7f1_part_0049 q23x7f1_part_0050
    q23x7f1_part_0051 q23x7f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0054 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0055 : Tree := (.leaf [o23x1003])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0056 : Tree := (.leaf [o23x1003])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0057 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0058 : Tree := (.split
    [o23x6280,o23x1658,o23x6316,o23x6244,o23x1343] q23x7f1_part_0054 q23x7f1_part_0055
    q23x7f1_part_0056 q23x7f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0059 : Tree := (.split [o23x6272, o23x1113, o23x1431,
    o23x6191, o23x1492, o23x999, o23x6155, o23x1433,
   o23x1469, o23x6274, o23x1682, o23x1463, o23x6276, o23x1413, o23x1017, o23x1334, o23x1489,
   o23x6283, o23x6315, o23x6157] q23x7f1_part_0043 q23x7f1_part_0048 q23x7f1_part_0053
    q23x7f1_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0060 : Tree := (.split [o23x6245, o23x1368, o23x6246,
    o23x1369, o23x6247, o23x1371, o23x6248,
    o23x6249, o23x6250, o23x1375, o23x6121, o23x6251, o23x6252, o23x1379, o23x6253, o23x1382,
    o23x1561, o23x6254, o23x6255, o23x6256, o23x6257, o23x1383, o23x1384, o23x1385, o23x1389,
    o23x6258, o23x6259, o23x6260, o23x6261, o23x6262, o23x1391, o23x1552, o23x6263, o23x6264,
    o23x6265, o23x6266, o23x6267, o23x6268, o23x6269, o23x6270, o23x1400, o23x1402, o23x1403,
    o23x6271] q23x7f1_part_0008 q23x7f1_part_0029 q23x7f1_part_0042 q23x7f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0061 : Tree := (.leaf [o23x6355, o23x1385, o23x1616,
    o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0062 : Tree := (.leaf
    [o23x6357,o23x6358,o23x6359,o23x1658,o23x1564,o23x1616])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0063 : Tree := (.leaf
    [o23x1564,o23x6355,o23x1385,o23x1616,o23x6356])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0064 : Tree := (.leaf [o23x1564,o23x6360,o23x6361])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0065 : Tree := (.split [o23x6247, o23x6248, o23x1555,
   o23x6351, o23x6307, o23x1375, o23x1376, o23x1445, o23x1559, o23x1571, o23x1585, o23x6352,
   o23x6353, o23x6293, o23x6354] q23x7f1_part_0061 q23x7f1_part_0062 q23x7f1_part_0063
    q23x7f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0066 : Tree := (.leaf [o23x1555])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0067 : Tree := (.leaf [o23x6366,o23x1576,o23x6367,o23x6368])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0068 : Tree := (.leaf [o23x1555,o23x1576,o23x6368])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0069 : Tree := (.leaf [o23x1576])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0070 : Tree := (.split [o23x6358, o23x6362, o23x6307,
    o23x6359, o23x1658, o23x1578, o23x6363, o23x1556,
   o23x6364, o23x1379, o23x1564, o23x6365, o23x1585, o23x1803, o23x6354, o23x6228] q23x7f1_part_0066
    q23x7f1_part_0067 q23x7f1_part_0068 q23x7f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0071 : Tree := (.leaf [o23x1375, o23x6353,
   o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0072 : Tree := (.leaf
    [o23x6359,o23x1658,o23x1576,o23x6368,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0073 : Tree := (.leaf [o23x6359,o23x1658,o23x6368,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0074 : Tree := (.leaf
    [o23x6358,o23x1658,o23x6371,o23x1564,o23x6354])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0075 : Tree := (.split [o23x6247, o23x1407, o23x1555,
    o23x6351, o23x1578, o23x1376, o23x1445, o23x6369,
   o23x6370, o23x6355, o23x1571, o23x1385, o23x1585, o23x1803] q23x7f1_part_0071 q23x7f1_part_0072
    q23x7f1_part_0073 q23x7f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0076 : Tree := (.leaf [o23x6247, o23x1469, o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0077 : Tree := (.leaf [o23x1608,o23x1469,o23x6359,o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0078 : Tree := (.leaf [o23x6247,o23x6351,o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0079 : Tree := (.leaf [o23x1608,o23x1469,o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0080 : Tree := (.split [o23x6248, o23x6358, o23x1555,
    o23x6307, o23x6240, o23x1658, o23x6363, o23x6371,
   o23x1564, o23x1870, o23x6361, o23x1571, o23x6293, o23x1828, o23x6354, o23x1365] q23x7f1_part_0076
    q23x7f1_part_0077 q23x7f1_part_0078 q23x7f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0081 : Tree := (.split [o23x1191, o23x6245, o23x6284,
    o23x1538, o23x1368, o23x1434,
   o23x6296, o23x1437, o23x1438, o23x1440, o23x6343, o23x6252, o23x6295, o23x1541, o23x1351,
   o23x6344, o23x1475, o23x1542, o23x6345, o23x6346, o23x6347, o23x1545, o23x6348, o23x6292,
   o23x6349, o23x1550, o23x1696, o23x6350, o23x1697] q23x7f1_part_0065 q23x7f1_part_0070
    q23x7f1_part_0075 q23x7f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0082 : Tree := (.leaf [o23x1497, o23x6358, o23x1564,
    o23x1599])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0083 : Tree := (.leaf [o23x1276,o23x1497,o23x1564])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0084 : Tree := (.leaf [o23x1564])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0085 : Tree := (.leaf [o23x6379])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0086 : Tree := (.leaf [o23x6380])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0087 : Tree := (.leaf [o23x1564])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0088 : Tree := (.split [o23x1276,o23x1497] q23x7f1_part_0084
    q23x7f1_part_0085 q23x7f1_part_0086 q23x7f1_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0089 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0090 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0091 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0092 : Tree := (.leaf [o23x6381])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0093 : Tree := (.split [o23x6179, o23x6358, o23x1564,
    o23x6361, o23x6256, o23x1599, o23x6354, o23x1363] q23x7f1_part_0089 q23x7f1_part_0090
    q23x7f1_part_0091 q23x7f1_part_0092)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0094 : Tree := (.split [o23x1191, o23x6282, o23x6245,
    o23x1486, o23x1368, o23x6357, o23x6366, o23x1434,
   o23x1574, o23x1658, o23x1578, o23x6363, o23x6343, o23x6310, o23x1379, o23x1572, o23x1351,
   o23x6372, o23x1475, o23x6373, o23x1212, o23x6370, o23x1576, o23x6367, o23x1703, o23x1584,
   o23x6374, o23x6375, o23x1602, o23x6298, o23x6368, o23x1365, o23x6376, o23x1483, o23x6377,
   o23x6378, o23x6228] q23x7f1_part_0082 q23x7f1_part_0083 q23x7f1_part_0088 q23x7f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0096 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0097 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0099 : Tree := (.split [o23x6245, o23x6247, o23x6351,
    o23x1437, o23x1438,
   o23x1285, o23x1471, o23x6295, o23x6345, o23x6355, o23x1571, o23x6292, o23x1915, o23x1644,
   o23x6298, o23x1696, o23x6265, o23x1697] q23x7f1_part_0095 q23x7f1_part_0096 q23x7f1_part_0097
    q23x7f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0100 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0102 : Tree := (.leaf [o23x6247])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0104 : Tree := (.split
    [o23x1276,o23x1497,o23x6366,o23x6388,o23x6389,o23x6265] q23x7f1_part_0100 q23x7f1_part_0101
    q23x7f1_part_0102 q23x7f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0105 : Tree := (.leaf
    [o23x1276,o23x6247,o23x6306,o23x6366,o23x1438,o23x1471,o23x6388,o23x1391,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0106 : Tree := (.leaf [o23x1364, o23x6247, o23x1571,
    o23x6354, o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0107 : Tree := (.leaf
    [o23x1276,o23x1497,o23x1564,o23x6388,o23x6374])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0108 : Tree := (.leaf [o23x1276,o23x6247,o23x1437,o23x6265])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0109 : Tree := (.leaf
    [o23x1364,o23x6358,o23x1564,o23x6344,o23x1212,o23x6367,o23x6354])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0110 : Tree := (.split [o23x6366, o23x6363, o23x1379,
    o23x6295, o23x1351, o23x6345, o23x1545, o23x6348,
   o23x1483, o23x1696, o23x1697] q23x7f1_part_0106 q23x7f1_part_0107 q23x7f1_part_0108
    q23x7f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0111 : Tree := (.split [o23x1191, o23x6282, o23x6284,
    o23x1368, o23x6357, o23x1434, o23x1407, o23x6296,
   o23x6362, o23x6359, o23x1658, o23x1578, o23x6343, o23x6310, o23x6364, o23x6252, o23x6382,
   o23x6372, o23x6383, o23x6384, o23x1475, o23x1542, o23x6385, o23x6370, o23x6347, o23x1576,
   o23x1615, o23x1919, o23x6386, o23x1385, o23x1585, o23x6387, o23x1803, o23x6349, o23x6368,
   o23x1552, o23x6350, o23x6378] q23x7f1_part_0099 q23x7f1_part_0104 q23x7f1_part_0105
    q23x7f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0112 : Tree := (.leaf [o23x6284])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0113 : Tree := (.leaf [o23x6359,o23x6236])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0114 : Tree := (.leaf [o23x6284,o23x6359])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0115 : Tree := (.leaf [o23x6394,o23x6236])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0116 : Tree := (.split [o23x6248, o23x1469, o23x1578,
   o23x6393, o23x6235, o23x6253, o23x1212, o23x1870, o23x6368, o23x1696, o23x6350] q23x7f1_part_0112
    q23x7f1_part_0113 q23x7f1_part_0114 q23x7f1_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0117 : Tree := (.leaf [o23x6179, o23x6366, o23x1469,
    o23x1578, o23x6225, o23x6395, o23x1212, o23x6396,
   o23x6374, o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0118 : Tree := (.leaf [o23x6248, o23x6240, o23x6364,
    o23x6235])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0119 : Tree := (.leaf [o23x1556,o23x6364,o23x6235,o23x6374])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0120 : Tree := (.leaf [o23x1407,o23x6362,o23x6364,o23x6367])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0121 : Tree := (.leaf [o23x6248,o23x1469,o23x6240])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0122 : Tree := (.split [o23x6284, o23x6366, o23x1578,
    o23x1212, o23x1576, o23x6368, o23x6376, o23x1696] q23x7f1_part_0118 q23x7f1_part_0119
    q23x7f1_part_0120 q23x7f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0123 : Tree := (.leaf [o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0124 : Tree := (.leaf [o23x6179,o23x1115,o23x6366,o23x6226])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0125 : Tree := (.leaf [o23x6366,o23x1578])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0126 : Tree := (.leaf [o23x6179,o23x1115,o23x6226])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0127 : Tree := (.split [o23x6248, o23x1608, o23x1469,
    o23x6240, o23x6394, o23x6236, o23x6253, o23x1212,
   o23x6396, o23x6368, o23x1363] q23x7f1_part_0123 q23x7f1_part_0124 q23x7f1_part_0125
    q23x7f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0128 : Tree := (.split [o23x1191, o23x6282, o23x6245,
    o23x1368, o23x6357, o23x1364, o23x6390, o23x1434,
   o23x6358, o23x6307, o23x1658, o23x6343, o23x1379, o23x6295, o23x1541, o23x1572, o23x1351,
   o23x1564, o23x6344, o23x1475, o23x1542, o23x6345, o23x1597, o23x6361, o23x1599, o23x1545,
   o23x1489, o23x6391, o23x1584, o23x6387, o23x6392, o23x1602, o23x6298, o23x1828, o23x1550,
   o23x6354, o23x1606, o23x1365, o23x1483, o23x6228] q23x7f1_part_0116 q23x7f1_part_0117
    q23x7f1_part_0122 q23x7f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0129 : Tree := (.split [o23x6318, o23x6319, o23x1433,
    o23x6301, o23x6286, o23x6274, o23x1504, o23x6287,
   o23x1442, o23x6320, o23x6288, o23x6321, o23x6322, o23x1507, o23x1509, o23x6290, o23x1510,
   o23x1512, o23x1514, o23x6323, o23x6324, o23x1517, o23x1518, o23x6325, o23x6326, o23x6327,
   o23x6328, o23x6329, o23x6330, o23x6331, o23x1528, o23x1529, o23x6332, o23x1530, o23x6333,
   o23x6334, o23x6294, o23x1531, o23x6335, o23x6336, o23x6337, o23x6338, o23x1532, o23x1534,
   o23x1535, o23x6339, o23x6299, o23x1454, o23x6267, o23x6268, o23x6340, o23x1461, o23x6341,
   o23x1536, o23x6342] q23x7f1_part_0081 q23x7f1_part_0094 q23x7f1_part_0111 q23x7f1_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0130 : Tree := (.leaf [o23x1113,
   o23x1369, o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0131 : Tree := (.leaf [o23x6287,o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0132 : Tree := (.leaf [o23x6086,o23x1247])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0133 : Tree := (.leaf [o23x1113,o23x1369,o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0134 : Tree := (.split [o23x993,
   o23x1497, o23x6405, o23x6085, o23x1382, o23x6406, o23x6313, o23x1899] q23x7f1_part_0130
    q23x7f1_part_0131 q23x7f1_part_0132 q23x7f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0135 : Tree := (.leaf [o23x1497, o23x6085, o23x1732,
    o23x1433, o23x6249, o23x1491,
   o23x1899])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0136 : Tree := (.leaf
    [o23x6405,o23x6319,o23x6085,o23x1433,o23x6322,o23x6413,o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0137 : Tree := (.leaf
    [o23x1497,o23x6405,o23x6085,o23x1732,o23x1860,o23x1899])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0138 : Tree := (.leaf
    [o23x6245,o23x6405,o23x6085,o23x1433,o23x6249,o23x1375,o23x6322])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0139 : Tree := (.split [o23x6296, o23x6407, o23x1578,
    o23x6287, o23x6343, o23x6382, o23x6408, o23x6383,
   o23x1475, o23x1542, o23x1562, o23x6330, o23x6409, o23x6349, o23x6410, o23x1767, o23x6411,
   o23x1687, o23x6412] q23x7f1_part_0135 q23x7f1_part_0136 q23x7f1_part_0137 q23x7f1_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0140 : Tree := (.leaf [o23x6414])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0141 : Tree := (.leaf [o23x6414])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0142 : Tree := (.leaf [o23x6414])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0143 : Tree := (.leaf [o23x6313])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0144 : Tree := (.split [o23x993, o23x1497, o23x6405,
    o23x6085, o23x1382, o23x6383, o23x1475, o23x6406,
   o23x1899] q23x7f1_part_0140 q23x7f1_part_0141 q23x7f1_part_0142 q23x7f1_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0145 : Tree := (.leaf [o23x993, o23x1497, o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0146 : Tree := (.leaf [o23x6416,o23x6409,o23x1767,o23x6411])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0147 : Tree := (.leaf [o23x993,o23x1497,o23x6405])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0148 : Tree := (.leaf [o23x1113,o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0149 : Tree := (.split [o23x6245, o23x6085, o23x1433,
    o23x6296, o23x6249, o23x6287, o23x1375, o23x1491,
   o23x6251, o23x6253, o23x1015, o23x1382, o23x1475, o23x1423, o23x6415, o23x6308] q23x7f1_part_0145
    q23x7f1_part_0146 q23x7f1_part_0147 q23x7f1_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0150 : Tree := (.split [o23x6246, o23x1371, o23x1494,
    o23x1738, o23x1008, o23x1471, o23x6401,
   o23x1411, o23x1626, o23x6402, o23x1507, o23x6312, o23x6303, o23x6403, o23x6289, o23x6136,
   o23x1499, o23x1745, o23x6404, o23x1630, o23x1383, o23x1551, o23x6279, o23x1697, o23x6285,
   o23x6266, o23x6106, o23x1667, o23x1631, o23x6309, o23x1460, o23x1461] q23x7f1_part_0134
    q23x7f1_part_0139 q23x7f1_part_0144 q23x7f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0151 : Tree := (.leaf [o23x6405, o23x1656, o23x1768,
    o23x1578, o23x1008,
   o23x1745, o23x6422, o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0152 : Tree := (.leaf
    [o23x1276,o23x1656,o23x6423,o23x1096,o23x6424])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0153 : Tree := (.leaf
    [o23x6405,o23x1656,o23x1768,o23x6423,o23x1578,o23x1096,o23x1745,o23x6422,o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0154 : Tree := (.leaf
    [o23x1433,o23x6425,o23x1008,o23x6320,o23x6337,o23x6426])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0155 : Tree := (.split [o23x1683, o23x1626, o23x1507,
    o23x6136, o23x6345, o23x1795, o23x6413, o23x1697,
   o23x1631, o23x6309, o23x1460] q23x7f1_part_0151 q23x7f1_part_0152 q23x7f1_part_0153
    q23x7f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0156 : Tree := (.leaf [o23x1683, o23x1507, o23x1697])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0157 : Tree := (.leaf [o23x1683,o23x1790])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0158 : Tree := (.leaf [o23x1683,o23x1790])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0159 : Tree := (.leaf [o23x1507,o23x1697])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0160 : Tree := (.split [o23x1276, o23x1656, o23x6357,
    o23x6366, o23x1658, o23x6320, o23x1096, o23x6413,
   o23x6309, o23x6424, o23x6427] q23x7f1_part_0156 q23x7f1_part_0157 q23x7f1_part_0158
    q23x7f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0161 : Tree := (.leaf [o23x1745])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0162 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0163 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0164 : Tree := (.leaf [o23x6366])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0165 : Tree := (.split [o23x1276, o23x1656, o23x6423,
    o23x1683, o23x1096, o23x1507, o23x6136, o23x6413,
   o23x1790, o23x1697, o23x6428, o23x6309, o23x6424] q23x7f1_part_0161 q23x7f1_part_0162
    q23x7f1_part_0163 q23x7f1_part_0164)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0166 : Tree := (.leaf [o23x6245,
   o23x6430, o23x1795, o23x1454, o23x6428, o23x1631, o23x6309, o23x1460])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0167 : Tree := (.leaf
    [o23x1276,o23x6357,o23x6366,o23x1658,o23x6431,o23x1454])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0168 : Tree := (.leaf
    [o23x1276,o23x1656,o23x6423,o23x1658,o23x1683,o23x1096,o23x6309])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0169 : Tree := (.leaf
    [o23x6245,o23x6357,o23x1658,o23x1285,o23x6430,o23x6321,o23x6298,o23x6299,o23x1454])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0170 : Tree := (.split [o23x1433, o23x6425, o23x1578,
    o23x1440, o23x6320, o23x1507, o23x1657, o23x1510,
   o23x6345, o23x6413, o23x6337, o23x1697, o23x6378, o23x6426, o23x6424] q23x7f1_part_0166
    q23x7f1_part_0167 q23x7f1_part_0168 q23x7f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0171 : Tree := (.split [o23x6319, o23x1494, o23x6296,
    o23x6286, o23x6287, o23x6343, o23x1471, o23x1442,
   o23x1411, o23x1671, o23x6417, o23x6303, o23x6382, o23x1659, o23x6383, o23x1651, o23x6384,
   o23x1475, o23x1542, o23x6404, o23x1630, o23x6418, o23x6419, o23x1562, o23x1644, o23x6349,
   o23x1530, o23x6420, o23x6368, o23x1551, o23x6410, o23x1767, o23x6411, o23x1461, o23x6421]
    q23x7f1_part_0155 q23x7f1_part_0160 q23x7f1_part_0165 q23x7f1_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0172 : Tree := (.leaf [o23x993, o23x6085, o23x6406,
    o23x1631])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0173 : Tree := (.leaf [o23x6319])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0174 : Tree := (.leaf [o23x6319,o23x6085,o23x1732,o23x972])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0175 : Tree := (.leaf [o23x6085,o23x1732,o23x6410,o23x1631])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0176 : Tree := (.split [o23x1244, o23x6416, o23x6402,
    o23x6414, o23x1860] q23x7f1_part_0172 q23x7f1_part_0173 q23x7f1_part_0174 q23x7f1_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0177 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0178 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0179 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0180 : Tree := (.leaf [o23x6429])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0181 : Tree := (.split
    [o23x1276,o23x6319,o23x1096,o23x1671,o23x6433,o23x1664] q23x7f1_part_0177 q23x7f1_part_0178
    q23x7f1_part_0179 q23x7f1_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0182 : Tree := (.leaf [o23x972])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0183 : Tree := (.leaf [o23x1276])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0184 : Tree := (.leaf [o23x972])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0185 : Tree := (.leaf [o23x1651,o23x1517])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0186 : Tree := (.split
    [o23x6319,o23x6429,o23x1244,o23x1096,o23x6402,o23x1664] q23x7f1_part_0182 q23x7f1_part_0183
    q23x7f1_part_0184 q23x7f1_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0187 : Tree := (.leaf [o23x1738,o23x1860])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0188 : Tree := (.leaf [o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0189 : Tree := (.leaf [o23x6434,o23x1530,o23x1664])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0190 : Tree := (.leaf [o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0191 : Tree := (.split
    [o23x6319,o23x1671,o23x1651,o23x1517,o23x6410,o23x1631] q23x7f1_part_0187 q23x7f1_part_0188
    q23x7f1_part_0189 q23x7f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0192 : Tree := (.split [o23x1497, o23x6405, o23x1405,
    o23x1494, o23x6296, o23x6343, o23x1471, o23x6401,
   o23x1507, o23x6403, o23x1659, o23x6408, o23x6136, o23x6384, o23x1475, o23x1542, o23x1745,
   o23x1562, o23x6413, o23x1790, o23x1917, o23x1697, o23x6285, o23x1767, o23x6432, o23x6309,
   o23x1460, o23x1661, o23x1461] q23x7f1_part_0176 q23x7f1_part_0181 q23x7f1_part_0186
    q23x7f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0193 : Tree := (.leaf [o23x999, o23x1738,
   o23x1872, o23x1015, o23x1545, o23x1776, o23x1423, o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0194 : Tree := (.leaf
    [o23x1738,o23x1440,o23x1872,o23x1545,o23x6259,o23x1530,o23x1767])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0195 : Tree := (.leaf
    [o23x1738,o23x6312,o23x6136,o23x1630,o23x1776,o23x1423,o23x1767])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0196 : Tree := (.leaf
    [o23x999,o23x1872,o23x1545,o23x1776,o23x6298,o23x1530,o23x6157,o23x6299])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0197 : Tree := (.split [o23x6085, o23x1371,
   o23x1494, o23x6249, o23x1008, o23x1375, o23x1541, o23x6403, o23x1382, o23x6404, o23x1795,
   o23x6356, o23x6279, o23x1454, o23x6422, o23x6106, o23x6309] q23x7f1_part_0193 q23x7f1_part_0194
    q23x7f1_part_0195 q23x7f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0198 : Tree := (.leaf [o23x1375, o23x1795, o23x1545,
    o23x6356, o23x6422, o23x1631])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0199 : Tree := (.leaf
    [o23x6249,o23x1578,o23x1440,o23x1545,o23x6368,o23x6437])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0200 : Tree := (.leaf
    [o23x1630,o23x1795,o23x6368,o23x6422,o23x1631,o23x6309])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0201 : Tree := (.leaf
    [o23x1375,o23x6305,o23x1795,o23x1545,o23x6353,o23x6356,o23x1631])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0202 : Tree := (.split [o23x6319, o23x1494, o23x6425,
    o23x1555, o23x6343, o23x6320, o23x1541, o23x6384,
   o23x1510, o23x6329, o23x1530, o23x1551, o23x6299, o23x1454, o23x1767, o23x6411, o23x6426]
    q23x7f1_part_0198 q23x7f1_part_0199 q23x7f1_part_0200 q23x7f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0203 : Tree := (.leaf [o23x6085, o23x1371, o23x1738,
    o23x6249, o23x1375, o23x6312, o23x6136, o23x1382,
   o23x1551, o23x6279, o23x1454, o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0204 : Tree := (.leaf
    [o23x6319,o23x6425,o23x6320,o23x1644,o23x6413,o23x1551,o23x1454,o23x6426])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0205 : Tree := (.leaf [o23x6319, o23x1371, o23x1738,
    o23x1578, o23x6136, o23x6438, o23x6409, o23x6413,
   o23x1551, o23x6279, o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0206 : Tree := (.leaf
    [o23x6319,o23x1371,o23x1738,o23x6249,o23x1375,o23x6356,o23x1551,o23x1454,o23x6426])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0207 : Tree := (.split [o23x1494, o23x1008, o23x6343,
    o23x6382, o23x6403, o23x1659, o23x6384, o23x1630,
   o23x1795, o23x1562, o23x6349, o23x1530, o23x1767, o23x6422, o23x6411, o23x1631, o23x6309]
    q23x7f1_part_0203 q23x7f1_part_0204 q23x7f1_part_0205 q23x7f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0208 : Tree := (.leaf [o23x6085, o23x1646, o23x1795,
   o23x1423, o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0209 : Tree := (.leaf
    [o23x6319,o23x1795,o23x1551,o23x1767,o23x6411])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0210 : Tree := (.leaf
    [o23x6319,o23x1795,o23x1551,o23x1767,o23x6411])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0211 : Tree := (.leaf
    [o23x1364,o23x6441,o23x1423,o23x6294,o23x1767,o23x1681])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0212 : Tree := (.split [o23x1371, o23x6249, o23x1375,
    o23x6320, o23x1668, o23x6439, o23x1541, o23x6305,
   o23x1382, o23x1510, o23x6324, o23x1545, o23x6259, o23x6298, o23x6440, o23x1530, o23x6356,
   o23x6314, o23x6299, o23x1454, o23x6426, o23x6300] q23x7f1_part_0208 q23x7f1_part_0209
    q23x7f1_part_0210 q23x7f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0213 : Tree := (.split [o23x6245, o23x1433, o23x6296,
    o23x6287, o23x1471, o23x1442, o23x6430, o23x1411,
   o23x6322, o23x1507, o23x1445, o23x6303, o23x1475, o23x1542, o23x6345, o23x1517, o23x1383,
   o23x6348, o23x6330, o23x6261, o23x6420, o23x6350, o23x6415, o23x1697, o23x6410, o23x6267,
   o23x6435, o23x1667, o23x1687, o23x1460, o23x1461, o23x6436] q23x7f1_part_0197 q23x7f1_part_0202
    q23x7f1_part_0207 q23x7f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0214 : Tree := (.split [o23x6282, o23x6284, o23x1368,
    o23x6247, o23x6306, o23x1434, o23x1407, o23x6301,
   o23x6302, o23x6274, o23x1437, o23x1438, o23x1504, o23x6310, o23x6397, o23x1472, o23x6288,
   o23x6297, o23x6398, o23x1556, o23x6252, o23x6295, o23x1446, o23x1559, o23x6290, o23x1476,
   o23x1449, o23x6347, o23x6399, o23x1615, o23x1571, o23x1703, o23x1385, o23x1585, o23x6292,
   o23x1616, o23x6260, o23x1803, o23x6293, o23x1675, o23x1617, o23x1552, o23x6263, o23x6338,
   o23x1833, o23x6265, o23x1620, o23x1621, o23x1623, o23x6400, o23x1402, o23x1459, o23x6341,
   o23x1403] q23x7f1_part_0150 q23x7f1_part_0171 q23x7f1_part_0192 q23x7f1_part_0213)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0215 : Tree := (.leaf [o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0216 : Tree := (.leaf [o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0218 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0219 : Tree := (.split [o23x6272, o23x1113, o23x6191,
   o23x6247, o23x6121, o23x6317, o23x6457] q23x7f1_part_0215 q23x7f1_part_0216 q23x7f1_part_0217
    q23x7f1_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0220 : Tree := (.leaf [o23x6272, o23x1113, o23x6191,
    o23x6247, o23x6121, o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0221 : Tree := (.leaf [o23x1225,o23x1507,o23x1509,o23x6391])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0222 : Tree := (.leaf [o23x1113,o23x6191,o23x6247,o23x6121])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0223 : Tree := (.leaf [o23x6272,o23x999,o23x6121,o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0224 : Tree := (.split [o23x1690, o23x1691, o23x1433,
    o23x6307, o23x6287, o23x1668, o23x6458, o23x1351,
   o23x1510, o23x1542, o23x6459, o23x6328, o23x1828, o23x1530, o23x6354, o23x6457, o23x1696,
   o23x1697, o23x6460] q23x7f1_part_0220 q23x7f1_part_0221 q23x7f1_part_0222 q23x7f1_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0225 : Tree := (.leaf [o23x6317,o23x6264])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0226 : Tree := (.leaf [o23x6290,o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0227 : Tree := (.leaf [o23x6284,o23x6290])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0228 : Tree := (.leaf [o23x6317,o23x1530])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0229 : Tree := (.split
    [o23x6272,o23x1113,o23x6191,o23x6247,o23x6121,o23x6328] q23x7f1_part_0225 q23x7f1_part_0226
    q23x7f1_part_0227 q23x7f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0230 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0231 : Tree := (.leaf [o23x6190])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0232 : Tree := (.leaf [o23x1113])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0233 : Tree := (.leaf [o23x6190])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0234 : Tree := (.split [o23x6272, o23x6191, o23x6362,
    o23x6121, o23x1225, o23x6458, o23x1651, o23x6459,
   o23x1828, o23x6317, o23x1530, o23x6315] q23x7f1_part_0230 q23x7f1_part_0231 q23x7f1_part_0232
    q23x7f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0235 : Tree := (.split [o23x6245, o23x1492,
   o23x6155, o23x6246, o23x6180, o23x1371, o23x1326, o23x6248, o23x1658, o23x6250, o23x1682,
   o23x1463, o23x1375, o23x6276, o23x6445, o23x6252, o23x1684, o23x6446, o23x6447, o23x1449,
   o23x1335, o23x1685, o23x6257, o23x6259, o23x6448, o23x6292, o23x6449, o23x6261, o23x6450,
   o23x1423, o23x6311, o23x6157, o23x6451, o23x6452, o23x6238, o23x6453, o23x1454, o23x1398,
   o23x6454, o23x1689, o23x6455, o23x1402, o23x6456] q23x7f1_part_0219 q23x7f1_part_0224
    q23x7f1_part_0229 q23x7f1_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0236 : Tree := (.leaf [o23x6287,
   o23x1225, o23x6391, o23x1340])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0237 : Tree := (.leaf [o23x6287,o23x6236,o23x1177,o23x6391])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0238 : Tree := (.leaf [o23x6287,o23x6322])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0239 : Tree := (.leaf [o23x6357,o23x6236,o23x1177,o23x6391])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0240 : Tree := (.split [o23x6155,
   o23x1433, o23x6250, o23x1509, o23x6449, o23x6451, o23x1696, o23x6350] q23x7f1_part_0236
    q23x7f1_part_0237 q23x7f1_part_0238 q23x7f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0241 : Tree := (.leaf [o23x1115, o23x1852, o23x6451,
    o23x6350])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0242 : Tree := (.leaf [o23x6179,o23x1115])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0243 : Tree := (.leaf [o23x6287,o23x6451,o23x6350])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0244 : Tree := (.leaf [o23x1115,o23x1852,o23x6451])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0245 : Tree := (.split [o23x6357, o23x1433, o23x6236,
    o23x6322, o23x1509, o23x1177, o23x6391, o23x6241,
   o23x1602, o23x1363] q23x7f1_part_0241 q23x7f1_part_0242 q23x7f1_part_0243 q23x7f1_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0246 : Tree := (.leaf [o23x6155, o23x6274, o23x6449])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0247 : Tree := (.leaf [o23x6274,o23x6236,o23x1475])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0248 : Tree := (.leaf [o23x6274,o23x1475,o23x6449])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0249 : Tree := (.leaf [o23x6155,o23x6236,o23x6391,o23x6449])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0250 : Tree := (.split [o23x6357, o23x1433, o23x6287,
    o23x6322, o23x1509, o23x1602, o23x6451, o23x1696,
   o23x6350] q23x7f1_part_0246 q23x7f1_part_0247 q23x7f1_part_0248 q23x7f1_part_0249)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0251 : Tree := (.leaf [o23x6350])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0252 : Tree := (.leaf [o23x6462])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0253 : Tree := (.leaf [o23x6350])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0254 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0255 : Tree := (.split [o23x6357, o23x6155, o23x1433,
    o23x6236, o23x6322, o23x1685, o23x1852, o23x1177,
   o23x6391, o23x6241, o23x6449, o23x6451, o23x1696] q23x7f1_part_0251 q23x7f1_part_0252
    q23x7f1_part_0253 q23x7f1_part_0254)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0256 : Tree := (.split [o23x1191, o23x6245, o23x6180,
    o23x6390, o23x6248, o23x6358, o23x1608, o23x6307,
   o23x1658, o23x6394, o23x6321, o23x1507, o23x6304, o23x1572, o23x1609, o23x1351, o23x6461,
   o23x6290, o23x1651, o23x1510, o23x1542, o23x6446, o23x6361, o23x1514, o23x1599, o23x6328,
   o23x1584, o23x6292, o23x1828, o23x1550, o23x1529, o23x6332, o23x1530, o23x6354, o23x1606,
   o23x6368, o23x6311, o23x6336, o23x6337, o23x6338, o23x1483, o23x6238] q23x7f1_part_0240
    q23x7f1_part_0245 q23x7f1_part_0250 q23x7f1_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0257 : Tree := (.leaf [o23x6191, o23x1492, o23x1403])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0258 : Tree := (.leaf [o23x6307,o23x6288,o23x6360,o23x6447])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0259 : Tree := (.leaf [o23x6307,o23x6447,o23x1403,o23x1712])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0260 : Tree := (.leaf [o23x6307,o23x6447,o23x6457])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0261 : Tree := (.split [o23x1113, o23x6284, o23x6155,
    o23x6246, o23x6180,
   o23x1326, o23x1682, o23x1375, o23x1442, o23x6121, o23x6276, o23x1411, o23x6445, o23x1382,
   o23x1684, o23x1335, o23x1384, o23x6261, o23x6293, o23x6354, o23x6267, o23x6341] q23x7f1_part_0257
    q23x7f1_part_0258 q23x7f1_part_0259 q23x7f1_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0262 : Tree := (.leaf [o23x6155, o23x1682, o23x1335])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0263 : Tree := (.leaf [o23x6390,o23x1608,o23x6368])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0264 : Tree := (.leaf [o23x6390,o23x6349])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0265 : Tree := (.leaf [o23x6155,o23x6390,o23x1335])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0266 : Tree := (.split [o23x1191, o23x6284, o23x6358,
    o23x6307, o23x1442, o23x1564, o23x1684, o23x6361,
   o23x6293, o23x1550, o23x1365, o23x6238] q23x7f1_part_0262 q23x7f1_part_0263 q23x7f1_part_0264
    q23x7f1_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0267 : Tree := (.leaf [o23x1113, o23x6155, o23x1682,
    o23x1556, o23x1585])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0268 : Tree := (.leaf [o23x1191,o23x6360,o23x6349])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0269 : Tree := (.leaf
    [o23x1472,o23x1556,o23x1616,o23x6260,o23x6463,o23x6340,o23x6464])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0270 : Tree := (.leaf
    [o23x6155,o23x1682,o23x6445,o23x6461,o23x1684,o23x1335,o23x6457,o23x6453])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0271 : Tree := (.split [o23x6284, o23x6246, o23x6247,
    o23x6307, o23x6274, o23x1375, o23x1442, o23x1376,
   o23x6276, o23x1411, o23x6320, o23x6288, o23x1559, o23x1382, o23x1384, o23x1385, o23x6261,
   o23x6293, o23x1550, o23x6354, o23x1423, o23x1365, o23x6265, o23x1623, o23x1689, o23x1459,
   o23x6341] q23x7f1_part_0267 q23x7f1_part_0268 q23x7f1_part_0269 q23x7f1_part_0270)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0272 : Tree := (.leaf [o23x1113, o23x6284, o23x1492,
    o23x1690, o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0273 : Tree := (.leaf [o23x1191,o23x6390,o23x6322])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0274 : Tree := (.leaf
    [o23x1113,o23x6284,o23x1442,o23x6276,o23x6288,o23x6261,o23x6341])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0275 : Tree := (.leaf [o23x1492,o23x1690,o23x1691])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0276 : Tree := (.split [o23x6155, o23x6246, o23x6180,
    o23x1326, o23x6307, o23x1682, o23x6445, o23x6321,
   o23x1684, o23x6360, o23x6447, o23x1335, o23x1685, o23x6459, o23x6448, o23x1550, o23x6354,
   o23x6457, o23x6238, o23x6453, o23x6339, o23x1702, o23x6267, o23x1920, o23x1689, o23x1402]
    q23x7f1_part_0272 q23x7f1_part_0273 q23x7f1_part_0274 q23x7f1_part_0275)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0277 : Tree := (.split [o23x6245, o23x1368, o23x1433,
    o23x1371, o23x6248, o23x6250, o23x6287, o23x1668,
   o23x1507, o23x6252, o23x1509, o23x6304, o23x1351, o23x6305, o23x6290, o23x1510, o23x1542,
   o23x1514, o23x6326, o23x6328, o23x6330, o23x6292, o23x6449, o23x1828, o23x1529, o23x6332,
   o23x1530, o23x6311, o23x6337, o23x6338, o23x1696, o23x6350, o23x1697, o23x6299, o23x1454,
   o23x6268, o23x1687, o23x6456] q23x7f1_part_0261 q23x7f1_part_0266 q23x7f1_part_0271
    q23x7f1_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0278 : Tree := (.leaf [o23x6209, o23x6272, o23x6246,
    o23x6362,
   o23x6121])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0279 : Tree := (.leaf
    [o23x6209,o23x6165,o23x6245,o23x6390,o23x1668])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0280 : Tree := (.leaf [o23x6209,o23x6272,o23x6245,o23x1697])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0281 : Tree := (.leaf [o23x6209,o23x6272,o23x6165,o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0282 : Tree := (.split [o23x1492, o23x6248, o23x6358,
    o23x6249, o23x6225, o23x1463, o23x1375, o23x6184,
   o23x6458, o23x1449, o23x1716, o23x6292, o23x6317, o23x6450, o23x6315, o23x6462, o23x1849,
   o23x6339, o23x6465, o23x6455, o23x6456] q23x7f1_part_0278 q23x7f1_part_0279 q23x7f1_part_0280
    q23x7f1_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0283 : Tree := (.leaf [o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0284 : Tree := (.leaf [o23x1507,o23x1852,o23x1529,o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0285 : Tree := (.leaf [o23x1507,o23x1529])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0286 : Tree := (.leaf [o23x1463,o23x1852,o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0287 : Tree := (.split
    [o23x6209,o23x1191,o23x6165,o23x6245,o23x6390,o23x6248] q23x7f1_part_0283 q23x7f1_part_0284
    q23x7f1_part_0285 q23x7f1_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0288 : Tree := (.leaf [o23x1492, o23x1433, o23x1463,
    o23x6276, o23x1449, o23x1716, o23x6315, o23x6462, o23x1849])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0289 : Tree := (.leaf [o23x1191, o23x6165, o23x6390,
    o23x6425, o23x1608, o23x1507, o23x6290, o23x1177,
   o23x1529, o23x1696])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0290 : Tree := (.leaf [o23x1433, o23x6390, o23x1463,
    o23x1507, o23x1572, o23x6290, o23x1514, o23x1529,
   o23x1552, o23x1696, o23x6267])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0291 : Tree := (.leaf
    [o23x6209,o23x6165,o23x6390,o23x1463,o23x1572,o23x6462,o23x1849])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0292 : Tree := (.split [o23x6245, o23x6248, o23x6225,
    o23x1375, o23x1668, o23x6184, o23x1609, o23x6458,
   o23x1351, o23x6328, o23x6292, o23x6450, o23x6350, o23x6339, o23x6455, o23x6456] q23x7f1_part_0288
    q23x7f1_part_0289 q23x7f1_part_0290 q23x7f1_part_0291)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0293 : Tree := (.leaf [o23x1375, o23x1810,
   o23x6456])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0294 : Tree := (.leaf [o23x1191,o23x1852,o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0295 : Tree := (.leaf [o23x1375,o23x6456])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0296 : Tree := (.leaf [o23x1375,o23x1810,o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0297 : Tree := (.split [o23x6209, o23x6165, o23x6245,
    o23x6390, o23x6225, o23x1463, o23x1668, o23x6184,
   o23x1572, o23x1609, o23x1175, o23x6450, o23x6315, o23x1849] q23x7f1_part_0293 q23x7f1_part_0294
    q23x7f1_part_0295 q23x7f1_part_0296)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0298 : Tree := (.split [o23x1690, o23x1691, o23x6155,
    o23x6180, o23x1326, o23x6307, o23x1658, o23x6250,
   o23x6394, o23x1682, o23x1225, o23x6445, o23x1868, o23x6304, o23x6305, o23x1651, o23x1684,
   o23x6360, o23x1510, o23x6446, o23x6447, o23x1335, o23x1685, o23x6459, o23x1703, o23x6391,
   o23x1340, o23x1584, o23x6448, o23x6449, o23x1828, o23x1550, o23x1530, o23x6354, o23x6311,
   o23x6451, o23x1714, o23x6452, o23x1482, o23x6238, o23x6190, o23x6460, o23x6454, o23x1689]
    q23x7f1_part_0282 q23x7f1_part_0287 q23x7f1_part_0292 q23x7f1_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0299 : Tree := (.split [o23x1431, o23x1369, o23x1364,
    o23x6442, o23x6301, o23x6286, o23x1469, o23x6240,
   o23x1504, o23x1440, o23x6397, o23x1626, o23x6441, o23x1671, o23x6393, o23x1379, o23x6253,
   o23x6295, o23x1541, o23x1446, o23x6344, o23x1561, o23x6443, o23x1870, o23x6208, o23x1517,
   o23x6444, o23x1489, o23x6327, o23x1390, o23x1479, o23x6353, o23x6262, o23x1675, o23x6298,
   o23x6294, o23x1534, o23x1677, o23x6426, o23x6300, o23x1681] q23x7f1_part_0235 q23x7f1_part_0256
    q23x7f1_part_0277 q23x7f1_part_0298)
/-- Generated certificate helper. -/
noncomputable def q23x7f1_part_0300 : Tree := (.split [] q23x7f1_part_0060 q23x7f1_part_0129
    q23x7f1_part_0214 q23x7f1_part_0299)

/-- Generated certificate tree. -/
noncomputable def q23x7f1 : Tree := q23x7f1_part_0300
theorem okq23x7f1 : (covered 23 dirs23 (3, 3, 5) (-1, 0, 0) (0, 1, 1) q23x7f1 |||
  (sunMask% [
      "1z102/1z40/4z134/10cz11/30000002001z77/4c4z38/1000000000400002z115/4z18/840000",
      "001000000008z18/1008z10/4z21/1z115/4z185/80000000001bz11/3040c00000208018z109/",
      "1000az11/a0000000014z15/2z30/2z10/400108z19/4z84/19z40/4804z36/1z12/2z24/8z18/",
      "94z10/1z12/804z16/5000008z123/1z32/9z35/1000000041z90/20004z25/2000000014z157/",
      "2z36/b20088000024008z37/88z11/100000004z133/2z12/4z262/20040000000068z360/1z16",
      "7/3z36/2z11/14z54/2z43/14z20/4z198/501400000000010000001840000002z24/401z33/8z",
      "10/1008z126/108z29/5z23/24z10/1008z132/811428000000000cz27/4000400000000020140",
      "2z273/8z47/cz230/80000000008z30/20000004z371/800008000000000cz24/8004z163/148z",
      "22/9000000020008000002z88/840000140008z19/9001000000020000014z15/4202000000100",
      "008z19/8z33/4402z144/14z23/800000006z36/4z342/194800c200002400c000000000800100",
      "000002z25/2z138/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
