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


/-- Subdivision tree `q23x7f4` for the tripleq23x7face4 case. -/
noncomputable def q23x7f4Part0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0001 : Tree := (.leaf [o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0002 : Tree := (.leaf [o23x6155])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0003 : Tree := (.leaf [o23x6484])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0004 : Tree := (.leaf [o23x6155])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0005 : Tree := (.split
    [o23x6180,o23x1375,o23x1059,o23x6564,o23x6107] q23x7f4Part0001 q23x7f4Part0002
    q23x7f4Part0003 q23x7f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0007 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0008 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0009 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0010 : Tree := (.split [o23x6246,o23x1375,o23x6484,o23x1637]
    q23x7f4Part0006 q23x7f4Part0007 q23x7f4Part0008 q23x7f4Part0009)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0011 : Tree := (.leaf [o23x1059])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0012 : Tree := (.leaf [o23x6280,o23x6564])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0013 : Tree := (.leaf [o23x6280,o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0014 : Tree := (.leaf [o23x6280,o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0015 : Tree := (.split [o23x6180,o23x1375,o23x6484,o23x1807]
    q23x7f4Part0011 q23x7f4Part0012 q23x7f4Part0013 q23x7f4Part0014)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0016 : Tree := (.split [o23x993, o23x996, o23x999, o23x1732,
    o23x1002, o23x960, o23x1006, o23x6089, o23x963, o23x6121, o23x6063, o23x1174, o23x6092,
    o23x6114, o23x970, o23x6099, o23x1105, o23x6100, o23x6068, o23x1025, o23x6070, o23x6071,
    o23x6079, o23x6153, o23x6108, o23x1067] q23x7f4Part0000 q23x7f4Part0005 q23x7f4Part0010
    q23x7f4Part0015)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0021 : Tree := (.split [o23x6060, o23x996, o23x6121,
    o23x1174, o23x6065, o23x1353, o23x6108] q23x7f4Part0017 q23x7f4Part0018 q23x7f4Part0019
    q23x7f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0026 : Tree := (.split
    [o23x993,o23x1119,o23x1077,o23x963,o23x1174,o23x6529] q23x7f4Part0022 q23x7f4Part0023
    q23x7f4Part0024 q23x7f4Part0025)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0027 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0030 : Tree := (.leaf [o23x1669])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0031 : Tree := (.split
    [o23x993,o23x6280,o23x996,o23x960,o23x1174,o23x6065] q23x7f4Part0027 q23x7f4Part0028
    q23x7f4Part0029 q23x7f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0032 : Tree := (.leaf [o23x993,
   o23x996, o23x1077])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0033 : Tree := (.leaf [o23x993,o23x1077,o23x963])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0034 : Tree := (.leaf [o23x993,o23x996,o23x999,o23x1872])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0035 : Tree := (.leaf [o23x996,o23x1077,o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0036 : Tree := (.split [o23x1119, o23x6143, o23x1375,
    o23x6121, o23x1049, o23x1757, o23x1864] q23x7f4Part0032 q23x7f4Part0033 q23x7f4Part0034
    q23x7f4Part0035)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0037 : Tree := (.split [o23x6155, o23x6180, o23x1719,
    o23x1002, o23x1006, o23x1319, o23x6062, o23x6206,
   o23x1014, o23x6063, o23x6183, o23x6114, o23x1116, o23x6095, o23x1105, o23x6100, o23x1059,
   o23x6115, o23x6068, o23x1025, o23x979, o23x6071, o23x6073, o23x6564, o23x981, o23x1343,
   o23x6152, o23x6078, o23x6079, o23x1064, o23x1315, o23x6153, o23x6107, o23x1067] q23x7f4Part0021
    q23x7f4Part0026 q23x7f4Part0031 q23x7f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0038 : Tree := (.leaf [o23x6272, o23x6246, o23x1723])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0040 : Tree := (.leaf [o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0041 : Tree := (.leaf [o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0042 : Tree := (.leaf [o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0043 : Tree := (.split
    [o23x6180,o23x1006,o23x6114,o23x1807,o23x6100] q23x7f4Part0039 q23x7f4Part0040
    q23x7f4Part0041 q23x7f4Part0042)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0044 : Tree := (.leaf [o23x6272,o23x1405,o23x1319])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0045 : Tree := (.leaf
    [o23x1405,o23x6180,o23x1006,o23x1319,o23x6114,o23x1857])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0046 : Tree := (.split [o23x993, o23x1492, o23x6280, o23x996,
    o23x999, o23x1732, o23x6089, o23x6441, o23x6484,
   o23x1445, o23x6469, o23x6099, o23x1105, o23x1451, o23x1025, o23x6314, o23x6229, o23x6108,
   o23x1067] q23x7f4Part0038 q23x7f4Part0043 q23x7f4Part0044 q23x7f4Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0047 : Tree := (.leaf [o23x1174, o23x1451, o23x6564])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0048 : Tree := (.leaf [o23x1319,o23x1174,o23x6564])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0049 : Tree := (.leaf [o23x1492,o23x1405])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0050 : Tree := (.leaf [o23x1492,o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0051 : Tree := (.split [o23x993, o23x6206, o23x6099,
    o23x1105,
   o23x6068, o23x6071, o23x1315, o23x1067] q23x7f4Part0047 q23x7f4Part0048 q23x7f4Part0049
    q23x7f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0052 : Tree := (.leaf [o23x993, o23x1174])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0053 : Tree := (.leaf [o23x6143,o23x1463,o23x6063,o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0054 : Tree := (.leaf [o23x6063,o23x6281])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0055 : Tree := (.leaf [o23x1463,o23x6281,o23x6315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0056 : Tree := (.split [o23x1002, o23x1319, o23x6206,
    o23x6183, o23x6235, o23x1105, o23x6239, o23x6071,
   o23x6564, o23x981, o23x1315] q23x7f4Part0052 q23x7f4Part0053 q23x7f4Part0054
    q23x7f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0057 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0058 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0059 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0060 : Tree := (.leaf [o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0061 : Tree := (.split
    [o23x1492,o23x1405,o23x6281,o23x1451,o23x6263] q23x7f4Part0057 q23x7f4Part0058
    q23x7f4Part0059 q23x7f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0062 : Tree := (.leaf
    [o23x6272,o23x1492,o23x1463,o23x6281,o23x1105,o23x6561,o23x6315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0063 : Tree := (.split [o23x6280, o23x996, o23x6155,
    o23x1732, o23x6180, o23x6197, o23x1006, o23x1079,
   o23x1375, o23x6441, o23x1332, o23x6312, o23x6114, o23x6469, o23x1807, o23x1669, o23x1855,
   o23x1424, o23x1857, o23x6153, o23x6108] q23x7f4Part0051 q23x7f4Part0056 q23x7f4Part0061
    q23x7f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0064 : Tree := (.split [o23x1113, o23x6191, o23x1100,
    o23x6085, o23x6118, o23x958, o23x6086,
    o23x1326, o23x6154, o23x1246, o23x6087, o23x1007, o23x1682, o23x1041, o23x1409, o23x1762,
    o23x1010, o23x1842, o23x1110, o23x6182, o23x1491, o23x6091, o23x966, o23x6096, o23x1054,
    o23x6097, o23x6195, o23x1821, o23x6098, o23x1722, o23x6067, o23x1023, o23x1304, o23x6102,
    o23x1845, o23x6150, o23x1216, o23x6076, o23x6450, o23x1847, o23x6193, o23x1849, o23x6196,
    o23x6105, o23x1270, o23x1327, o23x1867] q23x7f4Part0016 q23x7f4Part0037 q23x7f4Part0046
    q23x7f4Part0063)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0065 : Tree := (.leaf [o23x6085])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0066 : Tree := (.leaf [o23x1307])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0067 : Tree := (.leaf [o23x6085])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0068 : Tree := (.leaf [o23x1375,o23x6239])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0069 : Tree := (.split [o23x6179, o23x6192, o23x956,
   o23x1762, o23x1048, o23x6063, o23x1757, o23x979, o23x6076, o23x6193, o23x6194, o23x6126,
   o23x6176, o23x6084, o23x1272] q23x7f4Part0065 q23x7f4Part0066 q23x7f4Part0067
    q23x7f4Part0068)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0070 : Tree := (.leaf [o23x956, o23x1081, o23x6193,
    o23x6200])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0071 : Tree := (.leaf
    [o23x956,o23x6240,o23x1345,o23x6113,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0072 : Tree := (.leaf [o23x6244,o23x6076,o23x6193])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0073 : Tree := (.leaf [o23x6240,o23x1345,o23x6113,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0074 : Tree := (.split [o23x6179, o23x6192, o23x1040,
    o23x1463, o23x6236, o23x1868, o23x1048, o23x1332,
   o23x6239, o23x1335, o23x6526, o23x6381, o23x6174, o23x6194, o23x6126, o23x6176, o23x6084,
   o23x1747] q23x7f4Part0070 q23x7f4Part0071 q23x7f4Part0072 q23x7f4Part0073)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0075 : Tree := (.leaf [o23x6085])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0076 : Tree := (.leaf [o23x6179,o23x1869])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0077 : Tree := (.leaf [o23x6085])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0078 : Tree := (.leaf [o23x6088,o23x1869])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0079 : Tree := (.split [o23x6192, o23x6118, o23x1608,
    o23x1409, o23x1463, o23x1762, o23x1375, o23x1110,
   o23x6121, o23x6236, o23x6239, o23x6244, o23x1845, o23x979, o23x6076] q23x7f4Part0075
    q23x7f4Part0076 q23x7f4Part0077 q23x7f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0080 : Tree := (.leaf [o23x6121, o23x1048, o23x1845,
    o23x6193])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0081 : Tree := (.leaf
    [o23x1048,o23x1081,o23x6238,o23x6147,o23x1272])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0082 : Tree := (.leaf [o23x6118,o23x1375,o23x1110,o23x6121])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0083 : Tree := (.leaf [o23x6358,o23x6121,o23x6238])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0084 : Tree := (.split [o23x6179, o23x6192, o23x1608,
    o23x6240, o23x1463, o23x6236, o23x1332, o23x6239,
   o23x6244, o23x979, o23x6241, o23x6076, o23x6381, o23x1810, o23x6194, o23x6176, o23x1869,
   o23x1747] q23x7f4Part0080 q23x7f4Part0081 q23x7f4Part0082 q23x7f4Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0085 : Tree := (.split [o23x1113, o23x6191, o23x958,
    o23x1719, o23x6086, o23x6143, o23x1077, o23x1006, o23x1682,
   o23x1041, o23x6062, o23x1079, o23x963, o23x6182, o23x6183, o23x1049, o23x6091, o23x6114,
   o23x6195, o23x6098, o23x1105, o23x1722, o23x1023, o23x6068, o23x1304, o23x1195, o23x6071,
   o23x6150, o23x6152, o23x6188, o23x6196, o23x6529, o23x1270, o23x1327, o23x1867, o23x1064,
   o23x1315, o23x6158, o23x990, o23x6565, o23x992] q23x7f4Part0069 q23x7f4Part0074
    q23x7f4Part0079 q23x7f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0086 : Tree := (.leaf [o23x956,
   o23x6098, o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0087 : Tree := (.leaf [o23x956,o23x1608,o23x6244,o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0088 : Tree := (.leaf [o23x1608,o23x1682,o23x6098,o23x6126])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0089 : Tree := (.leaf [o23x1608,o23x6244])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0090 : Tree := (.split [o23x1113, o23x1364, o23x1040,
    o23x6182, o23x1048, o23x1212, o23x1160, o23x6169,
   o23x1304, o23x978, o23x6174, o23x1908, o23x6113, o23x6158, o23x6084] q23x7f4Part0086
    q23x7f4Part0087 q23x7f4Part0088 q23x7f4Part0089)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0091 : Tree := (.leaf [o23x1113, o23x956, o23x6182, o23x1304,
    o23x6174,
   o23x6126, o23x1908])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0092 : Tree := (.leaf
    [o23x6210,o23x6243,o23x1304,o23x978,o23x6242,o23x6228,o23x1908])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0093 : Tree := (.leaf
    [o23x1113,o23x1040,o23x978,o23x6242,o23x1908,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0094 : Tree := (.leaf
    [o23x1113,o23x6375,o23x6242,o23x1141,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0095 : Tree := (.split [o23x1364, o23x1608, o23x1044,
    o23x1048, o23x1351, o23x1212, o23x1160, o23x6169,
   o23x6244, o23x6113, o23x1315] q23x7f4Part0091 q23x7f4Part0092 q23x7f4Part0093
    q23x7f4Part0094)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0096 : Tree := (.leaf [o23x1682, o23x6182, o23x1048,
    o23x1160, o23x1304, o23x6174, o23x1908,
   o23x1327, o23x6158])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0097 : Tree := (.leaf
    [o23x6182,o23x1160,o23x1304,o23x6113,o23x6084])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0098 : Tree := (.leaf
    [o23x1682,o23x6182,o23x1716,o23x1327,o23x6158])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0099 : Tree := (.leaf [o23x6209,o23x1716,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0100 : Tree := (.split [o23x1113, o23x1364, o23x1608,
    o23x6249, o23x1044, o23x1212, o23x6169, o23x6244,
   o23x1315] q23x7f4Part0096 q23x7f4Part0097 q23x7f4Part0098 q23x7f4Part0099)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0101 : Tree := (.leaf [o23x6169, o23x6228, o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0102 : Tree := (.leaf
    [o23x6209,o23x6225,o23x6169,o23x1716,o23x6228,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0103 : Tree := (.leaf [o23x6209,o23x6169,o23x1716,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0104 : Tree := (.leaf [o23x6209,o23x6225,o23x1716,o23x6228])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0105 : Tree := (.split [o23x1113, o23x1364, o23x1608,
    o23x6249, o23x1044, o23x1212, o23x6244, o23x6375,
   o23x6242, o23x1141, o23x6342] q23x7f4Part0101 q23x7f4Part0102 q23x7f4Part0103
    q23x7f4Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0106 : Tree := (.split [o23x6165, o23x6179, o23x1092,
    o23x6192, o23x6197, o23x6143, o23x1077, o23x6181,
   o23x6240, o23x1041, o23x6062, o23x1079, o23x963, o23x1463, o23x6236, o23x6211, o23x1868,
   o23x6183, o23x1049, o23x1332, o23x1357, o23x1081, o23x1345, o23x6114, o23x1122, o23x1346,
   o23x6141, o23x1105, o23x1870, o23x6239, o23x6208, o23x1335, o23x1722, o23x1023, o23x6068,
   o23x6069, o23x6526, o23x1177, o23x6241, o23x6381, o23x1810, o23x6189, o23x6238, o23x6529,
   o23x6176, o23x6203, o23x6129, o23x1064, o23x6147, o23x1090, o23x990, o23x992, o23x1747]
    q23x7f4Part0090 q23x7f4Part0095 q23x7f4Part0100 q23x7f4Part0105)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0107 : Tree := (.leaf [o23x6192, o23x6085, o23x1195,
    o23x6071])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0108 : Tree := (.leaf [o23x6192,o23x1541,o23x6071])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0109 : Tree := (.leaf [o23x6085,o23x1077,o23x1409,o23x1541])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0110 : Tree := (.leaf [o23x6192,o23x6312,o23x1541])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0111 : Tree := (.split [o23x6118, o23x1732, o23x6086,
    o23x6143, o23x1375, o23x1110,
   o23x6182, o23x6236, o23x1023, o23x1304, o23x6392, o23x6450, o23x1847, o23x6193, o23x1270,
   o23x6158] q23x7f4Part0107 q23x7f4Part0108 q23x7f4Part0109 q23x7f4Part0110)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0112 : Tree := (.leaf [o23x6118,
   o23x6088, o23x1110, o23x6188])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0113 : Tree := (.leaf
    [o23x6179,o23x1345,o23x6068,o23x1304,o23x1064,o23x1747])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0114 : Tree := (.leaf [o23x6118,o23x6088,o23x6480,o23x6188])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0115 : Tree := (.leaf [o23x6209,o23x1345,o23x6266,o23x6342])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0116 : Tree := (.split [o23x6192, o23x6086, o23x6143,
    o23x6249, o23x6182, o23x1049, o23x1541, o23x6098,
   o23x1876, o23x6071, o23x6392, o23x6381, o23x1315, o23x6158, o23x990] q23x7f4Part0112
    q23x7f4Part0113 q23x7f4Part0114 q23x7f4Part0115)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0117 : Tree := (.leaf [o23x1409,
   o23x6561, o23x1270])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0118 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0119 : Tree := (.leaf [o23x1492,o23x1409,o23x6561,o23x1270])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0120 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0121 : Tree := (.split [o23x6272, o23x1732, o23x6249,
    o23x6087, o23x6182, o23x1225, o23x6312, o23x1495,
   o23x966, o23x1545, o23x6392, o23x1847, o23x6567, o23x6193, o23x6480] q23x7f4Part0117
    q23x7f4Part0118 q23x7f4Part0119 q23x7f4Part0120)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0122 : Tree := (.leaf [o23x6182,o23x1423])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0123 : Tree := (.leaf [o23x6182])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0124 : Tree := (.leaf [o23x6182,o23x1423])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0126 : Tree := (.split
    [o23x6209,o23x6272,o23x6249,o23x1495,o23x1876,o23x6472] q23x7f4Part0122 q23x7f4Part0123
    q23x7f4Part0124 q23x7f4Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0127 : Tree := (.split [o23x1113, o23x6191, o23x996, o23x958,
    o23x6197, o23x6358, o23x1608, o23x1006, o23x1682,
   o23x1041, o23x1079, o23x1463, o23x6121, o23x1491, o23x6183, o23x1332, o23x1872, o23x6091,
   o23x6114, o23x6195, o23x6281, o23x1105, o23x6239, o23x1722, o23x1716, o23x6244, o23x1845,
   o23x6241, o23x1340, o23x6076, o23x6152, o23x6566, o23x1810, o23x6315, o23x1869, o23x1867,
   o23x6270, o23x991] q23x7f4Part0111 q23x7f4Part0116 q23x7f4Part0121 q23x7f4Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0128 : Tree := (.leaf [o23x996, o23x1077, o23x6182, o23x6169,
    o23x1327, o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0129 : Tree := (.leaf [o23x6068,o23x1141,o23x6176,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0130 : Tree := (.leaf
    [o23x6191,o23x996,o23x6098,o23x1327,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0131 : Tree := (.leaf [o23x996,o23x1691,o23x6098])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0132 : Tree := (.split [o23x1113, o23x6143,
   o23x1006, o23x1868, o23x1049, o23x1081, o23x1345, o23x6114, o23x1212, o23x6203, o23x990,
   o23x1747] q23x7f4Part0128 q23x7f4Part0129 q23x7f4Part0130 q23x7f4Part0131)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0133 : Tree := (.leaf [o23x6143, o23x6068, o23x6176,
    o23x990])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0134 : Tree := (.leaf
    [o23x6143,o23x6225,o23x6068,o23x6228,o23x6299,o23x990])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0135 : Tree := (.leaf
    [o23x996,o23x1691,o23x6098,o23x6299,o23x990])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0136 : Tree := (.leaf
    [o23x996,o23x1690,o23x1691,o23x6225,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0137 : Tree := (.split [o23x1113, o23x1868, o23x1049,
    o23x1081, o23x1345, o23x6114, o23x1212, o23x6559,
   o23x1105, o23x6203, o23x6570] q23x7f4Part0133 q23x7f4Part0134 q23x7f4Part0135
    q23x7f4Part0136)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0138 : Tree := (.leaf [o23x6191, o23x1049, o23x6114,
    o23x6203, o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0139 : Tree := (.leaf [o23x1049,o23x1081,o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0140 : Tree := (.leaf [o23x6191,o23x1690,o23x6571])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0141 : Tree := (.leaf [o23x1690,o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0142 : Tree := (.split [o23x1113, o23x996, o23x1691,
    o23x1006, o23x6445, o23x1345, o23x6098, o23x1880,
   o23x6570] q23x7f4Part0138 q23x7f4Part0139 q23x7f4Part0140 q23x7f4Part0141)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0143 : Tree := (.leaf [o23x1105])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0144 : Tree := (.leaf [o23x1815,o23x1105,o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0145 : Tree := (.leaf [o23x1105,o23x6572])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0146 : Tree := (.leaf [o23x1815,o23x6572,o23x6573])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0147 : Tree := (.split [o23x996, o23x1690, o23x1691,
    o23x6225, o23x1345, o23x1880, o23x6299, o23x6203,
   o23x6570] q23x7f4Part0143 q23x7f4Part0144 q23x7f4Part0145 q23x7f4Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0148 : Tree := (.split [o23x6209, o23x6165, o23x1369,
    o23x1364, o23x6197, o23x6358, o23x1608, o23x6249,
   o23x6062, o23x1079, o23x1463, o23x6236, o23x6211, o23x6522, o23x1351, o23x6524, o23x6281,
   o23x6568, o23x1870, o23x6239, o23x1876, o23x1716, o23x6244, o23x1545, o23x6069, o23x1129,
   o23x6171, o23x6381, o23x1810, o23x1363, o23x6189, o23x1361, o23x6462, o23x6238, o23x6529,
   o23x1869, o23x1867, o23x6270, o23x6147, o23x6569, o23x6342] q23x7f4Part0132 q23x7f4Part0137
    q23x7f4Part0142 q23x7f4Part0147)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0149 : Tree := (.split [o23x1119, o23x6155, o23x6180,
    o23x1002, o23x1326, o23x6154, o23x1319, o23x6184,
   o23x6235, o23x1175, o23x6097, o23x1807, o23x1821, o23x6447, o23x1058, o23x974, o23x6459,
   o23x1419, o23x6128, o23x1216, o23x6564, o23x1343, o23x6172, o23x1856, o23x6237, o23x6190,
   o23x1818, o23x1324, o23x6460, o23x1864, o23x6207, o23x1316, o23x1152, o23x1300] q23x7f4Part0085
    q23x7f4Part0106 q23x7f4Part0127 q23x7f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0150 : Tree := (.leaf [o23x1326, o23x1437])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0151 : Tree := (.leaf [o23x1326,o23x6076])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0154 : Tree := (.leaf [o23x6470])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0155 : Tree := (.leaf [o23x1334])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0156 : Tree := (.split [o23x1391] q23x7f4Part0152
    q23x7f4Part0153 q23x7f4Part0154 q23x7f4Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0157 : Tree := (.leaf [o23x1334,o23x1391])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0158 : Tree := (.split [o23x1113, o23x1100, o23x1259,
    o23x1405, o23x6097,
   o23x1384, o23x6102, o23x6474] q23x7f4Part0150 q23x7f4Part0151 q23x7f4Part0156
    q23x7f4Part0157)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0159 : Tree := (.leaf [o23x1113, o23x1100, o23x1259,
    o23x1405,
   o23x1041, o23x6097, o23x6102, o23x6474])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0160 : Tree := (.leaf [o23x1246])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0161 : Tree := (.leaf [o23x1002,o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0162 : Tree := (.leaf [o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0163 : Tree := (.leaf [o23x1225])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0164 : Tree := (.split [o23x1113, o23x1100, o23x1405,
    o23x6180, o23x1326, o23x6358, o23x1006, o23x1041,
   o23x6114, o23x6102, o23x1855, o23x1847, o23x6315] q23x7f4Part0160 q23x7f4Part0161
    q23x7f4Part0162 q23x7f4Part0163)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0165 : Tree := (.leaf
    [o23x1113,o23x1100,o23x1259,o23x1405,o23x1407,o23x6523,o23x1384,o23x6102])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0166 : Tree := (.leaf [o23x1407,
   o23x1041, o23x6102])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0167 : Tree := (.leaf [o23x1658,o23x1041,o23x1855])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0168 : Tree := (.leaf [o23x1431,o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0169 : Tree := (.leaf [o23x1431,o23x1371,o23x1407])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0170 : Tree := (.split [o23x1113, o23x1259, o23x1405,
    o23x6087, o23x1564, o23x6523, o23x6576] q23x7f4Part0166 q23x7f4Part0167 q23x7f4Part0168
    q23x7f4Part0169)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0171 : Tree := (.split [o23x6155, o23x958, o23x6249,
    o23x1079, o23x6182, o23x1872, o23x6091, o23x1659, o23x968,
   o23x6195, o23x6316, o23x1334, o23x1652, o23x1060, o23x6471, o23x1353, o23x6133, o23x1845,
   o23x6448, o23x1737, o23x6193, o23x1874] q23x7f4Part0159 q23x7f4Part0164 q23x7f4Part0165
    q23x7f4Part0170)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0172 : Tree := (.leaf [o23x1100])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0173 : Tree := (.leaf [o23x1100])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0174 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0175 : Tree := (.leaf [o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0176 : Tree := (.split [o23x6470,
   o23x6515] q23x7f4Part0172 q23x7f4Part0173 q23x7f4Part0174 q23x7f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0177 : Tree := (.leaf [o23x6245,o23x6286])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0178 : Tree := (.leaf [o23x6245,o23x6286])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0179 : Tree := (.leaf [o23x6245,o23x6286])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0180 : Tree := (.split [o23x1113, o23x1259, o23x6155,
    o23x1405, o23x1369, o23x1407, o23x6249, o23x1555,
   o23x6087, o23x6274, o23x1334, o23x6254, o23x1384, o23x6102, o23x1391] q23x7f4Part0176
    q23x7f4Part0177 q23x7f4Part0178 q23x7f4Part0179)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0181 : Tree := (.leaf [o23x1113, o23x6245, o23x1259,
    o23x6246, o23x1407, o23x6286, o23x6316, o23x6523,
   o23x1334, o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0182 : Tree := (.split [o23x6272, o23x6191, o23x1492,
    o23x6280, o23x996, o23x999, o23x1732, o23x1003, o23x6154,
   o23x1438, o23x1319, o23x6121, o23x1332, o23x6574, o23x6469, o23x1333, o23x1499, o23x1669,
   o23x6281, o23x1416, o23x6257, o23x6444, o23x6244, o23x6561, o23x6472, o23x1489, o23x6499,
   o23x6187, o23x1885, o23x1726, o23x1343, o23x1819, o23x1728, o23x6450, o23x6575, o23x6311,
   o23x6480, o23x6520, o23x1881] q23x7f4Part0158 q23x7f4Part0171 q23x7f4Part0180
    q23x7f4Part0181)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0183 : Tree := (.leaf [o23x1270])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0184 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0185 : Tree := (.leaf [o23x1658])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0186 : Tree := (.leaf [o23x1538])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0187 : Tree := (.split [o23x1113, o23x1119, o23x1732,
    o23x1002,
   o23x1003, o23x1041, o23x6182, o23x1491, o23x6312, o23x6193] q23x7f4Part0183 q23x7f4Part0184
    q23x7f4Part0185 q23x7f4Part0186)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0188 : Tree := (.leaf [o23x6182,o23x1423])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0190 : Tree := (.leaf [o23x1423])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0191 : Tree := (.leaf [o23x1423])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0192 : Tree := (.split [o23x6209,o23x6165,o23x6312,o23x6171]
    q23x7f4Part0188 q23x7f4Part0189 q23x7f4Part0190 q23x7f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0193 : Tree := (.leaf [o23x1100, o23x1041, o23x6276])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0194 : Tree := (.leaf [o23x1119,o23x1041])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0195 : Tree := (.leaf [o23x1431,o23x1371,o23x6276,o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0196 : Tree := (.leaf [o23x1431,o23x1371,o23x6276])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0197 : Tree := (.split [o23x1538, o23x999, o23x1369,
    o23x1732, o23x958, o23x1003, o23x6362, o23x1658, o23x1659,
   o23x1308, o23x1885, o23x6193, o23x6550] q23x7f4Part0193 q23x7f4Part0194 q23x7f4Part0195
    q23x7f4Part0196)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0198 : Tree := (.leaf [o23x6209, o23x6165, o23x6312])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0199 : Tree := (.leaf [o23x6209,o23x6165,o23x1307])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0200 : Tree := (.leaf
    [o23x1431,o23x999,o23x1732,o23x1371,o23x6362,o23x6276])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0201 : Tree := (.leaf [o23x6209,o23x1431,o23x6165])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0202 : Tree := (.split [o23x1119, o23x1538, o23x6180,
    o23x1469, o23x1903, o23x1658, o23x1423, o23x1818] q23x7f4Part0198 q23x7f4Part0199
    q23x7f4Part0200 q23x7f4Part0201)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0203 : Tree := (.split [o23x6272, o23x6191, o23x1492,
   o23x6280, o23x996, o23x6155, o23x6197, o23x1319, o23x1079, o23x6121, o23x1872, o23x6091,
   o23x968, o23x6469, o23x1669, o23x6580, o23x6281, o23x1815, o23x6257, o23x6471, o23x6581,
   o23x6519, o23x1545, o23x6561, o23x6472, o23x6582, o23x6258, o23x6313, o23x6450, o23x6480,
   o23x1361, o23x6462, o23x1811, o23x1874] q23x7f4Part0187 q23x7f4Part0192 q23x7f4Part0197
    q23x7f4Part0202)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0204 : Tree := (.leaf [o23x6272, o23x6191, o23x1345,
    o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0205 : Tree := (.leaf [o23x1345,o23x6381])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0206 : Tree := (.leaf [o23x6272,o23x6191,o23x1568])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0207 : Tree := (.leaf
    [o23x6225,o23x1464,o23x1345,o23x1815,o23x6561,o23x6472])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0208 : Tree := (.split [o23x996, o23x1364, o23x1002,
    o23x1006, o23x6062, o23x6211, o23x6522, o23x6167, o23x1876,
   o23x1129, o23x6450, o23x6237] q23x7f4Part0204 q23x7f4Part0205 q23x7f4Part0206
    q23x7f4Part0207)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0209 : Tree := (.leaf [o23x1351, o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0210 : Tree := (.leaf [o23x1351,o23x1815,o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0211 : Tree := (.leaf [o23x1446,o23x1815])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0212 : Tree := (.leaf [o23x1446,o23x1815,o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0213 : Tree := (.split [o23x996, o23x6357, o23x1364,
    o23x1002, o23x6225, o23x6211, o23x6522, o23x1345,
   o23x6167, o23x1876, o23x1129, o23x6237] q23x7f4Part0209 q23x7f4Part0210 q23x7f4Part0211
    q23x7f4Part0212)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0214 : Tree := (.leaf [o23x6272, o23x6191])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0215 : Tree := (.leaf
    [o23x1364,o23x6225,o23x1345,o23x6167,o23x1876])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0216 : Tree := (.leaf [o23x6272,o23x1431])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0217 : Tree := (.leaf [o23x1431,o23x1609])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0218 : Tree := (.split [o23x996, o23x1002, o23x6402,
    o23x1464, o23x1446, o23x1815, o23x6254, o23x6447,
   o23x1449, o23x6561, o23x1568, o23x6237, o23x6452] q23x7f4Part0214 q23x7f4Part0215
    q23x7f4Part0216 q23x7f4Part0217)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0219 : Tree := (.leaf [o23x996, o23x6062, o23x6167])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0220 : Tree := (.leaf [o23x6357,o23x6167,o23x1876])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0221 : Tree := (.leaf [o23x1431,o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0222 : Tree := (.leaf [o23x1431,o23x6529])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0223 : Tree := (.split [o23x1364, o23x6390, o23x6425,
    o23x6225, o23x1671, o23x1464, o23x6522, o23x1446,
   o23x1609, o23x1815, o23x6447, o23x1129, o23x6561] q23x7f4Part0219 q23x7f4Part0220
    q23x7f4Part0221 q23x7f4Part0222)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0224 : Tree := (.split [o23x6209, o23x1119, o23x6165,
    o23x1690, o23x1691, o23x1369, o23x6180, o23x6197,
   o23x1574, o23x1079, o23x6445, o23x1668, o23x6558, o23x6484, o23x1175, o23x1807, o23x6214,
   o23x6580, o23x6215, o23x6568, o23x1870, o23x1307, o23x6217, o23x6244, o23x1545, o23x6171,
   o23x1363, o23x6462, o23x1534, o23x1818, o23x1880, o23x6572, o23x1869, o23x6569] q23x7f4Part0208
    q23x7f4Part0213 q23x7f4Part0218 q23x7f4Part0223)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0225 : Tree := (.leaf [o23x1113, o23x1561])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0226 : Tree := (.leaf [o23x6091])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0227 : Tree := (.leaf [o23x1113,o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0228 : Tree := (.leaf [o23x1561])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0229 : Tree := (.split [o23x6280, o23x999, o23x1732,
    o23x6197, o23x1003, o23x6286, o23x6469, o23x1323, o23x6257,
   o23x6471, o23x1384] q23x7f4Part0225 q23x7f4Part0226 q23x7f4Part0227 q23x7f4Part0228)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0230 : Tree := (.leaf [o23x999, o23x1732, o23x1002,
    o23x6564])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0231 : Tree := (.leaf [o23x6209])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0232 : Tree := (.leaf [o23x999,o23x6286,o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0233 : Tree := (.leaf [o23x6209,o23x999])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0234 : Tree := (.split [o23x1349, o23x6197, o23x6091,
    o23x6469, o23x1561, o23x6257, o23x1517, o23x6462] q23x7f4Part0230 q23x7f4Part0231
    q23x7f4Part0232 q23x7f4Part0233)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0235 : Tree := (.leaf [o23x1113,o23x6245,o23x6280])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0236 : Tree := (.leaf [o23x6257, o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0237 : Tree := (.leaf [o23x1828])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0238 : Tree := (.leaf [o23x1113,o23x6245])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0239 : Tree := (.leaf [o23x1384])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0240 : Tree := (.split [o23x1349, o23x999, o23x1574,
    o23x6286, o23x1651, o23x1561, o23x6446, o23x1517,
   o23x1703, o23x1530, o23x6462] q23x7f4Part0236 q23x7f4Part0237 q23x7f4Part0238
    q23x7f4Part0239)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0241 : Tree := (.split [o23x6272, o23x1431, o23x6191,
    o23x1492, o23x996, o23x6155, o23x1369, o23x1371,
   o23x6362, o23x1469, o23x1903, o23x6240, o23x1658, o23x1375, o23x6121, o23x6276, o23x6402,
   o23x1446, o23x1830, o23x6239, o23x1479, o23x6261, o23x6450, o23x1423, o23x6550] q23x7f4Part0229
    q23x7f4Part0234 q23x7f4Part0235 q23x7f4Part0240)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0242 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0243 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0244 : Tree := (.leaf [o23x996])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0245 : Tree := (.leaf [o23x1383])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0246 : Tree := (.split [o23x6209, o23x6272, o23x6165,
    o23x1349, o23x6425,
   o23x1079, o23x6446, o23x1807] q23x7f4Part0242 q23x7f4Part0243 q23x7f4Part0244
    q23x7f4Part0245)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0247 : Tree := (.leaf [o23x1079])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0248 : Tree := (.leaf [o23x1079])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0249 : Tree := (.leaf [o23x1079])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0251 : Tree := (.split [o23x6209, o23x1119, o23x6165,
    o23x6425, o23x6225, o23x1609, o23x6446, o23x6226,
   o23x6239, o23x1383, o23x1363] q23x7f4Part0247 q23x7f4Part0248 q23x7f4Part0249
    q23x7f4Part0250)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0253 : Tree := (.leaf [o23x6165])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0255 : Tree := (.leaf [o23x6165])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0256 : Tree := (.split [o23x6209, o23x6272, o23x1349,
    o23x1371, o23x6362, o23x6286, o23x1440, o23x6225,
   o23x6276, o23x6446, o23x6239] q23x7f4Part0252 q23x7f4Part0253 q23x7f4Part0254
    q23x7f4Part0255)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0257 : Tree := (.leaf [o23x1119, o23x1807, o23x6239])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0258 : Tree := (.leaf [o23x1119,o23x6226,o23x6239])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0259 : Tree := (.leaf [o23x1371,o23x6239])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0260 : Tree := (.leaf [o23x1119,o23x6397,o23x1807,o23x1363])
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0261 : Tree := (.split [o23x6209, o23x6165, o23x1364,
    o23x6390, o23x6425, o23x6307, o23x6225, o23x1668,
   o23x6304, o23x1609, o23x6446, o23x1383, o23x6354, o23x6553, o23x6107, o23x6583] q23x7f4Part0257
    q23x7f4Part0258 q23x7f4Part0259 q23x7f4Part0260)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0262 : Tree := (.split [o23x1431, o23x1690, o23x1691,
    o23x6155, o23x1369, o23x6180, o23x1574, o23x1469,
   o23x6240, o23x1658, o23x6394, o23x6445, o23x6441, o23x6402, o23x1464, o23x1379, o23x1541,
   o23x1446, o23x1175, o23x1830, o23x1651, o23x1561, o23x6447, o23x1449, o23x1870, o23x6217,
   o23x6244, o23x6391, o23x1479, o23x6374, o23x6298, o23x1828, o23x1550, o23x6450, o23x1530,
   o23x6294, o23x1031, o23x6189, o23x6462, o23x6452, o23x1849, o23x6227, o23x6238, o23x6190,
   o23x1534, o23x1677, o23x6454] q23x7f4Part0246 q23x7f4Part0251 q23x7f4Part0256
    q23x7f4Part0261)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0263 : Tree := (.split [o23x1326, o23x6358, o23x1608,
    o23x6249, o23x6273, o23x6250, o23x1682, o23x1463,
   o23x1225, o23x1646, o23x6577, o23x1332, o23x6521, o23x6184, o23x6253, o23x6574, o23x6458,
   o23x6316, o23x6523, o23x6119, o23x6098, o23x1685, o23x1716, o23x1340, o23x6578, o23x6448,
   o23x6449, o23x1892, o23x1841, o23x6392, o23x6317, o23x1421, o23x1810, o23x6315, o23x6311,
   o23x6496, o23x6279, o23x1610, o23x6453, o23x6460, o23x6266, o23x1867, o23x6270, o23x6147,
   o23x6579, o23x1689, o23x1400, o23x1893, o23x1427] q23x7f4Part0203 q23x7f4Part0224
    q23x7f4Part0241 q23x7f4Part0262)
/-- Generated certificate helper. -/
noncomputable def q23x7f4Part0264 : Tree := (.split [] q23x7f4Part0064 q23x7f4Part0149
    q23x7f4Part0182 q23x7f4Part0263)

/-- Generated certificate tree. -/
noncomputable def q23x7f4 : Tree := q23x7f4Part0264
theorem okq23x7f4 : (covered 23 dirs23 (3, 3, 5) (0, 0, 1) (1, 1, 0) q23x7f4 |||
  (sunMask% [
      "1008z36/8z321/1z117/4z67/2z108/12z28/8z82/4000001z44/8z226/4z111/1404z12/8z28/",
      "4z22/800000004z131/100000002z19/11908z21/1z11/48042008z163/1z100/4z175/2z199/1",
      "02z25/8z14/1z23/40082400824z37/9000000008z139/80080000001001z14/8z39/2004z13/1",
      "082z38/8z358/3z55/1800002z40/1z61/8z161/280004z29/cz276/8z471/4000010000400000",
      "0002z188/az18/80000000088z14/8z221/8z589/8z162/4z44/8z14/e000000184z43/84z13/4",
      "6020000004z168/88z57/118z23/3z11/4z155/8z258/6000000004000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
