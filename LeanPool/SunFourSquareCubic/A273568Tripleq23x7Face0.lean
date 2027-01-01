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


/-- Subdivision tree `q23x7f0` for the tripleq23x7face0 case. -/
noncomputable def q23x7f0Part0000 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0001 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0002 : Tree := (.leaf
    [o23x1247,o23x6114,o23x1102,o23x6115,o23x1313,o23x6116,o23x6117])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0003 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0004 : Tree := (.leaf [o23x1326,o23x1842,o23x6114,o23x1313])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0005 : Tree := (.split [o23x6110, o23x1035, o23x1100,
    o23x1037, o23x1048, o23x1158, o23x6111, o23x6112,
   o23x6113, o23x1315] q23x7f0Part0001 q23x7f0Part0002 q23x7f0Part0003 q23x7f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0006 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0007 : Tree := (.leaf [o23x6121, o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0008 : Tree := (.leaf [o23x1313])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0009 : Tree := (.leaf [o23x1637,o23x6122])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0010 : Tree := (.leaf [o23x6121,o23x1313])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0011 : Tree := (.split [o23x1113, o23x1100, o23x6118,
    o23x1732, o23x1037, o23x1326, o23x1842, o23x6114,
   o23x1158, o23x1807, o23x6119, o23x1685, o23x1216, o23x6120] q23x7f0Part0007 q23x7f0Part0008
    q23x7f0Part0009 q23x7f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0012 : Tree := (.split [o23x996, o23x997,
    o23x6085, o23x999, o23x1002, o23x6086, o23x6087, o23x1007, o23x6088, o23x1008, o23x6089,
    o23x6090, o23x1409, o23x1010, o23x1110, o23x1014, o23x6091, o23x6092, o23x6093, o23x6094,
    o23x6095, o23x6096, o23x6097, o23x6098, o23x1416, o23x6099, o23x1105, o23x6100, o23x1059,
    o23x1019, o23x6101, o23x1025, o23x6102, o23x6103, o23x6104, o23x1727, o23x1647, o23x1849,
    o23x6105, o23x1064, o23x6106, o23x6107, o23x6108, o23x1067] q23x7f0Part0000 q23x7f0Part0005
    q23x7f0Part0006 q23x7f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0013 : Tree := (.leaf [o23x6131, o23x1077, o23x1903,
    o23x1007, o23x1008, o23x6119, o23x6132,
   o23x6133])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0014 : Tree := (.leaf
    [o23x6131,o23x6134,o23x6135,o23x1077,o23x1074,o23x1213,o23x6113])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0015 : Tree := (.leaf [o23x6131, o23x6135, o23x1903,
    o23x1008, o23x6136, o23x6137, o23x1102, o23x6138,
   o23x6102, o23x6113])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0016 : Tree := (.leaf [o23x1077, o23x1903, o23x1007,
    o23x1409, o23x6114, o23x6119, o23x6133, o23x1312,
   o23x1213, o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0017 : Tree := (.split [o23x1002, o23x6086, o23x6087,
    o23x1247, o23x6098,
   o23x1416, o23x1105, o23x1025, o23x1724, o23x6128, o23x6105, o23x6129, o23x6106, o23x1315,
   o23x6130] q23x7f0Part0013 q23x7f0Part0014 q23x7f0Part0015 q23x7f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0018 : Tree := (.leaf [o23x1003, o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0019 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0020 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0021 : Tree := (.leaf [o23x1003,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0022 : Tree := (.split [o23x6131, o23x6134, o23x6135,
    o23x1298, o23x1077, o23x1081, o23x6137, o23x6140,
   o23x6141, o23x1127, o23x1309, o23x1237, o23x1312, o23x1213, o23x6113, o23x1315, o23x1169]
    q23x7f0Part0018 q23x7f0Part0019 q23x7f0Part0020 q23x7f0Part0021)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0023 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0024 : Tree := (.leaf
    [o23x1244,o23x1298,o23x1127,o23x1249,o23x6142])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0025 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0026 : Tree := (.leaf
    [o23x1298,o23x1077,o23x1416,o23x1127,o23x1312,o23x6129,o23x1315])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0027 : Tree := (.split [o23x6131, o23x6134, o23x6135,
    o23x1003, o23x1095, o23x1247, o23x1074, o23x6136,
   o23x6137, o23x6140, o23x1025, o23x1237, o23x6113] q23x7f0Part0023 q23x7f0Part0024
    q23x7f0Part0025 q23x7f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0028 : Tree := (.leaf [o23x1007, o23x1247, o23x1416,
    o23x6133, o23x1025, o23x6105])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0029 : Tree := (.leaf
    [o23x6134,o23x1081,o23x6140,o23x6141,o23x6133,o23x6146,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0030 : Tree := (.leaf
    [o23x6131,o23x6134,o23x1298,o23x6141,o23x1237,o23x6148,o23x6149])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0031 : Tree := (.leaf
    [o23x1007,o23x1887,o23x6141,o23x6133,o23x6146,o23x6147])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0032 : Tree := (.split [o23x6135, o23x1002, o23x6086,
    o23x6143, o23x1077, o23x1319, o23x6114, o23x6119,
   o23x6144, o23x6098, o23x1105, o23x1307, o23x1312, o23x1213, o23x6145, o23x6129, o23x6130]
    q23x7f0Part0028 q23x7f0Part0029 q23x7f0Part0030 q23x7f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0033 : Tree := (.split [o23x6110, o23x1035, o23x1037,
    o23x6088, o23x1040, o23x6090, o23x6123, o23x1044,
   o23x1046, o23x6124, o23x1048, o23x6125, o23x6092, o23x1158, o23x6095, o23x1054, o23x6100,
   o23x1059, o23x1060, o23x6115, o23x1304, o23x6111, o23x1034, o23x6112, o23x6126, o23x1270,
   o23x1064, o23x6107, o23x6127] q23x7f0Part0017 q23x7f0Part0022 q23x7f0Part0027
    q23x7f0Part0032)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0034 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0035 : Tree := (.leaf [o23x6118, o23x6155, o23x6121])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0036 : Tree := (.leaf [o23x1115,o23x6115])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0038 : Tree := (.leaf [o23x6118,o23x1115,o23x6115])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0039 : Tree := (.split [o23x1100, o23x6085, o23x1326,
   o23x6154, o23x1903, o23x1409, o23x1762, o23x1842, o23x6091, o23x6092, o23x1416, o23x6102,
   o23x6105, o23x6108] q23x7f0Part0035 q23x7f0Part0036 q23x7f0Part0037 q23x7f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0040 : Tree := (.leaf [o23x1100, o23x1115,
   o23x6154, o23x1762, o23x1158, o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0041 : Tree := (.leaf [o23x1115,o23x1044,o23x1158,o23x6146])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0042 : Tree := (.leaf
    [o23x1326,o23x1044,o23x1158,o23x1416,o23x6105])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0043 : Tree := (.leaf [o23x1119,o23x1762])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0044 : Tree := (.split [o23x1035, o23x1077, o23x1040,
    o23x1887, o23x6092, o23x1307, o23x6156, o23x1060,
   o23x6115, o23x1312, o23x1213, o23x6111, o23x6139, o23x1272] q23x7f0Part0040 q23x7f0Part0041
    q23x7f0Part0042 q23x7f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0045 : Tree := (.leaf [o23x1100, o23x1326, o23x6091,
    o23x1685,
   o23x6157, o23x6139])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0046 : Tree := (.leaf
    [o23x1326,o23x1044,o23x1312,o23x1213,o23x6139,o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0047 : Tree := (.leaf
    [o23x1326,o23x1247,o23x1008,o23x6091,o23x6106])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0048 : Tree := (.leaf
    [o23x1100,o23x1326,o23x1762,o23x6091,o23x1685,o23x6157])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0049 : Tree := (.split [o23x1035, o23x1077, o23x1903,
    o23x1040, o23x1409, o23x6092, o23x1158, o23x1416,
   o23x1060, o23x6115, o23x6111, o23x6105] q23x7f0Part0045 q23x7f0Part0046 q23x7f0Part0047
    q23x7f0Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0050 : Tree := (.leaf [o23x1119, o23x6085, o23x6118])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0051 : Tree := (.leaf [o23x1119,o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0052 : Tree := (.leaf [o23x1035,o23x6092])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0053 : Tree := (.leaf [o23x1119,o23x6085,o23x6118])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0054 : Tree := (.split [o23x1100, o23x1115, o23x1719,
    o23x1326, o23x1077, o23x1903, o23x1409, o23x1762,
   o23x1110, o23x6091, o23x1116, o23x1307, o23x6115, o23x1216, o23x6158, o23x1272] q23x7f0Part0050
    q23x7f0Part0051 q23x7f0Part0052 q23x7f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0055 : Tree := (.split [o23x6110, o23x996, o23x1037,
    o23x1002, o23x6086, o23x6143, o23x1007, o23x6090,
   o23x6124, o23x1048, o23x6114, o23x6095, o23x6097, o23x1807, o23x6119, o23x6098, o23x1105,
   o23x6100, o23x1059, o23x1353, o23x6133, o23x1023, o23x1304, o23x1025, o23x6150, o23x6151,
   o23x6120, o23x6152, o23x1849, o23x1313, o23x6145, o23x6126, o23x1270, o23x6129, o23x1064,
   o23x1315, o23x6153, o23x6107, o23x1067, o23x6130] q23x7f0Part0039 q23x7f0Part0044
    q23x7f0Part0049 q23x7f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0056 : Tree := (.split [o23x6060, o23x6061, o23x958, o23x960,
    o23x6062, o23x963, o23x964, o23x6063,
    o23x1174, o23x966, o23x6064, o23x968, o23x970, o23x6065, o23x6066, o23x974, o23x6067,
    o23x976, o23x6068, o23x6069, o23x6070, o23x6071, o23x6072, o23x6073, o23x980, o23x6074,
    o23x6075, o23x6076, o23x981, o23x982, o23x6077, o23x1165, o23x6078, o23x6079, o23x6080,
    o23x6081, o23x6082, o23x6083, o23x6084, o23x990, o23x991, o23x992] q23x7f0Part0012
    q23x7f0Part0033 q23x7f0Part0034 q23x7f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0057 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0058 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0059 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0060 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0061 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0062 : Tree := (.split [o23x6131, o23x6060, o23x1035,
    o23x960, o23x1095, o23x1230, o23x1120, o23x1074,
   o23x6159, o23x1071, o23x1231, o23x6094, o23x6137, o23x1158, o23x6140, o23x970, o23x6160,
   o23x6132, o23x6065, o23x1234, o23x6161, o23x6072, o23x6162, o23x1098, o23x1240, o23x6113,
   o23x1786, o23x6116, o23x6163, o23x6117, o23x990, o23x1108, o23x6164] q23x7f0Part0058
    q23x7f0Part0059 q23x7f0Part0060 q23x7f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0063 : Tree := (.leaf [o23x6060, o23x1762, o23x6195,
    o23x6196])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0064 : Tree := (.leaf [o23x1160,o23x1335,o23x6113])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0065 : Tree := (.leaf [o23x6060,o23x1762])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0066 : Tree := (.leaf
    [o23x1682,o23x1463,o23x6195,o23x1335,o23x1864])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0067 : Tree := (.split [o23x1113, o23x1119,
   o23x6191, o23x6192, o23x1719, o23x6086, o23x1341, o23x6098, o23x1757, o23x6156, o23x6066,
   o23x6076, o23x6193, o23x6194, o23x6158] q23x7f0Part0063 q23x7f0Part0064 q23x7f0Part0065
    q23x7f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0068 : Tree := (.leaf [o23x1119, o23x6086, o23x1341,
    o23x6098, o23x1757, o23x6156, o23x6076])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0069 : Tree := (.leaf
    [o23x6201,o23x1212,o23x6202,o23x6203,o23x6204])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0070 : Tree := (.leaf
    [o23x1341,o23x6201,o23x1212,o23x6098,o23x1757,o23x6156,o23x6202,o23x6076])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0071 : Tree := (.leaf
    [o23x1119,o23x1868,o23x1212,o23x6098,o23x1757,o23x6202])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0072 : Tree := (.split [o23x6110, o23x6192, o23x6197,
    o23x1044, o23x1332, o23x1333, o23x6141, o23x1160,
   o23x1252, o23x1335, o23x6066, o23x1177, o23x6198, o23x6199, o23x6113, o23x6200, o23x6147]
    q23x7f0Part0068 q23x7f0Part0069 q23x7f0Part0070 q23x7f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0073 : Tree := (.leaf [o23x6060, o23x1119, o23x6158])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0074 : Tree := (.leaf
    [o23x6060,o23x6192,o23x1044,o23x6201,o23x1160,o23x6202])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0075 : Tree := (.leaf
    [o23x6060,o23x6135,o23x1044,o23x6206,o23x6092,o23x6130])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0076 : Tree := (.leaf [o23x1119,o23x6192,o23x1160,o23x1335])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0077 : Tree := (.split [o23x6110, o23x6191, o23x6086,
    o23x1341, o23x6205, o23x6141, o23x6098, o23x1757,
   o23x6156, o23x6066, o23x6076, o23x1348, o23x1343, o23x6193, o23x6145, o23x6081, o23x6113,
   o23x6147] q23x7f0Part0073 q23x7f0Part0074 q23x7f0Part0075 q23x7f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0078 : Tree := (.leaf [o23x6191, o23x6086, o23x1682,
    o23x1463])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0079 : Tree := (.leaf
    [o23x1868,o23x1212,o23x1252,o23x1177,o23x6207])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0080 : Tree := (.leaf [o23x6191,o23x6086])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0081 : Tree := (.leaf [o23x6191,o23x6086,o23x6208])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0082 : Tree := (.split [o23x1113, o23x1119, o23x6192,
    o23x6197, o23x1332, o23x6141, o23x1160, o23x6098,
   o23x1757, o23x6156, o23x1335, o23x1722, o23x6113, o23x6200, o23x6147, o23x6158] q23x7f0Part0078
    q23x7f0Part0079 q23x7f0Part0080 q23x7f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0083 : Tree := (.split [o23x6179, o23x1115, o23x6180,
    o23x958, o23x1002,
   o23x6154, o23x6181, o23x1006, o23x1319, o23x6062, o23x6182, o23x1887, o23x6063, o23x6183,
   o23x6184, o23x6114, o23x1122, o23x6094, o23x6095, o23x6096, o23x6097, o23x1807, o23x6119,
   o23x6144, o23x1105, o23x6100, o23x1059, o23x6067, o23x1353, o23x1023, o23x6068, o23x6185,
   o23x6186, o23x6187, o23x6151, o23x6152, o23x6188, o23x6189, o23x6190, o23x1270, o23x1324,
   o23x6129, o23x1064, o23x6153, o23x6107, o23x1067, o23x990] q23x7f0Part0067 q23x7f0Part0072
    q23x7f0Part0077 q23x7f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0084 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0085 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0086 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0087 : Tree := (.leaf [o23x6134])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0088 : Tree := (.leaf [o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0089 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0090 : Tree := (.leaf [o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0091 : Tree := (.split [o23x1191, o23x1349, o23x1246,
    o23x6225, o23x6226, o23x6119, o23x6068, o23x6227,
   o23x6228] q23x7f0Part0087 q23x7f0Part0088 q23x7f0Part0089 q23x7f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0092 : Tree := (.split [o23x6209, o23x1115, o23x6197,
    o23x6181, o23x1006, o23x1044, o23x6210, o23x6206,
   o23x6211, o23x1280, o23x1345, o23x6114, o23x1231, o23x968, o23x6096, o23x6201, o23x6212,
   o23x6213, o23x1212, o23x1346, o23x6214, o23x6205, o23x6141, o23x6144, o23x1160, o23x6215,
   o23x1822, o23x6216, o23x6100, o23x6217, o23x6218, o23x6189, o23x1164, o23x6219, o23x6199,
   o23x6220, o23x6221, o23x1324, o23x6204, o23x6113, o23x6147, o23x6222, o23x6223, o23x1168,
   o23x6224] q23x7f0Part0084 q23x7f0Part0085 q23x7f0Part0086 q23x7f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0093 : Tree := (.leaf [o23x1035, o23x6086, o23x1887,
    o23x1174, o23x1105,
   o23x6234, o23x6067, o23x6145, o23x6130])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0094 : Tree := (.leaf
    [o23x6134,o23x1046,o23x1887,o23x1174,o23x6234,o23x6190,o23x1169])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0095 : Tree := (.leaf
    [o23x1035,o23x6134,o23x1003,o23x1174,o23x1105,o23x6234,o23x6067,o23x1169])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0096 : Tree := (.leaf
    [o23x1887,o23x6140,o23x1105,o23x1757,o23x6156,o23x6190,o23x6153])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0097 : Tree := (.split [o23x6060, o23x1115,
   o23x6135, o23x958, o23x1002, o23x1341, o23x6181, o23x1319, o23x964, o23x6063, o23x6092,
   o23x6114, o23x1158, o23x6097, o23x1355, o23x6119, o23x6098, o23x6133, o23x1023, o23x6077,
   o23x6081, o23x6129, o23x6233] q23x7f0Part0093 q23x7f0Part0094 q23x7f0Part0095
    q23x7f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0098 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0099 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0100 : Tree := (.leaf [o23x958, o23x1341, o23x1887,
   o23x6235, o23x1355, o23x6098, o23x1852, o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0101 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0102 : Tree := (.leaf [o23x6109])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0103 : Tree := (.leaf
    [o23x6134,o23x958,o23x1887,o23x6235,o23x1852,o23x6187,o23x1134,o23x6203])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0104 : Tree := (.split [o23x6192, o23x1115, o23x6197,
    o23x1002, o23x6181, o23x1319, o23x6210, o23x6182,
   o23x6063, o23x1332, o23x1357, o23x6114, o23x6096, o23x1124, o23x1333, o23x6097, o23x1212,
   o23x1177, o23x1324, o23x6204, o23x1064, o23x6200] q23x7f0Part0100 q23x7f0Part0101
    q23x7f0Part0102 q23x7f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0105 : Tree := (.split [o23x6110, o23x6179, o23x1037,
    o23x1006, o23x6062, o23x1044, o23x6206, o23x6211,
   o23x6183, o23x6095, o23x6201, o23x1346, o23x6205, o23x6141, o23x6144, o23x1160, o23x1252,
   o23x6100, o23x1059, o23x6066, o23x1353, o23x6202, o23x6068, o23x6230, o23x6231, o23x6075,
   o23x6198, o23x6076, o23x6232, o23x6111, o23x6199, o23x6112, o23x1270, o23x6113, o23x6147,
   o23x6107, o23x1067, o23x1229, o23x1168, o23x990, o23x6164] q23x7f0Part0097 q23x7f0Part0098
    q23x7f0Part0099 q23x7f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0106 : Tree := (.leaf [o23x1113, o23x6240,
   o23x6098, o23x1757, o23x6158])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0107 : Tree := (.leaf [o23x1364,o23x6240,o23x1252,o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0108 : Tree := (.leaf [o23x1252])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0109 : Tree := (.leaf
    [o23x1364,o23x6240,o23x6241,o23x6229,o23x6158])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0110 : Tree := (.split [o23x1326,
   o23x1868, o23x6239, o23x6208, o23x1722, o23x6129, o23x6207] q23x7f0Part0106 q23x7f0Part0107
    q23x7f0Part0108 q23x7f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0112 : Tree := (.leaf [o23x6225])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0113 : Tree := (.leaf [o23x6225])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0114 : Tree := (.leaf [o23x6225])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0115 : Tree := (.split [o23x1191, o23x1364, o23x6213,
    o23x1252, o23x6208, o23x6242, o23x1363, o23x6228,
   o23x6229] q23x7f0Part0111 q23x7f0Part0112 q23x7f0Part0113 q23x7f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0116 : Tree := (.leaf [o23x1887,o23x6208,o23x6066,o23x6129])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0117 : Tree := (.leaf
    [o23x1364,o23x6243,o23x6213,o23x6208,o23x6066,o23x6242,o23x6218,o23x6229])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0118 : Tree := (.leaf [o23x6110,o23x6066,o23x1134])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0119 : Tree := (.leaf [o23x1364, o23x6240, o23x6243,
    o23x6239, o23x6208, o23x1722, o23x1134, o23x6242,
   o23x6229, o23x6207])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0120 : Tree := (.split [o23x1044,o23x1868,o23x1252,o23x6202]
    q23x7f0Part0116 q23x7f0Part0117 q23x7f0Part0118 q23x7f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0122 : Tree := (.leaf [o23x1191,o23x6225,o23x6202,o23x6242])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0123 : Tree := (.leaf [o23x6243,o23x6202,o23x1134,o23x6242])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0124 : Tree := (.leaf [o23x1608,o23x6243,o23x6244,o23x6242])
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0125 : Tree := (.split [o23x1364, o23x1326, o23x6240,
    o23x1044, o23x1868, o23x6239, o23x6208, o23x1722,
   o23x6241, o23x6229, o23x6207] q23x7f0Part0121 q23x7f0Part0122 q23x7f0Part0123
    q23x7f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0126 : Tree := (.split [o23x1119, o23x6179, o23x6192,
    o23x1115, o23x6180, o23x6197, o23x1002, o23x6181,
   o23x1319, o23x6062, o23x6236, o23x6211, o23x6183, o23x1332, o23x1357, o23x6235, o23x1345,
   o23x6114, o23x1122, o23x6097, o23x1212, o23x1346, o23x6226, o23x1334, o23x6141, o23x6119,
   o23x6144, o23x1160, o23x6100, o23x1335, o23x6068, o23x6069, o23x1177, o23x6189, o23x6237,
   o23x1361, o23x6238, o23x1324, o23x6113, o23x1064, o23x6147, o23x990] q23x7f0Part0110
    q23x7f0Part0115 q23x7f0Part0120 q23x7f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0127 : Tree := (.split [o23x6165, o23x1092, o23x956,
    o23x6143, o23x1077, o23x1120, o23x1040, o23x6090,
   o23x6123, o23x963, o23x6166, o23x1048, o23x1049, o23x1050, o23x6167, o23x6168, o23x6169,
   o23x1082, o23x1306, o23x1307, o23x1060, o23x974, o23x6115, o23x6170, o23x978, o23x6171,
   o23x6146, o23x6071, o23x1312, o23x1213, o23x1216, o23x1240, o23x1855, o23x6172, o23x1138,
   o23x6173, o23x1165, o23x1313, o23x6139, o23x6174, o23x1219, o23x6175, o23x6126, o23x6176,
   o23x1908, o23x6177, o23x1315, o23x6082, o23x1065, o23x1090, o23x6083, o23x6178, o23x6084,
   o23x992, o23x1272, o23x1747] q23x7f0Part0083 q23x7f0Part0092 q23x7f0Part0105
    q23x7f0Part0126)
/-- Generated certificate helper. -/
noncomputable def q23x7f0Part0128 : Tree := (.split [] q23x7f0Part0056 q23x7f0Part0057
    q23x7f0Part0062 q23x7f0Part0127)

/-- Generated certificate tree. -/
noncomputable def q23x7f0 : Tree := q23x7f0Part0128
theorem okq23x7f0 : (covered 23 dirs23 (3, 3, 5) (1, 0, 0) (0, 1, 1) q23x7f0 |||
  (sunMask% [
      "2z69/5009z26/80480000009z22/4z306/40001z245/4z73/10840244201002z19/6z45/2z474/",
      "2z31/90004z51/3000000008z50/5z17/c8z303/8z14/8z30/30008000000008z11/2z37/80100",
      "02z223/1000008z35/80400000008z87/1z157/1c2z16/1z55/1z258/10108z18/42z51/400800",
      "00000204z20/28z11/8z11/1z520/48z123/8z329/8004z27/8z15/48z12/8z288/b11z16/8440",
      "0000888022z11/8z155/8z155/2z19/5000000001z227/4z64/20104z13/309z32/12008z14/84",
      "z51/4z395/4z40/8z14/80002z22/208z35/220000800000000020000009z41/120100008z19/2",
      "z118/200800000004z97/1z31/8z80/2z12/8z83/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
