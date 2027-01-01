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


/-- Subdivision tree `q19x7f1` for the tripleq19x7face1 case. -/
noncomputable def q19x7f1Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0001 : Tree := (.leaf [o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0003 : Tree := (.leaf [o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0004 : Tree := (.split [o19x811, o19x1188, o19x5273]
    q19x7f1Part0000 q19x7f1Part0001 q19x7f1Part0002 q19x7f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0005 : Tree := (.leaf [o19x811,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0006 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0007 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0008 : Tree := (.leaf [o19x5278,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0009 : Tree := (.split
    [o19x1188,o19x1195,o19x5274,o19x5275,o19x5276,o19x5277] q19x7f1Part0005 q19x7f1Part0006
    q19x7f1Part0007 q19x7f1Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0010 : Tree := (.leaf [o19x5274])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0011 : Tree := (.leaf [o19x1195,o19x5274,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0012 : Tree := (.leaf [o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0013 : Tree := (.leaf [o19x1195,o19x5274,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0014 : Tree := (.split [o19x811,o19x1188,o19x5276]
    q19x7f1Part0010 q19x7f1Part0011 q19x7f1Part0012 q19x7f1Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0015 : Tree := (.leaf [o19x1188,o19x5273,o19x1195,o19x5279])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0016 : Tree := (.split [o19x5263,
    o19x840, o19x5209, o19x1005, o19x5154, o19x5264, o19x5265, o19x1169, o19x1362, o19x5169,
    o19x1172, o19x5266, o19x1176, o19x1061, o19x1003, o19x828, o19x891, o19x5267, o19x1180,
    o19x1181, o19x5268, o19x5269, o19x5270, o19x5175, o19x1613, o19x5271, o19x1605, o19x1183,
    o19x5272, o19x1595] q19x7f1Part0004 q19x7f1Part0009 q19x7f1Part0014 q19x7f1Part0015)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0017 : Tree := (.leaf [o19x5154, o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0018 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0019 : Tree := (.leaf [o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0020 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0021 : Tree := (.split [o19x5263, o19x5209, o19x5264,
    o19x1061, o19x1003, o19x5175,
   o19x5144, o19x5276, o19x1183, o19x5289] q19x7f1Part0017 q19x7f1Part0018 q19x7f1Part0019
    q19x7f1Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0022 : Tree := (.leaf [o19x840,
   o19x1223, o19x1183, o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0023 : Tree := (.leaf
    [o19x5238,o19x5295,o19x1222,o19x1223,o19x5296,o19x5297,o19x1247,o19x5290,o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0024 : Tree := (.leaf
    [o19x840,o19x5299,o19x5295,o19x5297,o19x1213,o19x1183,o19x5290,o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0025 : Tree := (.leaf [o19x840, o19x5238, o19x1238, o19x1223,
    o19x5296, o19x1226, o19x1248, o19x1183, o19x5290,
   o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0026 : Tree := (.split [o19x5291, o19x5292, o19x1412,
    o19x5293, o19x5294, o19x5289, o19x1219] q19x7f1Part0022 q19x7f1Part0023 q19x7f1Part0024
    q19x7f1Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0027 : Tree := (.leaf [o19x5301, o19x5302, o19x827, o19x5303,
    o19x5175,
   o19x1457])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0028 : Tree := (.leaf
    [o19x5301,o19x5292,o19x5297,o19x1412,o19x5290,o19x1219])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0029 : Tree := (.leaf
    [o19x5301,o19x827,o19x5175,o19x1412,o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0030 : Tree := (.leaf [o19x5292,o19x5302,o19x5303,o19x5175])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0031 : Tree := (.split [o19x840, o19x5291, o19x5299,
    o19x5300, o19x5295, o19x1003, o19x1291, o19x5276,
   o19x1213, o19x1183, o19x5289] q19x7f1Part0027 q19x7f1Part0028 q19x7f1Part0029
    q19x7f1Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0032 : Tree := (.leaf [o19x5263, o19x5209, o19x5305,
    o19x5175, o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0033 : Tree := (.leaf
    [o19x5238,o19x1362,o19x5305,o19x1412,o19x1248,o19x1219])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0034 : Tree := (.leaf [o19x5291,o19x5302,o19x5175,o19x1412])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0035 : Tree := (.leaf
    [o19x5263,o19x5209,o19x1362,o19x5305,o19x5306,o19x5175,o19x5307,o19x1557])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0036 : Tree := (.split [o19x840, o19x5264, o19x5300,
    o19x1061, o19x5303, o19x1183, o19x5290, o19x5289] q19x7f1Part0032 q19x7f1Part0033
    q19x7f1Part0034 q19x7f1Part0035)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0037 : Tree := (.split [o19x5280, o19x5278, o19x5132,
    o19x5281, o19x5265, o19x1192, o19x1169, o19x1195,
   o19x5282, o19x1174, o19x1176, o19x1197, o19x1036, o19x5283, o19x1198, o19x5284, o19x5275,
   o19x1537, o19x5285, o19x5268, o19x5286, o19x5287, o19x1202, o19x1422, o19x1205, o19x1252,
   o19x1209, o19x5288] q19x7f1Part0021 q19x7f1Part0026 q19x7f1Part0031 q19x7f1Part0036)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0038 : Tree := (.leaf [o19x1362, o19x828,
   o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0039 : Tree := (.leaf [o19x5312,o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0040 : Tree := (.leaf [o19x1362,o19x1035,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0041 : Tree := (.leaf [o19x1362,o19x828])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0042 : Tree := (.split [o19x5263, o19x811, o19x1188,
    o19x5301, o19x5270] q19x7f1Part0038 q19x7f1Part0039 q19x7f1Part0040 q19x7f1Part0041)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0043 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0044 : Tree := (.leaf [o19x5281,o19x1412,o19x1209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0045 : Tree := (.leaf [o19x1296,o19x5281,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0046 : Tree := (.leaf [o19x5281,o19x5302,o19x1209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0047 : Tree := (.split
    [o19x811,o19x1195,o19x5301,o19x5295,o19x1537,o19x5312,o19x5288] q19x7f1Part0043
    q19x7f1Part0044 q19x7f1Part0045 q19x7f1Part0046)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0048 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0049 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0050 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0051 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0052 : Tree := (.split [o19x811, o19x1188, o19x5301,
    o19x5295, o19x1035, o19x5312, o19x5313, o19x5304] q19x7f1Part0048 q19x7f1Part0049
    q19x7f1Part0050 q19x7f1Part0051)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0053 : Tree := (.leaf [o19x1188,
   o19x1362])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0054 : Tree := (.leaf [o19x5281,o19x5301])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0055 : Tree := (.leaf [o19x5301,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0056 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0057 : Tree := (.split [o19x5263, o19x5209, o19x1195,
    o19x5274, o19x1537, o19x1209, o19x5288] q19x7f1Part0053 q19x7f1Part0054 q19x7f1Part0055
    q19x7f1Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0058 : Tree := (.split [o19x840, o19x5280, o19x5278,
    o19x5132, o19x5291, o19x5154, o19x5265, o19x1169,
   o19x5308, o19x5309, o19x1174, o19x1003, o19x5283, o19x827, o19x891, o19x5275, o19x5310,
   o19x5268, o19x5175, o19x5287, o19x5144, o19x1202, o19x5311, o19x5276, o19x1214, o19x1370,
   o19x1183] q19x7f1Part0042 q19x7f1Part0047 q19x7f1Part0052 q19x7f1Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0059 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0060 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0061 : Tree := (.leaf [o19x1003])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0062 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0063 : Tree := (.split [o19x5315, o19x1362,
   o19x5316, o19x5279] q19x7f1Part0059 q19x7f1Part0060 q19x7f1Part0061 q19x7f1Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0064 : Tree := (.leaf [o19x1472])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0065 : Tree := (.leaf [o19x5278,o19x1472])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0066 : Tree := (.leaf [o19x5278,o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0067 : Tree := (.leaf [o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0068 : Tree := (.split [o19x5281,o19x1362,o19x5305]
    q19x7f1Part0064 q19x7f1Part0065 q19x7f1Part0066 q19x7f1Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0069 : Tree := (.leaf [o19x5279])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0070 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0071 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0073 : Tree := (.split [o19x5281,o19x1290,o19x1169,o19x1362]
    q19x7f1Part0069 q19x7f1Part0070 q19x7f1Part0071 q19x7f1Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0074 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0077 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0078 : Tree := (.split [o19x5315,o19x5281,o19x1362,o19x1596]
    q19x7f1Part0074 q19x7f1Part0075 q19x7f1Part0076 q19x7f1Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0079 : Tree := (.split [o19x5263, o19x840, o19x1191,
    o19x5209, o19x1188, o19x5264, o19x1195, o19x5169,
   o19x5274, o19x1172, o19x5300, o19x1176, o19x1197, o19x828, o19x891, o19x5275, o19x1537,
   o19x5175, o19x5271, o19x1557, o19x5290, o19x5288, o19x5314] q19x7f1Part0063 q19x7f1Part0068
    q19x7f1Part0073 q19x7f1Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0080 : Tree := (.split [o19x5239, o19x1120, o19x1122,
    o19x5240, o19x1124, o19x5241, o19x1126,
    o19x5242, o19x5243, o19x5244, o19x1129, o19x1130, o19x1131, o19x5245, o19x1132, o19x5246,
    o19x5247, o19x1135, o19x5248, o19x1137, o19x5249, o19x1320, o19x5250, o19x5251, o19x1141,
    o19x1143, o19x5252, o19x1145, o19x5253, o19x5254, o19x5255, o19x1147, o19x5256, o19x1149,
    o19x1150, o19x5257, o19x5258, o19x1151, o19x5259, o19x5260, o19x1155, o19x1160, o19x1161,
    o19x1162, o19x1164, o19x1165, o19x5261, o19x1584, o19x1167, o19x5262] q19x7f1Part0016
    q19x7f1Part0037 q19x7f1Part0058 q19x7f1Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0081 : Tree := (.leaf [o19x1281, o19x1135])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0082 : Tree := (.leaf [o19x1281,o19x1505])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0083 : Tree := (.leaf [o19x1288,o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0084 : Tree := (.leaf [o19x1281,o19x5293])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0085 : Tree := (.split [o19x5240, o19x1036, o19x5245,
    o19x5247, o19x5275,
   o19x1145, o19x1202, o19x1359, o19x1564] q19x7f1Part0081 q19x7f1Part0082 q19x7f1Part0083
    q19x7f1Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0086 : Tree := (.leaf [o19x5247, o19x1145, o19x1202])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0087 : Tree := (.leaf [o19x5227,o19x1329,o19x1310])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0088 : Tree := (.leaf [o19x1329,o19x1104,o19x1291,o19x1202])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0089 : Tree := (.leaf [o19x1104,o19x5335])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0090 : Tree := (.split [o19x1281, o19x1275, o19x1397,
    o19x1288, o19x1036, o19x5295, o19x5334, o19x1294,
   o19x1301] q19x7f1Part0086 q19x7f1Part0087 q19x7f1Part0088 q19x7f1Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0091 : Tree := (.leaf [o19x938, o19x5247, o19x1359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0092 : Tree := (.leaf [o19x1290,o19x1329,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0093 : Tree := (.leaf [o19x1227,o19x1329,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0094 : Tree := (.leaf [o19x1281,o19x938,o19x5247,o19x1359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0095 : Tree := (.split [o19x5240, o19x1288, o19x5336,
    o19x1036, o19x5245, o19x1291, o19x5275, o19x5334,
   o19x1145, o19x1202] q19x7f1Part0091 q19x7f1Part0092 q19x7f1Part0093 q19x7f1Part0094)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0096 : Tree := (.leaf [o19x5240, o19x1036, o19x5247,
    o19x5293])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0097 : Tree := (.leaf [o19x1036,o19x1104,o19x5334])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0098 : Tree := (.leaf
    [o19x5240,o19x1036,o19x5247,o19x5334,o19x1505])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0099 : Tree := (.leaf [o19x1080,o19x1114,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0100 : Tree := (.split [o19x1281, o19x1275, o19x1397,
    o19x5275, o19x1202, o19x5338, o19x1359, o19x5339] q19x7f1Part0096 q19x7f1Part0097
    q19x7f1Part0098 q19x7f1Part0099)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0101 : Tree := (.split [o19x967, o19x5239, o19x5278,
    o19x1263, o19x1120, o19x5238,
   o19x5281, o19x5282, o19x1537, o19x1265, o19x5329, o19x5330, o19x5268, o19x5296, o19x5286,
   o19x5331, o19x5332, o19x5333] q19x7f1Part0085 q19x7f1Part0090 q19x7f1Part0095
    q19x7f1Part0100)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0102 : Tree := (.leaf [o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0103 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0104 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0105 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0106 : Tree := (.split [o19x1296, o19x1290, o19x936,
   o19x5344, o19x1301] q19x7f1Part0102 q19x7f1Part0103 q19x7f1Part0104 q19x7f1Part0105)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0107 : Tree := (.leaf [o19x1018,o19x1296,o19x5213,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0108 : Tree := (.leaf [o19x1018,o19x1296,o19x936,o19x5345])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0109 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0110 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0111 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0112 : Tree := (.leaf [o19x1102,o19x5346,o19x1596,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0113 : Tree := (.split [o19x5203,o19x1557,o19x1301]
    q19x7f1Part0109 q19x7f1Part0110 q19x7f1Part0111 q19x7f1Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0114 : Tree := (.split [o19x967, o19x5280, o19x5239,
    o19x1220, o19x1120, o19x5238, o19x5227, o19x1281,
   o19x1275, o19x1287, o19x1397, o19x1288, o19x1104, o19x5335, o19x5340, o19x5334, o19x5215,
   o19x5296, o19x5341, o19x5257, o19x5342, o19x5343] q19x7f1Part0106 q19x7f1Part0107
    q19x7f1Part0108 q19x7f1Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0115 : Tree := (.leaf [o19x5281, o19x5332, o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0116 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0117 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0118 : Tree := (.leaf [o19x5281,o19x936,o19x5296])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0119 : Tree := (.split [o19x5239, o19x5240, o19x5351,
    o19x5345, o19x1537, o19x5329,
   o19x1145] q19x7f1Part0115 q19x7f1Part0116 q19x7f1Part0117 q19x7f1Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0120 : Tree := (.leaf [o19x1018,o19x1296,o19x936,o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0121 : Tree := (.leaf [o19x1018,o19x1227,o19x936,o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0122 : Tree := (.leaf [o19x5281,
   o19x1281, o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0123 : Tree := (.leaf [o19x1018,o19x5340])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0124 : Tree := (.leaf [o19x1018,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0125 : Tree := (.leaf [o19x5281,o19x1281,o19x5340])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0126 : Tree := (.split [o19x5239, o19x5227, o19x1397,
    o19x936, o19x1036, o19x1104, o19x1644] q19x7f1Part0122 q19x7f1Part0123 q19x7f1Part0124
    q19x7f1Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0127 : Tree := (.split [o19x967, o19x5280, o19x5278,
    o19x1120, o19x1290, o19x1279, o19x1329, o19x1288,
   o19x5344, o19x5336, o19x5295, o19x1199, o19x5245, o19x970, o19x1291, o19x5347, o19x5334,
   o19x1265, o19x5348, o19x5337, o19x5333, o19x5342, o19x1368, o19x5349, o19x1294, o19x1310,
   o19x5350, o19x1505] q19x7f1Part0119 q19x7f1Part0120 q19x7f1Part0121 q19x7f1Part0126)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0128 : Tree := (.leaf [o19x5278, o19x1063,
   o19x5335, o19x5339])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0129 : Tree := (.leaf
    [o19x5227,o19x5355,o19x1063,o19x5335,o19x5334,o19x1547])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0130 : Tree := (.leaf [o19x5278,o19x5335,o19x5334])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0131 : Tree := (.leaf [o19x5308,o19x1063,o19x5335,o19x5356])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0132 : Tree := (.split [o19x5281, o19x5353, o19x1080,
    o19x1114, o19x1596, o19x5268,
   o19x5286, o19x5332, o19x1402, o19x5338, o19x5354, o19x1370] q19x7f1Part0128 q19x7f1Part0129
    q19x7f1Part0130 q19x7f1Part0131)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0133 : Tree := (.leaf [o19x5281, o19x5286, o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0134 : Tree := (.leaf [o19x1102,o19x5346,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0135 : Tree := (.leaf [o19x1220,o19x1102,o19x5344])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0136 : Tree := (.leaf [o19x1102,o19x5359,o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0137 : Tree := (.split [o19x5203, o19x5227, o19x5353,
    o19x5355, o19x5335, o19x1596, o19x5334, o19x5215,
   o19x5356, o19x5357, o19x1547, o19x1402, o19x5358] q19x7f1Part0133 q19x7f1Part0134
    q19x7f1Part0135 q19x7f1Part0136)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0138 : Tree := (.leaf [o19x1036, o19x1537, o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0139 : Tree := (.leaf [o19x1288,o19x1596,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0140 : Tree := (.leaf [o19x1290,o19x1288,o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0141 : Tree := (.leaf [o19x1596,o19x5332,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0142 : Tree := (.split [o19x5278, o19x5227, o19x5281,
    o19x5335, o19x5334, o19x5268, o19x5286, o19x1505] q19x7f1Part0138 q19x7f1Part0139
    q19x7f1Part0140 q19x7f1Part0141)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0143 : Tree := (.leaf [o19x5308, o19x5355, o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0144 : Tree := (.leaf [o19x5203,o19x5355])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0145 : Tree := (.leaf [o19x5203,o19x5355,o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0146 : Tree := (.leaf [o19x5203,o19x5308,o19x5355])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0147 : Tree := (.split [o19x5281, o19x1287, o19x5353,
    o19x1080, o19x1063, o19x5335, o19x1596, o19x1302,
   o19x5268, o19x5332, o19x5356, o19x1547, o19x1402, o19x5338, o19x5293, o19x1370, o19x5358]
    q19x7f1Part0143 q19x7f1Part0144 q19x7f1Part0145 q19x7f1Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0148 : Tree := (.split [o19x967, o19x5280, o19x5239,
    o19x1120, o19x5238, o19x1281, o19x1275, o19x1397,
   o19x1195, o19x5282, o19x5274, o19x5242, o19x1104, o19x1198, o19x5340, o19x5296, o19x5352,
   o19x1557, o19x1301] q19x7f1Part0132 q19x7f1Part0137 q19x7f1Part0142 q19x7f1Part0147)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0149 : Tree := (.split [o19x5317, o19x5318, o19x5265,
    o19x5319, o19x1192, o19x1235, o19x1124, o19x1238,
   o19x5320, o19x5306, o19x1239, o19x1130, o19x5283, o19x1332, o19x1222, o19x5248, o19x1137,
   o19x5321, o19x5297, o19x1216, o19x5322, o19x5323, o19x1203, o19x1412, o19x1150, o19x1247,
   o19x1248, o19x5324, o19x1155, o19x5325, o19x5290, o19x5326, o19x5327, o19x1254, o19x1255,
   o19x5328, o19x1261] q19x7f1Part0101 q19x7f1Part0114 q19x7f1Part0127 q19x7f1Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0150 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0151 : Tree := (.leaf [o19x5239,o19x5281,o19x5333])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0152 : Tree := (.leaf [o19x815,o19x1503])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0153 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0154 : Tree := (.split [o19x811, o19x1296, o19x5368,
    o19x5132, o19x5246, o19x5369, o19x1644, o19x5313] q19x7f1Part0150 q19x7f1Part0151
    q19x7f1Part0152 q19x7f1Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0155 : Tree := (.leaf [o19x1296, o19x5368, o19x5132,
   o19x1143, o19x1337, o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0156 : Tree := (.leaf [o19x5368,o19x5318,o19x5132,o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0157 : Tree := (.leaf [o19x1296,o19x5368,o19x5132,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0158 : Tree := (.leaf
    [o19x5239,o19x5368,o19x5132,o19x1195,o19x1143,o19x1165])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0159 : Tree := (.split [o19x5281, o19x1003, o19x1332,
    o19x938, o19x5334, o19x5252, o19x5369, o19x5333,
   o19x1490, o19x1336, o19x5313, o19x1254, o19x5370] q19x7f1Part0155 q19x7f1Part0156
    q19x7f1Part0157 q19x7f1Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0160 : Tree := (.leaf [o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0161 : Tree := (.leaf [o19x5344,o19x5333,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0162 : Tree := (.leaf [o19x5333,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0163 : Tree := (.leaf [o19x5281,o19x5333,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0164 : Tree := (.split [o19x811, o19x1296, o19x5368,
    o19x5132, o19x5369, o19x1337, o19x1644, o19x5313] q19x7f1Part0160 q19x7f1Part0161
    q19x7f1Part0162 q19x7f1Part0163)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0165 : Tree := (.leaf [o19x811, o19x1296, o19x840, o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0166 : Tree := (.leaf
    [o19x1195,o19x1239,o19x5290,o19x5313,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0167 : Tree := (.leaf [o19x811,o19x1296,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0168 : Tree := (.leaf [o19x840,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0169 : Tree := (.split [o19x5239, o19x5132, o19x5281,
    o19x1003, o19x5283, o19x1332, o19x5284, o19x1143,
   o19x5252, o19x5288, o19x1165] q19x7f1Part0165 q19x7f1Part0166 q19x7f1Part0167
    q19x7f1Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0170 : Tree := (.split [o19x5291, o19x5154, o19x1122,
    o19x1169, o19x5301,
   o19x5309, o19x1126, o19x986, o19x1174, o19x5362, o19x5242, o19x5243, o19x5244, o19x1129,
   o19x1130, o19x1199, o19x1132, o19x5363, o19x827, o19x5247, o19x5275, o19x5248, o19x1137,
   o19x5364, o19x5310, o19x5365, o19x1323, o19x5352, o19x5254, o19x5311, o19x5366, o19x1412,
   o19x1151, o19x5276, o19x1183, o19x1470, o19x5367, o19x5304, o19x5327, o19x1001, o19x1328]
    q19x7f1Part0154 q19x7f1Part0159 q19x7f1Part0164 q19x7f1Part0169)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0171 : Tree := (.leaf [o19x5368,
   o19x1350, o19x1174, o19x1352, o19x5244, o19x1129, o19x1130, o19x5247, o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0172 : Tree := (.leaf [o19x1018,o19x1350])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0173 : Tree := (.leaf
    [o19x5368,o19x1350,o19x1174,o19x1352,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0174 : Tree := (.leaf
    [o19x5281,o19x1235,o19x1195,o19x1174,o19x5336,o19x1130,o19x5283,o19x5332,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0175 : Tree := (.split [o19x5291, o19x1122, o19x986,
    o19x5242, o19x5275,
   o19x5248, o19x1347, o19x5378, o19x1323, o19x5254, o19x5276, o19x1357] q19x7f1Part0171
    q19x7f1Part0172 q19x7f1Part0173 q19x7f1Part0174)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0176 : Tree := (.leaf [o19x5291,o19x961,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0177 : Tree := (.leaf [o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0178 : Tree := (.leaf [o19x5291,o19x961,o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0180 : Tree := (.split
    [o19x1018,o19x1350,o19x936,o19x5306,o19x986,o19x956] q19x7f1Part0176 q19x7f1Part0177
    q19x7f1Part0178 q19x7f1Part0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0181 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0182 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0183 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0185 : Tree := (.split
    [o19x1018,o19x1350,o19x5291,o19x961,o19x986,o19x5276,o19x1001] q19x7f1Part0181
    q19x7f1Part0182 q19x7f1Part0183 q19x7f1Part0184)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0186 : Tree := (.leaf [o19x5239, o19x5281, o19x1195,
   o19x1129, o19x1130, o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0187 : Tree := (.leaf
    [o19x1018,o19x936,o19x1130,o19x1537,o19x5342])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0188 : Tree := (.leaf [o19x1018,o19x1350,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0189 : Tree := (.leaf
    [o19x5239,o19x5281,o19x1195,o19x1129,o19x1130,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0190 : Tree := (.split [o19x5291, o19x5319, o19x1235,
    o19x5306, o19x986, o19x5336, o19x5242, o19x5283, o19x970,
   o19x5275, o19x5248, o19x1347, o19x5322, o19x5328] q19x7f1Part0186 q19x7f1Part0187
    q19x7f1Part0188 q19x7f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0191 : Tree := (.split [o19x5318, o19x1227, o19x5372,
    o19x1329, o19x5301, o19x1288, o19x1238, o19x5320,
   o19x5344, o19x5345, o19x5373, o19x1126, o19x1019, o19x1239, o19x5374, o19x1636, o19x1197,
   o19x1332, o19x1199, o19x5347, o19x5334, o19x1137, o19x1265, o19x5375, o19x1342, o19x1412,
   o19x5333, o19x5376, o19x1343, o19x1489, o19x5349, o19x5325, o19x5304, o19x1505, o19x5327,
   o19x1254, o19x5370, o19x5377] q19x7f1Part0175 q19x7f1Part0180 q19x7f1Part0185
    q19x7f1Part0190)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0192 : Tree := (.leaf [o19x811, o19x5132, o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0193 : Tree := (.leaf [o19x5318,o19x5151,o19x5373,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0194 : Tree := (.leaf [o19x5318,o19x5132,o19x5151,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0195 : Tree := (.leaf
    [o19x5132,o19x5373,o19x5243,o19x5275,o19x5375,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0196 : Tree := (.split [o19x1169, o19x1174, o19x1033,
    o19x1228, o19x5247, o19x1137, o19x1644,
   o19x5382, o19x5371, o19x1381, o19x5383, o19x1328] q19x7f1Part0192 q19x7f1Part0193
    q19x7f1Part0194 q19x7f1Part0195)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0197 : Tree := (.leaf [o19x5247, o19x1357])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0198 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0199 : Tree := (.leaf [o19x1238,o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0200 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0201 : Tree := (.split [o19x1018, o19x5318, o19x1288,
    o19x5151, o19x5373, o19x1019, o19x1265, o19x5376,
   o19x5379] q19x7f1Part0197 q19x7f1Part0198 q19x7f1Part0199 q19x7f1Part0200)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0202 : Tree := (.leaf [o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0203 : Tree := (.leaf [o19x1018,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0204 : Tree := (.leaf [o19x1275,o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0205 : Tree := (.leaf [o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0206 : Tree := (.split [o19x5318, o19x1169, o19x1288,
    o19x5151, o19x1033, o19x1228, o19x5247, o19x5384,
   o19x5376, o19x5379, o19x1381, o19x1393, o19x5383] q19x7f1Part0202 q19x7f1Part0203
    q19x7f1Part0204 q19x7f1Part0205)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0207 : Tree := (.leaf [o19x1122, o19x5247, o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0208 : Tree := (.leaf
    [o19x1238,o19x1019,o19x1265,o19x1343,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0209 : Tree := (.leaf [o19x5151,o19x1343,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0210 : Tree := (.leaf [o19x1122,o19x5247,o19x1265,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0211 : Tree := (.split [o19x5318, o19x1169, o19x1288,
    o19x5373, o19x5275, o19x5385, o19x5376, o19x1357,
   o19x5383, o19x5370] q19x7f1Part0207 q19x7f1Part0208 q19x7f1Part0209 q19x7f1Part0210)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0212 : Tree := (.split [o19x1296, o19x5368, o19x5291,
    o19x5154, o19x1329, o19x5136, o19x5301, o19x5344,
   o19x5309, o19x1126, o19x986, o19x1352, o19x5242, o19x5374, o19x1636, o19x938, o19x1199,
   o19x1132, o19x5363, o19x5334, o19x5380, o19x5365, o19x1044, o19x5378, o19x5369, o19x5333,
   o19x5276, o19x1490, o19x5290, o19x5367, o19x5313, o19x1505, o19x5327, o19x1254, o19x5381,
   o19x5377] q19x7f1Part0196 q19x7f1Part0201 q19x7f1Part0206 q19x7f1Part0211)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0213 : Tree := (.leaf [o19x1003, o19x827, o19x5310, o19x5289,
    o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0214 : Tree := (.leaf
    [o19x986,o19x1636,o19x938,o19x1222,o19x5334,o19x5386,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0215 : Tree := (.leaf
    [o19x986,o19x1003,o19x938,o19x1222,o19x5334,o19x5310,o19x5386,o19x5289,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0216 : Tree := (.leaf [o19x5387,o19x5292,o19x1222,o19x5289])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0217 : Tree := (.split [o19x5132, o19x1227, o19x5301,
    o19x1174,
   o19x1129, o19x1198, o19x1132, o19x5246, o19x1143, o19x5359, o19x5252, o19x5365, o19x5254,
   o19x5311, o19x1412, o19x1151, o19x1213, o19x1183, o19x1252, o19x1209, o19x1470, o19x5304,
   o19x1219, o19x1165] q19x7f1Part0213 q19x7f1Part0214 q19x7f1Part0215 q19x7f1Part0216)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0218 : Tree := (.leaf [o19x986, o19x1174,
   o19x5254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0219 : Tree := (.leaf [o19x5345,o19x5336,o19x5374,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0220 : Tree := (.leaf
    [o19x5301,o19x5345,o19x986,o19x5336,o19x5374])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0221 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0222 : Tree := (.split [o19x5318, o19x1227, o19x1235,
    o19x1288, o19x1238, o19x5320, o19x5306, o19x1019,
   o19x1636, o19x1129, o19x5347, o19x5334, o19x1537, o19x1265, o19x1412, o19x1248, o19x1359,
   o19x5325, o19x5304, o19x1505, o19x1254, o19x1219, o19x5328] q19x7f1Part0218 q19x7f1Part0219
    q19x7f1Part0220 q19x7f1Part0221)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0223 : Tree := (.leaf [o19x5132,
   o19x5362, o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0224 : Tree := (.leaf [o19x5318,o19x1235,o19x1238,o19x1019])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0225 : Tree := (.leaf
    [o19x5318,o19x1238,o19x5362,o19x1336,o19x5381])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0226 : Tree := (.leaf [o19x5318,o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0227 : Tree := (.split [o19x5154, o19x5301, o19x5320,
    o19x5345, o19x986, o19x1174, o19x1636, o19x1129, o19x938,
   o19x1222, o19x5334, o19x1265, o19x5359, o19x5365, o19x5254, o19x1412, o19x5376, o19x1151,
   o19x1359, o19x5325, o19x1470, o19x5304, o19x5327, o19x1254, o19x1219] q19x7f1Part0223
    q19x7f1Part0224 q19x7f1Part0225 q19x7f1Part0226)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0228 : Tree := (.leaf [o19x5132, o19x1227, o19x1143,
    o19x5254, o19x1155,
   o19x1213, o19x1470, o19x5289, o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0229 : Tree := (.leaf
    [o19x5318,o19x5238,o19x1235,o19x1288,o19x5306,o19x1636,o19x5334,o19x1265,o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0230 : Tree := (.leaf [o19x5318, o19x1227, o19x5301,
    o19x5320, o19x1636, o19x5334, o19x1265, o19x5254,
   o19x1470, o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0231 : Tree := (.leaf [o19x5238, o19x5306, o19x1265,
    o19x1143, o19x5330, o19x5296, o19x1155, o19x1470,
   o19x1564, o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0232 : Tree := (.split [o19x1169, o19x5299, o19x1238,
    o19x5387, o19x5292, o19x1174, o19x1129, o19x1198,
   o19x1222, o19x5246, o19x1135, o19x1537, o19x1412, o19x1248, o19x1151, o19x1359, o19x5325,
   o19x1219, o19x5388, o19x5298] q19x7f1Part0228 q19x7f1Part0229 q19x7f1Part0230
    q19x7f1Part0231)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0233 : Tree := (.split [o19x5239, o19x5291, o19x5281,
    o19x1122, o19x1195, o19x1126, o19x1239, o19x5242,
   o19x5243, o19x5244, o19x1130, o19x5283, o19x1332, o19x5363, o19x5247, o19x5275, o19x5248,
   o19x1137, o19x5286, o19x1216, o19x1347, o19x5332, o19x5333, o19x1205, o19x1247, o19x5276,
   o19x5290, o19x5288, o19x1160, o19x5370] q19x7f1Part0217 q19x7f1Part0222 q19x7f1Part0227
    q19x7f1Part0232)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0234 : Tree := (.split [o19x5280, o19x5278, o19x1120,
    o19x5265, o19x5240, o19x5360, o19x1176, o19x1036,
   o19x5295, o19x1306, o19x5245, o19x1291, o19x5348, o19x5268, o19x1145, o19x5297, o19x5287,
   o19x1202, o19x5256, o19x1150, o19x5361, o19x1368, o19x1499, o19x1214, o19x5312, o19x1310,
   o19x5350, o19x1315, o19x1164] q19x7f1Part0170 q19x7f1Part0191 q19x7f1Part0212
    q19x7f1Part0233)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0235 : Tree := (.leaf [o19x5263, o19x840, o19x5209, o19x1440,
   o19x5336, o19x1063, o19x1137, o19x5271, o19x5397, o19x1606])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0236 : Tree := (.leaf [o19x5263, o19x840, o19x5209,
    o19x1606])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0237 : Tree := (.leaf [o19x1281,o19x1421,o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0238 : Tree := (.leaf [o19x840,o19x5209,o19x5271])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0239 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0240 : Tree := (.split [o19x1387, o19x1388, o19x5265,
    o19x5282, o19x1239, o19x5336, o19x1063, o19x5398,
   o19x5399, o19x1391, o19x5397, o19x1413] q19x7f1Part0236 q19x7f1Part0237 q19x7f1Part0238
    q19x7f1Part0239)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0241 : Tree := (.leaf [o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0242 : Tree := (.leaf [o19x5336,o19x1063])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0243 : Tree := (.leaf [o19x5278,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0244 : Tree := (.leaf [o19x5336,o19x1063,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0245 : Tree := (.split
    [o19x5263,o19x840,o19x5209,o19x5282,o19x5247,o19x1137,o19x5271] q19x7f1Part0241
    q19x7f1Part0242 q19x7f1Part0243 q19x7f1Part0244)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0246 : Tree := (.leaf [o19x840, o19x1137])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0247 : Tree := (.leaf [o19x1282,o19x1413])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0248 : Tree := (.leaf [o19x840,o19x1137])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0249 : Tree := (.leaf [o19x5400])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0250 : Tree := (.split [o19x5263, o19x5209, o19x1440,
    o19x5282, o19x5336, o19x1063, o19x1390, o19x5271,
   o19x5397, o19x1606] q19x7f1Part0246 q19x7f1Part0247 q19x7f1Part0248 q19x7f1Part0249)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0251 : Tree := (.split [o19x5239, o19x1188, o19x5315,
    o19x5264, o19x5319,
   o19x1287, o19x1058, o19x5240, o19x1172, o19x1126, o19x5292, o19x5243, o19x1176, o19x5395,
   o19x1061, o19x1130, o19x5283, o19x5245, o19x891, o19x5275, o19x1596, o19x1135, o19x1537,
   o19x1379, o19x1141, o19x5303, o19x5253, o19x5205, o19x5356, o19x1149, o19x1527, o19x1233,
   o19x1382, o19x1384, o19x1160, o19x5396] q19x7f1Part0235 q19x7f1Part0240 q19x7f1Part0245
    q19x7f1Part0250)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0252 : Tree := (.leaf [o19x1135, o19x5397, o19x5294,
    o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0253 : Tree := (.leaf [o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0254 : Tree := (.leaf [o19x1080,o19x1135,o19x1203])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0255 : Tree := (.leaf
    [o19x5189,o19x1080,o19x1135,o19x5397,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0256 : Tree := (.split [o19x5315, o19x1537, o19x1580,
    o19x5286, o19x5205, o19x5356, o19x1527, o19x1160] q19x7f1Part0252 q19x7f1Part0253
    q19x7f1Part0254 q19x7f1Part0255)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0257 : Tree := (.leaf [o19x5315,
   o19x5286, o19x1203, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0258 : Tree := (.leaf
    [o19x5203,o19x5315,o19x1092,o19x1527,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0259 : Tree := (.leaf
    [o19x1092,o19x5268,o19x5286,o19x1203,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0260 : Tree := (.leaf
    [o19x5315,o19x5404,o19x1527,o19x5294,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0261 : Tree := (.split [o19x1275, o19x1395, o19x1080,
    o19x5335, o19x1137, o19x5403, o19x5356] q19x7f1Part0257 q19x7f1Part0258 q19x7f1Part0259
    q19x7f1Part0260)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0262 : Tree := (.leaf [o19x5356, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0263 : Tree := (.leaf [o19x1238,o19x5335,o19x5356,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0264 : Tree := (.leaf [o19x1238,o19x5352,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0265 : Tree := (.leaf [o19x5315,o19x5356,o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0266 : Tree := (.split [o19x1275, o19x1080, o19x1137,
    o19x1537, o19x5268, o19x5403, o19x5286, o19x1203] q19x7f1Part0262 q19x7f1Part0263
    q19x7f1Part0264 q19x7f1Part0265)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0267 : Tree := (.leaf [o19x5189,
   o19x5397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0268 : Tree := (.leaf [o19x5189,o19x1384,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0269 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0270 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0271 : Tree := (.split [o19x5315, o19x1080, o19x1537,
    o19x1580, o19x5356, o19x5405, o19x5294] q19x7f1Part0267 q19x7f1Part0268 q19x7f1Part0269
    q19x7f1Part0270)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0272 : Tree := (.split [o19x967, o19x5239, o19x1281,
    o19x5265, o19x5319, o19x1287, o19x1235, o19x1397,
   o19x5282, o19x1172, o19x5308, o19x1239, o19x5353, o19x1130, o19x1063, o19x1114, o19x5398,
   o19x5399, o19x5401, o19x1596, o19x5248, o19x1391, o19x5321, o19x1216, o19x5253, o19x1401,
   o19x1402, o19x1413, o19x5354, o19x5402, o19x1551, o19x1553, o19x1301, o19x5314] q19x7f1Part0256
    q19x7f1Part0261 q19x7f1Part0266 q19x7f1Part0271)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0273 : Tree := (.leaf [o19x5209, o19x1188, o19x828, o19x1596,
    o19x5287,
   o19x1183, o19x5289, o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0274 : Tree := (.leaf
    [o19x1281,o19x5353,o19x1063,o19x1596,o19x5287])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0275 : Tree := (.leaf
    [o19x1281,o19x1169,o19x5300,o19x1036,o19x5287])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0276 : Tree := (.leaf
    [o19x1188,o19x5315,o19x1281,o19x1063,o19x828,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0277 : Tree := (.split [o19x840, o19x5278, o19x5264,
    o19x5305,
   o19x1126, o19x1061, o19x5247, o19x1135, o19x1137, o19x5249, o19x5256, o19x5307, o19x1151,
   o19x5406, o19x1219, o19x1584] q19x7f1Part0273 q19x7f1Part0274 q19x7f1Part0275
    q19x7f1Part0276)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0278 : Tree := (.leaf [o19x5305, o19x1063, o19x5247,
    o19x1596, o19x1135,
   o19x1145, o19x5356, o19x1150, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0279 : Tree := (.leaf
    [o19x1275,o19x1397,o19x1238,o19x1063,o19x1596,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0280 : Tree := (.leaf
    [o19x1275,o19x1397,o19x1238,o19x1036,o19x1063,o19x5247,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0281 : Tree := (.leaf
    [o19x1397,o19x1063,o19x1596,o19x1135,o19x1391,o19x5356,o19x1527,o19x1151])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0282 : Tree := (.split [o19x967, o19x5278, o19x1281,
    o19x1235, o19x1172, o19x5353, o19x1137, o19x5268,
   o19x1202, o19x5256, o19x1401] q19x7f1Part0278 q19x7f1Part0279 q19x7f1Part0280
    q19x7f1Part0281)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0283 : Tree := (.leaf [o19x840, o19x1061, o19x5249])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0284 : Tree := (.leaf [o19x967,o19x1235,o19x5330])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0285 : Tree := (.leaf [o19x5245,o19x1132,o19x5249,o19x5407])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0286 : Tree := (.leaf
    [o19x1063,o19x5245,o19x1132,o19x5249,o19x1527,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0287 : Tree := (.split [o19x5278, o19x1281, o19x1192,
    o19x1169, o19x1238, o19x1126, o19x1036, o19x1332,
   o19x5247, o19x1135, o19x1137, o19x5268, o19x1145, o19x5287, o19x1202, o19x5256, o19x1149,
   o19x1150, o19x1151, o19x5276, o19x1219] q19x7f1Part0283 q19x7f1Part0284 q19x7f1Part0285
    q19x7f1Part0286)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0288 : Tree := (.leaf [o19x840, o19x5278, o19x1188, o19x1387,
    o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0289 : Tree := (.leaf [o19x967,o19x5315,o19x1397,o19x1203])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0290 : Tree := (.leaf [o19x840,o19x5278,o19x5256])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0291 : Tree := (.leaf
    [o19x840,o19x1188,o19x1387,o19x1388,o19x5397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0292 : Tree := (.split [o19x5264, o19x1281, o19x1172,
    o19x5305, o19x1126, o19x5353, o19x1063, o19x5398,
   o19x5245, o19x1596, o19x1135, o19x1145, o19x5205, o19x5356, o19x1527, o19x1151, o19x5406,
   o19x5294] q19x7f1Part0288 q19x7f1Part0289 q19x7f1Part0290 q19x7f1Part0291)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0293 : Tree := (.split [o19x5239, o19x1120, o19x5265,
    o19x5319, o19x5282, o19x5240, o19x5292, o19x1239,
   o19x5243, o19x1176, o19x1130, o19x5283, o19x5399, o19x5284, o19x5275, o19x1537, o19x1141,
   o19x1223, o19x1226, o19x5286, o19x1216, o19x5253, o19x1422, o19x1412, o19x1205, o19x1248,
   o19x1413, o19x1160, o19x1257, o19x1415] q19x7f1Part0277 q19x7f1Part0282 q19x7f1Part0287
    q19x7f1Part0292)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0294 : Tree := (.leaf [o19x5218, o19x5263, o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0295 : Tree := (.leaf [o19x5218,o19x5189,o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0296 : Tree := (.leaf [o19x5218,o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0297 : Tree := (.leaf [o19x5218,o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0298 : Tree := (.split [o19x1188, o19x5319, o19x1440,
    o19x1176, o19x828, o19x891, o19x1337, o19x5410, o19x1149,
   o19x5400, o19x1384, o19x1160] q19x7f1Part0294 q19x7f1Part0295 q19x7f1Part0296
    q19x7f1Part0297)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0299 : Tree := (.leaf [o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0300 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0301 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0302 : Tree := (.leaf [o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0303 : Tree := (.split
    [o19x5218,o19x967,o19x5239,o19x1235,o19x1397] q19x7f1Part0299 q19x7f1Part0300
    q19x7f1Part0301 q19x7f1Part0302)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0304 : Tree := (.leaf [o19x1188, o19x1440, o19x1149,
    o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0305 : Tree := (.leaf [o19x967,o19x5189,o19x1397,o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0306 : Tree := (.leaf [o19x5286,o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0307 : Tree := (.leaf [o19x5218,o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0308 : Tree := (.split [o19x5239, o19x1281, o19x5319,
    o19x5411, o19x5243, o19x1176, o19x1130, o19x5248,
   o19x1413, o19x1384] q19x7f1Part0304 q19x7f1Part0305 q19x7f1Part0306 q19x7f1Part0307)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0309 : Tree := (.leaf [o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0310 : Tree := (.leaf [o19x967,o19x1397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0311 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0312 : Tree := (.leaf [o19x5237,o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0313 : Tree := (.split
    [o19x5218,o19x5189,o19x5239,o19x1440,o19x5411,o19x5243,o19x5410] q19x7f1Part0309
    q19x7f1Part0310 q19x7f1Part0311 q19x7f1Part0312)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0314 : Tree := (.split [o19x1387, o19x1388, o19x5315,
    o19x5264, o19x1287, o19x1058, o19x5282, o19x1172,
   o19x1282, o19x5292, o19x1239, o19x5336, o19x1063, o19x1420, o19x1421, o19x1114, o19x5398,
   o19x5245, o19x5408, o19x5399, o19x5275, o19x1596, o19x1135, o19x1537, o19x1391, o19x1223,
   o19x1580, o19x1067, o19x1216, o19x5253, o19x1411, o19x5174, o19x5205, o19x5356, o19x5397,
   o19x1422, o19x1402, o19x5405, o19x5409, o19x5294, o19x5314, o19x1393, o19x5396] q19x7f1Part0298
    q19x7f1Part0303 q19x7f1Part0308 q19x7f1Part0313)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0315 : Tree := (.split [o19x1191, o19x5238, o19x5281,
    o19x1362, o19x1195, o19x5360, o19x5306, o19x1363,
   o19x5242, o19x1228, o19x1197, o19x1306, o19x1198, o19x5246, o19x5296, o19x5332, o19x5389,
   o19x5390, o19x5366, o19x5257, o19x5338, o19x5391, o19x5293, o19x1359, o19x1155, o19x1370,
   o19x5392, o19x5339, o19x5325, o19x5290, o19x1311, o19x1595, o19x1372, o19x1165, o19x5388,
   o19x5393, o19x5394, o19x1167] q19x7f1Part0251 q19x7f1Part0272 q19x7f1Part0293
    q19x7f1Part0314)
/-- Generated certificate helper. -/
noncomputable def q19x7f1Part0316 : Tree := (.split [] q19x7f1Part0080 q19x7f1Part0149
    q19x7f1Part0234 q19x7f1Part0315)

/-- Generated certificate tree. -/
noncomputable def q19x7f1 : Tree := q19x7f1Part0316
theorem okq19x7f1 : (covered 19 dirs19 (3, 3, 5) (-1, 0, 0) (0, 1, 1) q19x7f1 |||
  (sunMask% [
      "8z193/10001z10/1z53/8z25/10001z20/109z76/10040034z17/2az11/34002z18/20300038z8",
      "9/2z123/8400182z11/104z75/41z33/3az13/4c0060000000120511z124/8z48/700000000030",
      "006524000004z137/8z218/e080000000008041z31/2801000000002z44/4z21/8cz14/3001c00",
      "0000060104z79/88z14/1z91/1140000001z70/10048024z18/8z35/8z69/8z137/8z116/1z52/",
      "10044z63/8z56/800000840000021000000008008z28/2z13/42408z82/cz10/2z22/cz22/4280",
      "1z58/1z21/201c01808090a2z394/40230061z21/210600048z41/28001z62/800000001004002",
      "4z18/8z127/3000212102000cz110/430400009820000400000010404z58/200008000001z18/4",
      "502z11/8c4003z15/cz10/1944z121/8z22/800801z25/52z12/66200c0008z194/60001000000",
      "0428z17/5000008002z98/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
