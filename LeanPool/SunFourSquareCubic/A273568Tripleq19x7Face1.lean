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
noncomputable def q19x7f1_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0001 : Tree := (.leaf [o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0003 : Tree := (.leaf [o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0004 : Tree := (.split [o19x811, o19x1188, o19x5273]
    q19x7f1_part_0000 q19x7f1_part_0001 q19x7f1_part_0002 q19x7f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0005 : Tree := (.leaf [o19x811,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0006 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0007 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0008 : Tree := (.leaf [o19x5278,o19x5273])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0009 : Tree := (.split
    [o19x1188,o19x1195,o19x5274,o19x5275,o19x5276,o19x5277] q19x7f1_part_0005 q19x7f1_part_0006
    q19x7f1_part_0007 q19x7f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0010 : Tree := (.leaf [o19x5274])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0011 : Tree := (.leaf [o19x1195,o19x5274,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0012 : Tree := (.leaf [o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0013 : Tree := (.leaf [o19x1195,o19x5274,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0014 : Tree := (.split [o19x811,o19x1188,o19x5276]
    q19x7f1_part_0010 q19x7f1_part_0011 q19x7f1_part_0012 q19x7f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0015 : Tree := (.leaf [o19x1188,o19x5273,o19x1195,o19x5279])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0016 : Tree := (.split [o19x5263,
    o19x840, o19x5209, o19x1005, o19x5154, o19x5264, o19x5265, o19x1169, o19x1362, o19x5169,
    o19x1172, o19x5266, o19x1176, o19x1061, o19x1003, o19x828, o19x891, o19x5267, o19x1180,
    o19x1181, o19x5268, o19x5269, o19x5270, o19x5175, o19x1613, o19x5271, o19x1605, o19x1183,
    o19x5272, o19x1595] q19x7f1_part_0004 q19x7f1_part_0009 q19x7f1_part_0014 q19x7f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0017 : Tree := (.leaf [o19x5154, o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0018 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0019 : Tree := (.leaf [o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0020 : Tree := (.leaf [o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0021 : Tree := (.split [o19x5263, o19x5209, o19x5264,
    o19x1061, o19x1003, o19x5175,
   o19x5144, o19x5276, o19x1183, o19x5289] q19x7f1_part_0017 q19x7f1_part_0018 q19x7f1_part_0019
    q19x7f1_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0022 : Tree := (.leaf [o19x840,
   o19x1223, o19x1183, o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0023 : Tree := (.leaf
    [o19x5238,o19x5295,o19x1222,o19x1223,o19x5296,o19x5297,o19x1247,o19x5290,o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0024 : Tree := (.leaf
    [o19x840,o19x5299,o19x5295,o19x5297,o19x1213,o19x1183,o19x5290,o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0025 : Tree := (.leaf [o19x840, o19x5238, o19x1238, o19x1223,
    o19x5296, o19x1226, o19x1248, o19x1183, o19x5290,
   o19x5298])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0026 : Tree := (.split [o19x5291, o19x5292, o19x1412,
    o19x5293, o19x5294, o19x5289, o19x1219] q19x7f1_part_0022 q19x7f1_part_0023 q19x7f1_part_0024
    q19x7f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0027 : Tree := (.leaf [o19x5301, o19x5302, o19x827, o19x5303,
    o19x5175,
   o19x1457])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0028 : Tree := (.leaf
    [o19x5301,o19x5292,o19x5297,o19x1412,o19x5290,o19x1219])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0029 : Tree := (.leaf
    [o19x5301,o19x827,o19x5175,o19x1412,o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0030 : Tree := (.leaf [o19x5292,o19x5302,o19x5303,o19x5175])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0031 : Tree := (.split [o19x840, o19x5291, o19x5299,
    o19x5300, o19x5295, o19x1003, o19x1291, o19x5276,
   o19x1213, o19x1183, o19x5289] q19x7f1_part_0027 q19x7f1_part_0028 q19x7f1_part_0029
    q19x7f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0032 : Tree := (.leaf [o19x5263, o19x5209, o19x5305,
    o19x5175, o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0033 : Tree := (.leaf
    [o19x5238,o19x1362,o19x5305,o19x1412,o19x1248,o19x1219])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0034 : Tree := (.leaf [o19x5291,o19x5302,o19x5175,o19x1412])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0035 : Tree := (.leaf
    [o19x5263,o19x5209,o19x1362,o19x5305,o19x5306,o19x5175,o19x5307,o19x1557])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0036 : Tree := (.split [o19x840, o19x5264, o19x5300,
    o19x1061, o19x5303, o19x1183, o19x5290, o19x5289] q19x7f1_part_0032 q19x7f1_part_0033
    q19x7f1_part_0034 q19x7f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0037 : Tree := (.split [o19x5280, o19x5278, o19x5132,
    o19x5281, o19x5265, o19x1192, o19x1169, o19x1195,
   o19x5282, o19x1174, o19x1176, o19x1197, o19x1036, o19x5283, o19x1198, o19x5284, o19x5275,
   o19x1537, o19x5285, o19x5268, o19x5286, o19x5287, o19x1202, o19x1422, o19x1205, o19x1252,
   o19x1209, o19x5288] q19x7f1_part_0021 q19x7f1_part_0026 q19x7f1_part_0031 q19x7f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0038 : Tree := (.leaf [o19x1362, o19x828,
   o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0039 : Tree := (.leaf [o19x5312,o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0040 : Tree := (.leaf [o19x1362,o19x1035,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0041 : Tree := (.leaf [o19x1362,o19x828])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0042 : Tree := (.split [o19x5263, o19x811, o19x1188,
    o19x5301, o19x5270] q19x7f1_part_0038 q19x7f1_part_0039 q19x7f1_part_0040 q19x7f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0043 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0044 : Tree := (.leaf [o19x5281,o19x1412,o19x1209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0045 : Tree := (.leaf [o19x1296,o19x5281,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0046 : Tree := (.leaf [o19x5281,o19x5302,o19x1209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0047 : Tree := (.split
    [o19x811,o19x1195,o19x5301,o19x5295,o19x1537,o19x5312,o19x5288] q19x7f1_part_0043
    q19x7f1_part_0044 q19x7f1_part_0045 q19x7f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0048 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0049 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0050 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0051 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0052 : Tree := (.split [o19x811, o19x1188, o19x5301,
    o19x5295, o19x1035, o19x5312, o19x5313, o19x5304] q19x7f1_part_0048 q19x7f1_part_0049
    q19x7f1_part_0050 q19x7f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0053 : Tree := (.leaf [o19x1188,
   o19x1362])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0054 : Tree := (.leaf [o19x5281,o19x5301])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0055 : Tree := (.leaf [o19x5301,o19x5312])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0056 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0057 : Tree := (.split [o19x5263, o19x5209, o19x1195,
    o19x5274, o19x1537, o19x1209, o19x5288] q19x7f1_part_0053 q19x7f1_part_0054 q19x7f1_part_0055
    q19x7f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0058 : Tree := (.split [o19x840, o19x5280, o19x5278,
    o19x5132, o19x5291, o19x5154, o19x5265, o19x1169,
   o19x5308, o19x5309, o19x1174, o19x1003, o19x5283, o19x827, o19x891, o19x5275, o19x5310,
   o19x5268, o19x5175, o19x5287, o19x5144, o19x1202, o19x5311, o19x5276, o19x1214, o19x1370,
   o19x1183] q19x7f1_part_0042 q19x7f1_part_0047 q19x7f1_part_0052 q19x7f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0059 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0060 : Tree := (.leaf [o19x5281])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0061 : Tree := (.leaf [o19x1003])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0062 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0063 : Tree := (.split [o19x5315, o19x1362,
   o19x5316, o19x5279] q19x7f1_part_0059 q19x7f1_part_0060 q19x7f1_part_0061 q19x7f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0064 : Tree := (.leaf [o19x1472])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0065 : Tree := (.leaf [o19x5278,o19x1472])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0066 : Tree := (.leaf [o19x5278,o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0067 : Tree := (.leaf [o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0068 : Tree := (.split [o19x5281,o19x1362,o19x5305]
    q19x7f1_part_0064 q19x7f1_part_0065 q19x7f1_part_0066 q19x7f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0069 : Tree := (.leaf [o19x5279])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0070 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0071 : Tree := (.leaf [o19x5278])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0073 : Tree := (.split [o19x5281,o19x1290,o19x1169,o19x1362]
    q19x7f1_part_0069 q19x7f1_part_0070 q19x7f1_part_0071 q19x7f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0074 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0077 : Tree := (.leaf [o19x814])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0078 : Tree := (.split [o19x5315,o19x5281,o19x1362,o19x1596]
    q19x7f1_part_0074 q19x7f1_part_0075 q19x7f1_part_0076 q19x7f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0079 : Tree := (.split [o19x5263, o19x840, o19x1191,
    o19x5209, o19x1188, o19x5264, o19x1195, o19x5169,
   o19x5274, o19x1172, o19x5300, o19x1176, o19x1197, o19x828, o19x891, o19x5275, o19x1537,
   o19x5175, o19x5271, o19x1557, o19x5290, o19x5288, o19x5314] q19x7f1_part_0063 q19x7f1_part_0068
    q19x7f1_part_0073 q19x7f1_part_0078)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0080 : Tree := (.split [o19x5239, o19x1120, o19x1122,
    o19x5240, o19x1124, o19x5241, o19x1126,
    o19x5242, o19x5243, o19x5244, o19x1129, o19x1130, o19x1131, o19x5245, o19x1132, o19x5246,
    o19x5247, o19x1135, o19x5248, o19x1137, o19x5249, o19x1320, o19x5250, o19x5251, o19x1141,
    o19x1143, o19x5252, o19x1145, o19x5253, o19x5254, o19x5255, o19x1147, o19x5256, o19x1149,
    o19x1150, o19x5257, o19x5258, o19x1151, o19x5259, o19x5260, o19x1155, o19x1160, o19x1161,
    o19x1162, o19x1164, o19x1165, o19x5261, o19x1584, o19x1167, o19x5262] q19x7f1_part_0016
    q19x7f1_part_0037 q19x7f1_part_0058 q19x7f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0081 : Tree := (.leaf [o19x1281, o19x1135])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0082 : Tree := (.leaf [o19x1281,o19x1505])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0083 : Tree := (.leaf [o19x1288,o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0084 : Tree := (.leaf [o19x1281,o19x5293])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0085 : Tree := (.split [o19x5240, o19x1036, o19x5245,
    o19x5247, o19x5275,
   o19x1145, o19x1202, o19x1359, o19x1564] q19x7f1_part_0081 q19x7f1_part_0082 q19x7f1_part_0083
    q19x7f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0086 : Tree := (.leaf [o19x5247, o19x1145, o19x1202])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0087 : Tree := (.leaf [o19x5227,o19x1329,o19x1310])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0088 : Tree := (.leaf [o19x1329,o19x1104,o19x1291,o19x1202])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0089 : Tree := (.leaf [o19x1104,o19x5335])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0090 : Tree := (.split [o19x1281, o19x1275, o19x1397,
    o19x1288, o19x1036, o19x5295, o19x5334, o19x1294,
   o19x1301] q19x7f1_part_0086 q19x7f1_part_0087 q19x7f1_part_0088 q19x7f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0091 : Tree := (.leaf [o19x938, o19x5247, o19x1359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0092 : Tree := (.leaf [o19x1290,o19x1329,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0093 : Tree := (.leaf [o19x1227,o19x1329,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0094 : Tree := (.leaf [o19x1281,o19x938,o19x5247,o19x1359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0095 : Tree := (.split [o19x5240, o19x1288, o19x5336,
    o19x1036, o19x5245, o19x1291, o19x5275, o19x5334,
   o19x1145, o19x1202] q19x7f1_part_0091 q19x7f1_part_0092 q19x7f1_part_0093 q19x7f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0096 : Tree := (.leaf [o19x5240, o19x1036, o19x5247,
    o19x5293])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0097 : Tree := (.leaf [o19x1036,o19x1104,o19x5334])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0098 : Tree := (.leaf
    [o19x5240,o19x1036,o19x5247,o19x5334,o19x1505])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0099 : Tree := (.leaf [o19x1080,o19x1114,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0100 : Tree := (.split [o19x1281, o19x1275, o19x1397,
    o19x5275, o19x1202, o19x5338, o19x1359, o19x5339] q19x7f1_part_0096 q19x7f1_part_0097
    q19x7f1_part_0098 q19x7f1_part_0099)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0101 : Tree := (.split [o19x967, o19x5239, o19x5278,
    o19x1263, o19x1120, o19x5238,
   o19x5281, o19x5282, o19x1537, o19x1265, o19x5329, o19x5330, o19x5268, o19x5296, o19x5286,
   o19x5331, o19x5332, o19x5333] q19x7f1_part_0085 q19x7f1_part_0090 q19x7f1_part_0095
    q19x7f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0102 : Tree := (.leaf [o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0103 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0104 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0105 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0106 : Tree := (.split [o19x1296, o19x1290, o19x936,
   o19x5344, o19x1301] q19x7f1_part_0102 q19x7f1_part_0103 q19x7f1_part_0104 q19x7f1_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0107 : Tree := (.leaf [o19x1018,o19x1296,o19x5213,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0108 : Tree := (.leaf [o19x1018,o19x1296,o19x936,o19x5345])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0109 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0110 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0111 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0112 : Tree := (.leaf [o19x1102,o19x5346,o19x1596,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0113 : Tree := (.split [o19x5203,o19x1557,o19x1301]
    q19x7f1_part_0109 q19x7f1_part_0110 q19x7f1_part_0111 q19x7f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0114 : Tree := (.split [o19x967, o19x5280, o19x5239,
    o19x1220, o19x1120, o19x5238, o19x5227, o19x1281,
   o19x1275, o19x1287, o19x1397, o19x1288, o19x1104, o19x5335, o19x5340, o19x5334, o19x5215,
   o19x5296, o19x5341, o19x5257, o19x5342, o19x5343] q19x7f1_part_0106 q19x7f1_part_0107
    q19x7f1_part_0108 q19x7f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0115 : Tree := (.leaf [o19x5281, o19x5332, o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0116 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0117 : Tree := (.leaf [o19x1018,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0118 : Tree := (.leaf [o19x5281,o19x936,o19x5296])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0119 : Tree := (.split [o19x5239, o19x5240, o19x5351,
    o19x5345, o19x1537, o19x5329,
   o19x1145] q19x7f1_part_0115 q19x7f1_part_0116 q19x7f1_part_0117 q19x7f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0120 : Tree := (.leaf [o19x1018,o19x1296,o19x936,o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0121 : Tree := (.leaf [o19x1018,o19x1227,o19x936,o19x1489])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0122 : Tree := (.leaf [o19x5281,
   o19x1281, o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0123 : Tree := (.leaf [o19x1018,o19x5340])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0124 : Tree := (.leaf [o19x1018,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0125 : Tree := (.leaf [o19x5281,o19x1281,o19x5340])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0126 : Tree := (.split [o19x5239, o19x5227, o19x1397,
    o19x936, o19x1036, o19x1104, o19x1644] q19x7f1_part_0122 q19x7f1_part_0123 q19x7f1_part_0124
    q19x7f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0127 : Tree := (.split [o19x967, o19x5280, o19x5278,
    o19x1120, o19x1290, o19x1279, o19x1329, o19x1288,
   o19x5344, o19x5336, o19x5295, o19x1199, o19x5245, o19x970, o19x1291, o19x5347, o19x5334,
   o19x1265, o19x5348, o19x5337, o19x5333, o19x5342, o19x1368, o19x5349, o19x1294, o19x1310,
   o19x5350, o19x1505] q19x7f1_part_0119 q19x7f1_part_0120 q19x7f1_part_0121 q19x7f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0128 : Tree := (.leaf [o19x5278, o19x1063,
   o19x5335, o19x5339])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0129 : Tree := (.leaf
    [o19x5227,o19x5355,o19x1063,o19x5335,o19x5334,o19x1547])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0130 : Tree := (.leaf [o19x5278,o19x5335,o19x5334])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0131 : Tree := (.leaf [o19x5308,o19x1063,o19x5335,o19x5356])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0132 : Tree := (.split [o19x5281, o19x5353, o19x1080,
    o19x1114, o19x1596, o19x5268,
   o19x5286, o19x5332, o19x1402, o19x5338, o19x5354, o19x1370] q19x7f1_part_0128 q19x7f1_part_0129
    q19x7f1_part_0130 q19x7f1_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0133 : Tree := (.leaf [o19x5281, o19x5286, o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0134 : Tree := (.leaf [o19x1102,o19x5346,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0135 : Tree := (.leaf [o19x1220,o19x1102,o19x5344])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0136 : Tree := (.leaf [o19x1102,o19x5359,o19x1595])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0137 : Tree := (.split [o19x5203, o19x5227, o19x5353,
    o19x5355, o19x5335, o19x1596, o19x5334, o19x5215,
   o19x5356, o19x5357, o19x1547, o19x1402, o19x5358] q19x7f1_part_0133 q19x7f1_part_0134
    q19x7f1_part_0135 q19x7f1_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0138 : Tree := (.leaf [o19x1036, o19x1537, o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0139 : Tree := (.leaf [o19x1288,o19x1596,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0140 : Tree := (.leaf [o19x1290,o19x1288,o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0141 : Tree := (.leaf [o19x1596,o19x5332,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0142 : Tree := (.split [o19x5278, o19x5227, o19x5281,
    o19x5335, o19x5334, o19x5268, o19x5286, o19x1505] q19x7f1_part_0138 q19x7f1_part_0139
    q19x7f1_part_0140 q19x7f1_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0143 : Tree := (.leaf [o19x5308, o19x5355, o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0144 : Tree := (.leaf [o19x5203,o19x5355])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0145 : Tree := (.leaf [o19x5203,o19x5355,o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0146 : Tree := (.leaf [o19x5203,o19x5308,o19x5355])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0147 : Tree := (.split [o19x5281, o19x1287, o19x5353,
    o19x1080, o19x1063, o19x5335, o19x1596, o19x1302,
   o19x5268, o19x5332, o19x5356, o19x1547, o19x1402, o19x5338, o19x5293, o19x1370, o19x5358]
    q19x7f1_part_0143 q19x7f1_part_0144 q19x7f1_part_0145 q19x7f1_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0148 : Tree := (.split [o19x967, o19x5280, o19x5239,
    o19x1120, o19x5238, o19x1281, o19x1275, o19x1397,
   o19x1195, o19x5282, o19x5274, o19x5242, o19x1104, o19x1198, o19x5340, o19x5296, o19x5352,
   o19x1557, o19x1301] q19x7f1_part_0132 q19x7f1_part_0137 q19x7f1_part_0142 q19x7f1_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0149 : Tree := (.split [o19x5317, o19x5318, o19x5265,
    o19x5319, o19x1192, o19x1235, o19x1124, o19x1238,
   o19x5320, o19x5306, o19x1239, o19x1130, o19x5283, o19x1332, o19x1222, o19x5248, o19x1137,
   o19x5321, o19x5297, o19x1216, o19x5322, o19x5323, o19x1203, o19x1412, o19x1150, o19x1247,
   o19x1248, o19x5324, o19x1155, o19x5325, o19x5290, o19x5326, o19x5327, o19x1254, o19x1255,
   o19x5328, o19x1261] q19x7f1_part_0101 q19x7f1_part_0114 q19x7f1_part_0127 q19x7f1_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0150 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0151 : Tree := (.leaf [o19x5239,o19x5281,o19x5333])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0152 : Tree := (.leaf [o19x815,o19x1503])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0153 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0154 : Tree := (.split [o19x811, o19x1296, o19x5368,
    o19x5132, o19x5246, o19x5369, o19x1644, o19x5313] q19x7f1_part_0150 q19x7f1_part_0151
    q19x7f1_part_0152 q19x7f1_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0155 : Tree := (.leaf [o19x1296, o19x5368, o19x5132,
   o19x1143, o19x1337, o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0156 : Tree := (.leaf [o19x5368,o19x5318,o19x5132,o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0157 : Tree := (.leaf [o19x1296,o19x5368,o19x5132,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0158 : Tree := (.leaf
    [o19x5239,o19x5368,o19x5132,o19x1195,o19x1143,o19x1165])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0159 : Tree := (.split [o19x5281, o19x1003, o19x1332,
    o19x938, o19x5334, o19x5252, o19x5369, o19x5333,
   o19x1490, o19x1336, o19x5313, o19x1254, o19x5370] q19x7f1_part_0155 q19x7f1_part_0156
    q19x7f1_part_0157 q19x7f1_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0160 : Tree := (.leaf [o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0161 : Tree := (.leaf [o19x5344,o19x5333,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0162 : Tree := (.leaf [o19x5333,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0163 : Tree := (.leaf [o19x5281,o19x5333,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0164 : Tree := (.split [o19x811, o19x1296, o19x5368,
    o19x5132, o19x5369, o19x1337, o19x1644, o19x5313] q19x7f1_part_0160 q19x7f1_part_0161
    q19x7f1_part_0162 q19x7f1_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0165 : Tree := (.leaf [o19x811, o19x1296, o19x840, o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0166 : Tree := (.leaf
    [o19x1195,o19x1239,o19x5290,o19x5313,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0167 : Tree := (.leaf [o19x811,o19x1296,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0168 : Tree := (.leaf [o19x840,o19x5290])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0169 : Tree := (.split [o19x5239, o19x5132, o19x5281,
    o19x1003, o19x5283, o19x1332, o19x5284, o19x1143,
   o19x5252, o19x5288, o19x1165] q19x7f1_part_0165 q19x7f1_part_0166 q19x7f1_part_0167
    q19x7f1_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0170 : Tree := (.split [o19x5291, o19x5154, o19x1122,
    o19x1169, o19x5301,
   o19x5309, o19x1126, o19x986, o19x1174, o19x5362, o19x5242, o19x5243, o19x5244, o19x1129,
   o19x1130, o19x1199, o19x1132, o19x5363, o19x827, o19x5247, o19x5275, o19x5248, o19x1137,
   o19x5364, o19x5310, o19x5365, o19x1323, o19x5352, o19x5254, o19x5311, o19x5366, o19x1412,
   o19x1151, o19x5276, o19x1183, o19x1470, o19x5367, o19x5304, o19x5327, o19x1001, o19x1328]
    q19x7f1_part_0154 q19x7f1_part_0159 q19x7f1_part_0164 q19x7f1_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0171 : Tree := (.leaf [o19x5368,
   o19x1350, o19x1174, o19x1352, o19x5244, o19x1129, o19x1130, o19x5247, o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0172 : Tree := (.leaf [o19x1018,o19x1350])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0173 : Tree := (.leaf
    [o19x5368,o19x1350,o19x1174,o19x1352,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0174 : Tree := (.leaf
    [o19x5281,o19x1235,o19x1195,o19x1174,o19x5336,o19x1130,o19x5283,o19x5332,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0175 : Tree := (.split [o19x5291, o19x1122, o19x986,
    o19x5242, o19x5275,
   o19x5248, o19x1347, o19x5378, o19x1323, o19x5254, o19x5276, o19x1357] q19x7f1_part_0171
    q19x7f1_part_0172 q19x7f1_part_0173 q19x7f1_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0176 : Tree := (.leaf [o19x5291,o19x961,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0177 : Tree := (.leaf [o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0178 : Tree := (.leaf [o19x5291,o19x961,o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0180 : Tree := (.split
    [o19x1018,o19x1350,o19x936,o19x5306,o19x986,o19x956] q19x7f1_part_0176 q19x7f1_part_0177
    q19x7f1_part_0178 q19x7f1_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0181 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0182 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0183 : Tree := (.leaf [o19x5379])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0185 : Tree := (.split
    [o19x1018,o19x1350,o19x5291,o19x961,o19x986,o19x5276,o19x1001] q19x7f1_part_0181
    q19x7f1_part_0182 q19x7f1_part_0183 q19x7f1_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0186 : Tree := (.leaf [o19x5239, o19x5281, o19x1195,
   o19x1129, o19x1130, o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0187 : Tree := (.leaf
    [o19x1018,o19x936,o19x1130,o19x1537,o19x5342])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0188 : Tree := (.leaf [o19x1018,o19x1350,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0189 : Tree := (.leaf
    [o19x5239,o19x5281,o19x1195,o19x1129,o19x1130,o19x1537])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0190 : Tree := (.split [o19x5291, o19x5319, o19x1235,
    o19x5306, o19x986, o19x5336, o19x5242, o19x5283, o19x970,
   o19x5275, o19x5248, o19x1347, o19x5322, o19x5328] q19x7f1_part_0186 q19x7f1_part_0187
    q19x7f1_part_0188 q19x7f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0191 : Tree := (.split [o19x5318, o19x1227, o19x5372,
    o19x1329, o19x5301, o19x1288, o19x1238, o19x5320,
   o19x5344, o19x5345, o19x5373, o19x1126, o19x1019, o19x1239, o19x5374, o19x1636, o19x1197,
   o19x1332, o19x1199, o19x5347, o19x5334, o19x1137, o19x1265, o19x5375, o19x1342, o19x1412,
   o19x5333, o19x5376, o19x1343, o19x1489, o19x5349, o19x5325, o19x5304, o19x1505, o19x5327,
   o19x1254, o19x5370, o19x5377] q19x7f1_part_0175 q19x7f1_part_0180 q19x7f1_part_0185
    q19x7f1_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0192 : Tree := (.leaf [o19x811, o19x5132, o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0193 : Tree := (.leaf [o19x5318,o19x5151,o19x5373,o19x5275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0194 : Tree := (.leaf [o19x5318,o19x5132,o19x5151,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0195 : Tree := (.leaf
    [o19x5132,o19x5373,o19x5243,o19x5275,o19x5375,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0196 : Tree := (.split [o19x1169, o19x1174, o19x1033,
    o19x1228, o19x5247, o19x1137, o19x1644,
   o19x5382, o19x5371, o19x1381, o19x5383, o19x1328] q19x7f1_part_0192 q19x7f1_part_0193
    q19x7f1_part_0194 q19x7f1_part_0195)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0197 : Tree := (.leaf [o19x5247, o19x1357])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0198 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0199 : Tree := (.leaf [o19x1238,o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0200 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0201 : Tree := (.split [o19x1018, o19x5318, o19x1288,
    o19x5151, o19x5373, o19x1019, o19x1265, o19x5376,
   o19x5379] q19x7f1_part_0197 q19x7f1_part_0198 q19x7f1_part_0199 q19x7f1_part_0200)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0202 : Tree := (.leaf [o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0203 : Tree := (.leaf [o19x1018,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0204 : Tree := (.leaf [o19x1275,o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0205 : Tree := (.leaf [o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0206 : Tree := (.split [o19x5318, o19x1169, o19x1288,
    o19x5151, o19x1033, o19x1228, o19x5247, o19x5384,
   o19x5376, o19x5379, o19x1381, o19x1393, o19x5383] q19x7f1_part_0202 q19x7f1_part_0203
    q19x7f1_part_0204 q19x7f1_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0207 : Tree := (.leaf [o19x1122, o19x5247, o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0208 : Tree := (.leaf
    [o19x1238,o19x1019,o19x1265,o19x1343,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0209 : Tree := (.leaf [o19x5151,o19x1343,o19x5371])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0210 : Tree := (.leaf [o19x1122,o19x5247,o19x1265,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0211 : Tree := (.split [o19x5318, o19x1169, o19x1288,
    o19x5373, o19x5275, o19x5385, o19x5376, o19x1357,
   o19x5383, o19x5370] q19x7f1_part_0207 q19x7f1_part_0208 q19x7f1_part_0209 q19x7f1_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0212 : Tree := (.split [o19x1296, o19x5368, o19x5291,
    o19x5154, o19x1329, o19x5136, o19x5301, o19x5344,
   o19x5309, o19x1126, o19x986, o19x1352, o19x5242, o19x5374, o19x1636, o19x938, o19x1199,
   o19x1132, o19x5363, o19x5334, o19x5380, o19x5365, o19x1044, o19x5378, o19x5369, o19x5333,
   o19x5276, o19x1490, o19x5290, o19x5367, o19x5313, o19x1505, o19x5327, o19x1254, o19x5381,
   o19x5377] q19x7f1_part_0196 q19x7f1_part_0201 q19x7f1_part_0206 q19x7f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0213 : Tree := (.leaf [o19x1003, o19x827, o19x5310, o19x5289,
    o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0214 : Tree := (.leaf
    [o19x986,o19x1636,o19x938,o19x1222,o19x5334,o19x5386,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0215 : Tree := (.leaf
    [o19x986,o19x1003,o19x938,o19x1222,o19x5334,o19x5310,o19x5386,o19x5289,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0216 : Tree := (.leaf [o19x5387,o19x5292,o19x1222,o19x5289])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0217 : Tree := (.split [o19x5132, o19x1227, o19x5301,
    o19x1174,
   o19x1129, o19x1198, o19x1132, o19x5246, o19x1143, o19x5359, o19x5252, o19x5365, o19x5254,
   o19x5311, o19x1412, o19x1151, o19x1213, o19x1183, o19x1252, o19x1209, o19x1470, o19x5304,
   o19x1219, o19x1165] q19x7f1_part_0213 q19x7f1_part_0214 q19x7f1_part_0215 q19x7f1_part_0216)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0218 : Tree := (.leaf [o19x986, o19x1174,
   o19x5254])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0219 : Tree := (.leaf [o19x5345,o19x5336,o19x5374,o19x5337])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0220 : Tree := (.leaf
    [o19x5301,o19x5345,o19x986,o19x5336,o19x5374])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0221 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0222 : Tree := (.split [o19x5318, o19x1227, o19x1235,
    o19x1288, o19x1238, o19x5320, o19x5306, o19x1019,
   o19x1636, o19x1129, o19x5347, o19x5334, o19x1537, o19x1265, o19x1412, o19x1248, o19x1359,
   o19x5325, o19x5304, o19x1505, o19x1254, o19x1219, o19x5328] q19x7f1_part_0218 q19x7f1_part_0219
    q19x7f1_part_0220 q19x7f1_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0223 : Tree := (.leaf [o19x5132,
   o19x5362, o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0224 : Tree := (.leaf [o19x5318,o19x1235,o19x1238,o19x1019])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0225 : Tree := (.leaf
    [o19x5318,o19x1238,o19x5362,o19x1336,o19x5381])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0226 : Tree := (.leaf [o19x5318,o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0227 : Tree := (.split [o19x5154, o19x5301, o19x5320,
    o19x5345, o19x986, o19x1174, o19x1636, o19x1129, o19x938,
   o19x1222, o19x5334, o19x1265, o19x5359, o19x5365, o19x5254, o19x1412, o19x5376, o19x1151,
   o19x1359, o19x5325, o19x1470, o19x5304, o19x5327, o19x1254, o19x1219] q19x7f1_part_0223
    q19x7f1_part_0224 q19x7f1_part_0225 q19x7f1_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0228 : Tree := (.leaf [o19x5132, o19x1227, o19x1143,
    o19x5254, o19x1155,
   o19x1213, o19x1470, o19x5289, o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0229 : Tree := (.leaf
    [o19x5318,o19x5238,o19x1235,o19x1288,o19x5306,o19x1636,o19x5334,o19x1265,o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0230 : Tree := (.leaf [o19x5318, o19x1227, o19x5301,
    o19x5320, o19x1636, o19x5334, o19x1265, o19x5254,
   o19x1470, o19x5304])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0231 : Tree := (.leaf [o19x5238, o19x5306, o19x1265,
    o19x1143, o19x5330, o19x5296, o19x1155, o19x1470,
   o19x1564, o19x5328])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0232 : Tree := (.split [o19x1169, o19x5299, o19x1238,
    o19x5387, o19x5292, o19x1174, o19x1129, o19x1198,
   o19x1222, o19x5246, o19x1135, o19x1537, o19x1412, o19x1248, o19x1151, o19x1359, o19x5325,
   o19x1219, o19x5388, o19x5298] q19x7f1_part_0228 q19x7f1_part_0229 q19x7f1_part_0230
    q19x7f1_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0233 : Tree := (.split [o19x5239, o19x5291, o19x5281,
    o19x1122, o19x1195, o19x1126, o19x1239, o19x5242,
   o19x5243, o19x5244, o19x1130, o19x5283, o19x1332, o19x5363, o19x5247, o19x5275, o19x5248,
   o19x1137, o19x5286, o19x1216, o19x1347, o19x5332, o19x5333, o19x1205, o19x1247, o19x5276,
   o19x5290, o19x5288, o19x1160, o19x5370] q19x7f1_part_0217 q19x7f1_part_0222 q19x7f1_part_0227
    q19x7f1_part_0232)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0234 : Tree := (.split [o19x5280, o19x5278, o19x1120,
    o19x5265, o19x5240, o19x5360, o19x1176, o19x1036,
   o19x5295, o19x1306, o19x5245, o19x1291, o19x5348, o19x5268, o19x1145, o19x5297, o19x5287,
   o19x1202, o19x5256, o19x1150, o19x5361, o19x1368, o19x1499, o19x1214, o19x5312, o19x1310,
   o19x5350, o19x1315, o19x1164] q19x7f1_part_0170 q19x7f1_part_0191 q19x7f1_part_0212
    q19x7f1_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0235 : Tree := (.leaf [o19x5263, o19x840, o19x5209, o19x1440,
   o19x5336, o19x1063, o19x1137, o19x5271, o19x5397, o19x1606])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0236 : Tree := (.leaf [o19x5263, o19x840, o19x5209,
    o19x1606])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0237 : Tree := (.leaf [o19x1281,o19x1421,o19x5286])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0238 : Tree := (.leaf [o19x840,o19x5209,o19x5271])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0239 : Tree := (.leaf [o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0240 : Tree := (.split [o19x1387, o19x1388, o19x5265,
    o19x5282, o19x1239, o19x5336, o19x1063, o19x5398,
   o19x5399, o19x1391, o19x5397, o19x1413] q19x7f1_part_0236 q19x7f1_part_0237 q19x7f1_part_0238
    q19x7f1_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0241 : Tree := (.leaf [o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0242 : Tree := (.leaf [o19x5336,o19x1063])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0243 : Tree := (.leaf [o19x5278,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0244 : Tree := (.leaf [o19x5336,o19x1063,o19x1183])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0245 : Tree := (.split
    [o19x5263,o19x840,o19x5209,o19x5282,o19x5247,o19x1137,o19x5271] q19x7f1_part_0241
    q19x7f1_part_0242 q19x7f1_part_0243 q19x7f1_part_0244)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0246 : Tree := (.leaf [o19x840, o19x1137])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0247 : Tree := (.leaf [o19x1282,o19x1413])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0248 : Tree := (.leaf [o19x840,o19x1137])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0249 : Tree := (.leaf [o19x5400])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0250 : Tree := (.split [o19x5263, o19x5209, o19x1440,
    o19x5282, o19x5336, o19x1063, o19x1390, o19x5271,
   o19x5397, o19x1606] q19x7f1_part_0246 q19x7f1_part_0247 q19x7f1_part_0248 q19x7f1_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0251 : Tree := (.split [o19x5239, o19x1188, o19x5315,
    o19x5264, o19x5319,
   o19x1287, o19x1058, o19x5240, o19x1172, o19x1126, o19x5292, o19x5243, o19x1176, o19x5395,
   o19x1061, o19x1130, o19x5283, o19x5245, o19x891, o19x5275, o19x1596, o19x1135, o19x1537,
   o19x1379, o19x1141, o19x5303, o19x5253, o19x5205, o19x5356, o19x1149, o19x1527, o19x1233,
   o19x1382, o19x1384, o19x1160, o19x5396] q19x7f1_part_0235 q19x7f1_part_0240 q19x7f1_part_0245
    q19x7f1_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0252 : Tree := (.leaf [o19x1135, o19x5397, o19x5294,
    o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0253 : Tree := (.leaf [o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0254 : Tree := (.leaf [o19x1080,o19x1135,o19x1203])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0255 : Tree := (.leaf
    [o19x5189,o19x1080,o19x1135,o19x5397,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0256 : Tree := (.split [o19x5315, o19x1537, o19x1580,
    o19x5286, o19x5205, o19x5356, o19x1527, o19x1160] q19x7f1_part_0252 q19x7f1_part_0253
    q19x7f1_part_0254 q19x7f1_part_0255)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0257 : Tree := (.leaf [o19x5315,
   o19x5286, o19x1203, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0258 : Tree := (.leaf
    [o19x5203,o19x5315,o19x1092,o19x1527,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0259 : Tree := (.leaf
    [o19x1092,o19x5268,o19x5286,o19x1203,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0260 : Tree := (.leaf
    [o19x5315,o19x5404,o19x1527,o19x5294,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0261 : Tree := (.split [o19x1275, o19x1395, o19x1080,
    o19x5335, o19x1137, o19x5403, o19x5356] q19x7f1_part_0257 q19x7f1_part_0258 q19x7f1_part_0259
    q19x7f1_part_0260)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0262 : Tree := (.leaf [o19x5356, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0263 : Tree := (.leaf [o19x1238,o19x5335,o19x5356,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0264 : Tree := (.leaf [o19x1238,o19x5352,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0265 : Tree := (.leaf [o19x5315,o19x5356,o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0266 : Tree := (.split [o19x1275, o19x1080, o19x1137,
    o19x1537, o19x5268, o19x5403, o19x5286, o19x1203] q19x7f1_part_0262 q19x7f1_part_0263
    q19x7f1_part_0264 q19x7f1_part_0265)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0267 : Tree := (.leaf [o19x5189,
   o19x5397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0268 : Tree := (.leaf [o19x5189,o19x1384,o19x5358])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0269 : Tree := (.leaf [o19x5189])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0270 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0271 : Tree := (.split [o19x5315, o19x1080, o19x1537,
    o19x1580, o19x5356, o19x5405, o19x5294] q19x7f1_part_0267 q19x7f1_part_0268 q19x7f1_part_0269
    q19x7f1_part_0270)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0272 : Tree := (.split [o19x967, o19x5239, o19x1281,
    o19x5265, o19x5319, o19x1287, o19x1235, o19x1397,
   o19x5282, o19x1172, o19x5308, o19x1239, o19x5353, o19x1130, o19x1063, o19x1114, o19x5398,
   o19x5399, o19x5401, o19x1596, o19x5248, o19x1391, o19x5321, o19x1216, o19x5253, o19x1401,
   o19x1402, o19x1413, o19x5354, o19x5402, o19x1551, o19x1553, o19x1301, o19x5314] q19x7f1_part_0256
    q19x7f1_part_0261 q19x7f1_part_0266 q19x7f1_part_0271)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0273 : Tree := (.leaf [o19x5209, o19x1188, o19x828, o19x1596,
    o19x5287,
   o19x1183, o19x5289, o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0274 : Tree := (.leaf
    [o19x1281,o19x5353,o19x1063,o19x1596,o19x5287])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0275 : Tree := (.leaf
    [o19x1281,o19x1169,o19x5300,o19x1036,o19x5287])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0276 : Tree := (.leaf
    [o19x1188,o19x5315,o19x1281,o19x1063,o19x828,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0277 : Tree := (.split [o19x840, o19x5278, o19x5264,
    o19x5305,
   o19x1126, o19x1061, o19x5247, o19x1135, o19x1137, o19x5249, o19x5256, o19x5307, o19x1151,
   o19x5406, o19x1219, o19x1584] q19x7f1_part_0273 q19x7f1_part_0274 q19x7f1_part_0275
    q19x7f1_part_0276)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0278 : Tree := (.leaf [o19x5305, o19x1063, o19x5247,
    o19x1596, o19x1135,
   o19x1145, o19x5356, o19x1150, o19x1527])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0279 : Tree := (.leaf
    [o19x1275,o19x1397,o19x1238,o19x1063,o19x1596,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0280 : Tree := (.leaf
    [o19x1275,o19x1397,o19x1238,o19x1036,o19x1063,o19x5247,o19x1150])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0281 : Tree := (.leaf
    [o19x1397,o19x1063,o19x1596,o19x1135,o19x1391,o19x5356,o19x1527,o19x1151])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0282 : Tree := (.split [o19x967, o19x5278, o19x1281,
    o19x1235, o19x1172, o19x5353, o19x1137, o19x5268,
   o19x1202, o19x5256, o19x1401] q19x7f1_part_0278 q19x7f1_part_0279 q19x7f1_part_0280
    q19x7f1_part_0281)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0283 : Tree := (.leaf [o19x840, o19x1061, o19x5249])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0284 : Tree := (.leaf [o19x967,o19x1235,o19x5330])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0285 : Tree := (.leaf [o19x5245,o19x1132,o19x5249,o19x5407])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0286 : Tree := (.leaf
    [o19x1063,o19x5245,o19x1132,o19x5249,o19x1527,o19x5294])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0287 : Tree := (.split [o19x5278, o19x1281, o19x1192,
    o19x1169, o19x1238, o19x1126, o19x1036, o19x1332,
   o19x5247, o19x1135, o19x1137, o19x5268, o19x1145, o19x5287, o19x1202, o19x5256, o19x1149,
   o19x1150, o19x1151, o19x5276, o19x1219] q19x7f1_part_0283 q19x7f1_part_0284 q19x7f1_part_0285
    q19x7f1_part_0286)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0288 : Tree := (.leaf [o19x840, o19x5278, o19x1188, o19x1387,
    o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0289 : Tree := (.leaf [o19x967,o19x5315,o19x1397,o19x1203])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0290 : Tree := (.leaf [o19x840,o19x5278,o19x5256])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0291 : Tree := (.leaf
    [o19x840,o19x1188,o19x1387,o19x1388,o19x5397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0292 : Tree := (.split [o19x5264, o19x1281, o19x1172,
    o19x5305, o19x1126, o19x5353, o19x1063, o19x5398,
   o19x5245, o19x1596, o19x1135, o19x1145, o19x5205, o19x5356, o19x1527, o19x1151, o19x5406,
   o19x5294] q19x7f1_part_0288 q19x7f1_part_0289 q19x7f1_part_0290 q19x7f1_part_0291)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0293 : Tree := (.split [o19x5239, o19x1120, o19x5265,
    o19x5319, o19x5282, o19x5240, o19x5292, o19x1239,
   o19x5243, o19x1176, o19x1130, o19x5283, o19x5399, o19x5284, o19x5275, o19x1537, o19x1141,
   o19x1223, o19x1226, o19x5286, o19x1216, o19x5253, o19x1422, o19x1412, o19x1205, o19x1248,
   o19x1413, o19x1160, o19x1257, o19x1415] q19x7f1_part_0277 q19x7f1_part_0282 q19x7f1_part_0287
    q19x7f1_part_0292)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0294 : Tree := (.leaf [o19x5218, o19x5263, o19x5209])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0295 : Tree := (.leaf [o19x5218,o19x5189,o19x5239])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0296 : Tree := (.leaf [o19x5218,o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0297 : Tree := (.leaf [o19x5218,o19x5263])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0298 : Tree := (.split [o19x1188, o19x5319, o19x1440,
    o19x1176, o19x828, o19x891, o19x1337, o19x5410, o19x1149,
   o19x5400, o19x1384, o19x1160] q19x7f1_part_0294 q19x7f1_part_0295 q19x7f1_part_0296
    q19x7f1_part_0297)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0299 : Tree := (.leaf [o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0300 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0301 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0302 : Tree := (.leaf [o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0303 : Tree := (.split
    [o19x5218,o19x967,o19x5239,o19x1235,o19x1397] q19x7f1_part_0299 q19x7f1_part_0300
    q19x7f1_part_0301 q19x7f1_part_0302)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0304 : Tree := (.leaf [o19x1188, o19x1440, o19x1149,
    o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0305 : Tree := (.leaf [o19x967,o19x5189,o19x1397,o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0306 : Tree := (.leaf [o19x5286,o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0307 : Tree := (.leaf [o19x5218,o19x1440])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0308 : Tree := (.split [o19x5239, o19x1281, o19x5319,
    o19x5411, o19x5243, o19x1176, o19x1130, o19x5248,
   o19x1413, o19x1384] q19x7f1_part_0304 q19x7f1_part_0305 q19x7f1_part_0306 q19x7f1_part_0307)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0309 : Tree := (.leaf [o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0310 : Tree := (.leaf [o19x967,o19x1397])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0311 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0312 : Tree := (.leaf [o19x5237,o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0313 : Tree := (.split
    [o19x5218,o19x5189,o19x5239,o19x1440,o19x5411,o19x5243,o19x5410] q19x7f1_part_0309
    q19x7f1_part_0310 q19x7f1_part_0311 q19x7f1_part_0312)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0314 : Tree := (.split [o19x1387, o19x1388, o19x5315,
    o19x5264, o19x1287, o19x1058, o19x5282, o19x1172,
   o19x1282, o19x5292, o19x1239, o19x5336, o19x1063, o19x1420, o19x1421, o19x1114, o19x5398,
   o19x5245, o19x5408, o19x5399, o19x5275, o19x1596, o19x1135, o19x1537, o19x1391, o19x1223,
   o19x1580, o19x1067, o19x1216, o19x5253, o19x1411, o19x5174, o19x5205, o19x5356, o19x5397,
   o19x1422, o19x1402, o19x5405, o19x5409, o19x5294, o19x5314, o19x1393, o19x5396] q19x7f1_part_0298
    q19x7f1_part_0303 q19x7f1_part_0308 q19x7f1_part_0313)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0315 : Tree := (.split [o19x1191, o19x5238, o19x5281,
    o19x1362, o19x1195, o19x5360, o19x5306, o19x1363,
   o19x5242, o19x1228, o19x1197, o19x1306, o19x1198, o19x5246, o19x5296, o19x5332, o19x5389,
   o19x5390, o19x5366, o19x5257, o19x5338, o19x5391, o19x5293, o19x1359, o19x1155, o19x1370,
   o19x5392, o19x5339, o19x5325, o19x5290, o19x1311, o19x1595, o19x1372, o19x1165, o19x5388,
   o19x5393, o19x5394, o19x1167] q19x7f1_part_0251 q19x7f1_part_0272 q19x7f1_part_0293
    q19x7f1_part_0314)
/-- Generated certificate helper. -/
noncomputable def q19x7f1_part_0316 : Tree := (.split [] q19x7f1_part_0080 q19x7f1_part_0149
    q19x7f1_part_0234 q19x7f1_part_0315)

/-- Generated certificate tree. -/
noncomputable def q19x7f1 : Tree := q19x7f1_part_0316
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
