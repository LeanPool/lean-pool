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


/-- Subdivision tree `q19x1f1` for the tripleq19x1face1 case. -/
noncomputable def q19x1f1_part_0000 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0001 : Tree := (.leaf [o19x1188,o19x1189])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0002 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0003 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0004 : Tree := (.split [o19x840,
    o19x843, o19x1076, o19x1004, o19x1077, o19x1005, o19x1169, o19x1170, o19x1171, o19x1172,
    o19x1173, o19x1174, o19x1175, o19x987, o19x1075, o19x1176, o19x1061, o19x1003, o19x1177,
    o19x1178, o19x1179, o19x1180, o19x1181, o19x1182, o19x1183, o19x1184, o19x1185, o19x1186,
    o19x1187] q19x1f1_part_0000 q19x1f1_part_0001 q19x1f1_part_0002 q19x1f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0005 : Tree := (.leaf [o19x1076, o19x1212, o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0006 : Tree := (.leaf [o19x1212,o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0007 : Tree := (.leaf [o19x1076,o19x1214,o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0008 : Tree := (.leaf [o19x1004,o19x1215,o19x1212])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0009 : Tree := (.split [o19x840, o19x843, o19x987, o19x1061]
    q19x1f1_part_0005 q19x1f1_part_0006 q19x1f1_part_0007 q19x1f1_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0010 : Tree := (.leaf [o19x840,o19x843,o19x1215,o19x1214])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0011 : Tree := (.leaf
    [o19x1220,o19x1221,o19x1222,o19x1223,o19x1224,o19x1225,o19x1226])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0012 : Tree := (.leaf
    [o19x840,o19x843,o19x1220,o19x1224,o19x1226,o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0013 : Tree := (.leaf
    [o19x840,o19x843,o19x1221,o19x1224,o19x1226,o19x1212])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0014 : Tree := (.split [o19x1216,o19x1217,o19x1218,o19x1219]
    q19x1f1_part_0010 q19x1f1_part_0011 q19x1f1_part_0012 q19x1f1_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0019 : Tree := (.split
    [o19x840,o19x843,o19x1220,o19x987,o19x1214,o19x1213] q19x1f1_part_0015 q19x1f1_part_0016
    q19x1f1_part_0017 q19x1f1_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0024 : Tree := (.split
    [o19x840,o19x843,o19x1221,o19x1061,o19x1215,o19x1212] q19x1f1_part_0020 q19x1f1_part_0021
    q19x1f1_part_0022 q19x1f1_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0025 : Tree := (.split [o19x1190, o19x1191, o19x1192,
    o19x1193, o19x1169, o19x1170, o19x1194, o19x1195,
   o19x1174, o19x1175, o19x1196, o19x1117, o19x1176, o19x1197, o19x1036, o19x1177, o19x1198,
   o19x1199, o19x1200, o19x1201, o19x1202, o19x1203, o19x1204, o19x1205, o19x1206, o19x1207,
   o19x1208, o19x1209, o19x1210, o19x1211] q19x1f1_part_0009 q19x1f1_part_0014 q19x1f1_part_0019
    q19x1f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0026 : Tree := (.leaf [o19x811, o19x1188, o19x1175,
    o19x1181])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0027 : Tree := (.leaf [o19x811,o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0028 : Tree := (.leaf [o19x811,o19x1188,o19x1035,o19x1230])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0029 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0030 : Tree := (.leaf [o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0031 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0032 : Tree := (.leaf [o19x1172,o19x1061,o19x1212])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0033 : Tree := (.split [o19x1191,o19x1076] q19x1f1_part_0029
    q19x1f1_part_0030 q19x1f1_part_0031 q19x1f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0034 : Tree := (.split [o19x840, o19x843, o19x1190, o19x1189,
    o19x1005, o19x1227, o19x1169, o19x1194, o19x1174,
   o19x1196, o19x987, o19x1228, o19x1003, o19x1177, o19x1180, o19x1229, o19x1182, o19x1186,
   o19x1187] q19x1f1_part_0026 q19x1f1_part_0027 q19x1f1_part_0028 q19x1f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0035 : Tree := (.leaf [o19x812, o19x1189, o19x1174,
    o19x1179])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0036 : Tree := (.leaf [o19x812,o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0037 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0038 : Tree := (.leaf [o19x1221])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0039 : Tree := (.leaf [o19x1173,o19x987,o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0040 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0041 : Tree := (.split [o19x1190,o19x1004] q19x1f1_part_0037
    q19x1f1_part_0038 q19x1f1_part_0039 q19x1f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0042 : Tree := (.leaf [o19x812,o19x1189,o19x1116,o19x1234])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0043 : Tree := (.split [o19x840, o19x843, o19x1191, o19x1188,
    o19x1077, o19x1231, o19x1170, o19x1195, o19x1175,
   o19x1075, o19x1176, o19x1197, o19x1061, o19x1232, o19x1178, o19x1183, o19x1233, o19x1184,
   o19x1185] q19x1f1_part_0035 q19x1f1_part_0036 q19x1f1_part_0041 q19x1f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0044 : Tree := (.split [o19x1119, o19x1120, o19x1121,
    o19x1122, o19x1123, o19x1124, o19x1125,
    o19x1126, o19x1127, o19x1128, o19x1129, o19x1130, o19x1131, o19x1132, o19x1133, o19x1134,
    o19x1135, o19x1136, o19x1137, o19x1138, o19x1139, o19x1140, o19x1141, o19x1142, o19x1143,
    o19x1144, o19x1145, o19x1146, o19x1147, o19x1148, o19x1149, o19x1150, o19x1151, o19x1152,
    o19x1153, o19x1154, o19x1155, o19x1156, o19x1157, o19x1158, o19x1159, o19x1160, o19x1161,
    o19x1162, o19x1163, o19x1164, o19x1165, o19x1166, o19x1167, o19x1168] q19x1f1_part_0004
    q19x1f1_part_0025 q19x1f1_part_0034 q19x1f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0045 : Tree := (.leaf [o19x1190, o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0046 : Tree := (.leaf [o19x1190,o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0047 : Tree := (.leaf [o19x1190,o19x1272])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0048 : Tree := (.leaf [o19x1191,o19x1273])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0049 : Tree := (.split [o19x1220, o19x1221, o19x1117,
    o19x1036, o19x1269, o19x1270, o19x1202,
   o19x1206, o19x1271, o19x1207, o19x1211, o19x1161] q19x1f1_part_0045 q19x1f1_part_0046
    q19x1f1_part_0047 q19x1f1_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0050 : Tree := (.leaf
    [o19x1190,o19x1191,o19x1220,o19x1221,o19x1274,o19x1275,o19x1117,o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0051 : Tree := (.leaf [o19x1117])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0052 : Tree := (.leaf [o19x1279,o19x1117])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0053 : Tree := (.leaf [o19x1227,o19x1009,o19x1280])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0054 : Tree := (.leaf [o19x1221,o19x1117])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0055 : Tree := (.split [o19x1190, o19x1220, o19x1276,
    o19x1274, o19x1277, o19x1036, o19x1272, o19x1278,
   o19x1145, o19x1214] q19x1f1_part_0051 q19x1f1_part_0052 q19x1f1_part_0053 q19x1f1_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0056 : Tree := (.leaf [o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0057 : Tree := (.leaf [o19x1284,o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0058 : Tree := (.leaf [o19x1220,o19x1036])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0059 : Tree := (.leaf [o19x1231,o19x1080,o19x1285])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0060 : Tree := (.split [o19x1191, o19x1221, o19x1281,
    o19x1275, o19x1282, o19x1117, o19x1273, o19x1142,
   o19x1283, o19x1215] q19x1f1_part_0056 q19x1f1_part_0057 q19x1f1_part_0058 q19x1f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0061 : Tree := (.split [o19x967, o19x1119, o19x1263,
    o19x1120, o19x1264, o19x1194, o19x1195, o19x1127, o19x1176,
   o19x1129, o19x1177, o19x1199, o19x1201, o19x1136, o19x1265, o19x1139, o19x1266, o19x1267,
   o19x1268] q19x1f1_part_0049 q19x1f1_part_0050 q19x1f1_part_0055 q19x1f1_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0062 : Tree := (.leaf [o19x967, o19x1190, o19x1191, o19x1220,
    o19x1119, o19x1221, o19x1120, o19x1274, o19x1275,
   o19x1286, o19x1287, o19x1288, o19x1282, o19x1277, o19x1289, o19x1278, o19x1283])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0063 : Tree := (.leaf [o19x1263, o19x1177])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0064 : Tree := (.leaf [o19x1018,o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0065 : Tree := (.leaf [o19x1018,o19x1295])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0066 : Tree := (.leaf [o19x1263,o19x1177])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0067 : Tree := (.split [o19x1036, o19x1009, o19x1129,
   o19x1145] q19x1f1_part_0063 q19x1f1_part_0064 q19x1f1_part_0065 q19x1f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0068 : Tree := (.leaf [o19x1296])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0069 : Tree := (.leaf [o19x1018,o19x1227,o19x1295])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0070 : Tree := (.leaf [o19x1191,o19x1104,o19x1009,o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0071 : Tree := (.split [o19x967, o19x1190, o19x1220,
    o19x1119, o19x1120, o19x1276, o19x1274, o19x1290,
   o19x1194, o19x1279, o19x1288, o19x1277, o19x1289, o19x1280, o19x1199, o19x1291, o19x1292,
   o19x1272, o19x1278, o19x1293, o19x1214, o19x1294] q19x1f1_part_0067 q19x1f1_part_0068
    q19x1f1_part_0069 q19x1f1_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0072 : Tree := (.leaf [o19x1264, o19x1176])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0073 : Tree := (.leaf [o19x921,o19x1190])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0074 : Tree := (.leaf [o19x1264,o19x1176])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0075 : Tree := (.leaf [o19x921,o19x1302])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0076 : Tree := (.split [o19x1127, o19x1117, o19x1080,
   o19x1142] q19x1f1_part_0072 q19x1f1_part_0073 q19x1f1_part_0074 q19x1f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0077 : Tree := (.leaf [o19x1303])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0078 : Tree := (.leaf [o19x1190,o19x1032,o19x1127,o19x1080])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0079 : Tree := (.leaf [o19x921,o19x1231,o19x1302])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0080 : Tree := (.split [o19x967, o19x1191, o19x1119,
    o19x1221, o19x1120, o19x1281, o19x1275, o19x1297,
   o19x1284, o19x1195, o19x1298, o19x1282, o19x1289, o19x1285, o19x1198, o19x1201, o19x1299,
   o19x1273, o19x1283, o19x1215, o19x1300, o19x1301] q19x1f1_part_0076 q19x1f1_part_0077
    q19x1f1_part_0078 q19x1f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0081 : Tree := (.split [o19x1121, o19x1122, o19x1192,
    o19x1193, o19x1235, o19x1236, o19x1123, o19x1237,
   o19x1124, o19x1238, o19x1239, o19x1128, o19x1240, o19x1130, o19x1222, o19x1241, o19x1137,
   o19x1140, o19x1224, o19x1226, o19x1216, o19x1217, o19x1242, o19x1243, o19x1244, o19x1245,
   o19x1203, o19x1148, o19x1246, o19x1204, o19x1150, o19x1247, o19x1248, o19x1208, o19x1249,
   o19x1250, o19x1251, o19x1252, o19x1209, o19x1158, o19x1253, o19x1254, o19x1255, o19x1256,
   o19x1165, o19x1257, o19x1258, o19x1166, o19x1259, o19x1260, o19x1261, o19x1262] q19x1f1_part_0061
    q19x1f1_part_0062 q19x1f1_part_0071 q19x1f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0082 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0083 : Tree := (.leaf [o19x1272])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0084 : Tree := (.leaf [o19x813,o19x815])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0085 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0086 : Tree := (.split [o19x811, o19x1296, o19x843, o19x1121,
   o19x1329, o19x825, o19x1186] q19x1f1_part_0082 q19x1f1_part_0083 q19x1f1_part_0084
    q19x1f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0087 : Tree := (.leaf [o19x1296, o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0088 : Tree := (.leaf [o19x1195,o19x1329,o19x1277,o19x1226])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0089 : Tree := (.leaf [o19x1296,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0090 : Tree := (.leaf [o19x843,o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0091 : Tree := (.split [o19x1330, o19x1331, o19x1003,
    o19x1332, o19x938, o19x1333, o19x1334, o19x1230,
   o19x1216, o19x1217, o19x1335, o19x1336] q19x1f1_part_0087 q19x1f1_part_0088 q19x1f1_part_0089
    q19x1f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0092 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0093 : Tree := (.leaf [o19x1338,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0094 : Tree := (.leaf [o19x1338,o19x1339])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0095 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0096 : Tree := (.split [o19x811, o19x1296, o19x1331,
    o19x1329, o19x1333, o19x1217, o19x1337, o19x1335] q19x1f1_part_0092 q19x1f1_part_0093
    q19x1f1_part_0094 q19x1f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0097 : Tree := (.leaf [o19x811,
   o19x1296, o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0098 : Tree := (.leaf
    [o19x1330,o19x1195,o19x938,o19x1230,o19x1216])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0099 : Tree := (.leaf [o19x811,o19x1296,o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0100 : Tree := (.leaf [o19x840,o19x1195,o19x1187])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0101 : Tree := (.split [o19x843, o19x1121, o19x1003, o19x825,
    o19x1180, o19x1272, o19x1186] q19x1f1_part_0097 q19x1f1_part_0098 q19x1f1_part_0099
    q19x1f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0102 : Tree := (.split [o19x1189, o19x1227, o19x1122,
   o19x1192, o19x1169, o19x985, o19x1173, o19x1126, o19x986, o19x1174, o19x987, o19x1128,
   o19x1317, o19x1129, o19x1130, o19x1177, o19x1199, o19x1132, o19x1318, o19x827, o19x1201,
   o19x1319, o19x1020, o19x1138, o19x1320, o19x1321, o19x1322, o19x1144, o19x887, o19x1323,
   o19x1324, o19x1246, o19x1205, o19x1325, o19x1326, o19x1327, o19x1153, o19x1154, o19x1183,
   o19x1157, o19x1163, o19x1001, o19x1328] q19x1f1_part_0086 q19x1f1_part_0091 q19x1f1_part_0096
    q19x1f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0103 : Tree := (.leaf [o19x1350, o19x1129, o19x1327])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0104 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0105 : Tree := (.leaf [o19x1350])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0106 : Tree := (.leaf [o19x1195])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0107 : Tree := (.split [o19x1122, o19x985, o19x1346,
    o19x1177, o19x1347,
   o19x1154, o19x1348, o19x1349] q19x1f1_part_0103 q19x1f1_part_0104 q19x1f1_part_0105
    q19x1f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0109 : Tree := (.leaf [o19x1289])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0111 : Tree := (.leaf [o19x1351])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0112 : Tree := (.split [o19x1018,o19x1350] q19x1f1_part_0108
    q19x1f1_part_0109 q19x1f1_part_0110 q19x1f1_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0114 : Tree := (.leaf [o19x1327])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0115 : Tree := (.leaf [o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0117 : Tree := (.split [o19x1018,o19x1350] q19x1f1_part_0113
    q19x1f1_part_0114 q19x1f1_part_0115 q19x1f1_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0118 : Tree := (.leaf [o19x985,o19x1195,o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0119 : Tree := (.leaf [o19x1018,o19x1351])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0120 : Tree := (.leaf [o19x1018,o19x1350])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0121 : Tree := (.leaf [o19x985,o19x1195,o19x1237,o19x1129])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0122 : Tree := (.split
    [o19x1274,o19x1122,o19x1193,o19x1177,o19x970] q19x1f1_part_0118 q19x1f1_part_0119
    q19x1f1_part_0120 q19x1f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0123 : Tree := (.split [o19x957, o19x1227, o19x1276,
    o19x1121, o19x1192, o19x1340, o19x1236, o19x1329,
   o19x1288, o19x1238, o19x1173, o19x1277, o19x990, o19x1280, o19x1199, o19x1201, o19x1272,
   o19x1278, o19x1334, o19x1226, o19x1216, o19x1217, o19x1341, o19x1342, o19x1246, o19x1293,
   o19x1343, o19x1344, o19x1345] q19x1f1_part_0107 q19x1f1_part_0112 q19x1f1_part_0117
    q19x1f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0124 : Tree := (.leaf [o19x1201])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0125 : Tree := (.leaf [o19x1201])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0126 : Tree := (.leaf [o19x854,o19x974])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0127 : Tree := (.leaf [o19x1201])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0128 : Tree := (.split [o19x1169, o19x1174, o19x886,
   o19x1327, o19x1154, o19x1328] q19x1f1_part_0124 q19x1f1_part_0125 q19x1f1_part_0126
    q19x1f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0129 : Tree := (.leaf [o19x1018,o19x957,o19x1327])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0130 : Tree := (.leaf
    [o19x1275,o19x854,o19x886,o19x974,o19x1154])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0131 : Tree := (.leaf [o19x1018,o19x957])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0132 : Tree := (.leaf
    [o19x1275,o19x854,o19x886,o19x974,o19x1154])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0133 : Tree := (.leaf [o19x886,o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0134 : Tree := (.split [o19x1169,o19x1288,o19x1327,o19x1328]
    q19x1f1_part_0130 q19x1f1_part_0131 q19x1f1_part_0132 q19x1f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0135 : Tree := (.leaf [o19x1122,o19x1154,o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0136 : Tree := (.leaf [o19x957,o19x1343])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0137 : Tree := (.leaf [o19x1343,o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0138 : Tree := (.leaf [o19x1122,o19x1154,o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0139 : Tree := (.split [o19x1169,o19x1288,o19x1201,o19x1327]
    q19x1f1_part_0135 q19x1f1_part_0136 q19x1f1_part_0137 q19x1f1_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0140 : Tree := (.split [o19x1296, o19x1330, o19x1331,
    o19x1227, o19x1192, o19x1338, o19x985, o19x1329,
   o19x1346, o19x1173, o19x1277, o19x1126, o19x986, o19x1352, o19x1317, o19x990, o19x938,
   o19x1199, o19x1132, o19x1353, o19x1319, o19x1333, o19x1020, o19x1321, o19x1322, o19x1272,
   o19x1217, o19x1323, o19x1326, o19x1335, o19x1354] q19x1f1_part_0128 q19x1f1_part_0129
    q19x1f1_part_0134 q19x1f1_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0141 : Tree := (.leaf [o19x1191,
   o19x1189, o19x985, o19x825, o19x1206])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0142 : Tree := (.leaf
    [o19x1276,o19x985,o19x986,o19x938,o19x1206,o19x1360,o19x1261])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0143 : Tree := (.leaf
    [o19x1276,o19x986,o19x938,o19x825,o19x1180,o19x1230,o19x1001,o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0144 : Tree := (.leaf [o19x1191,o19x1276,o19x1170,o19x1206])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0145 : Tree := (.split [o19x843,
   o19x1227, o19x1169, o19x1174, o19x987, o19x1129, o19x1198, o19x1132, o19x1321, o19x1272,
   o19x887, o19x1153, o19x1359, o19x1207, o19x1213, o19x1183, o19x1219] q19x1f1_part_0141
    q19x1f1_part_0142 q19x1f1_part_0143 q19x1f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0146 : Tree := (.leaf [o19x1169, o19x1237])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0147 : Tree := (.leaf [o19x1237])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0149 : Tree := (.leaf [o19x1263])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0150 : Tree := (.split [o19x957, o19x1227, o19x1276,
    o19x1193, o19x1235, o19x1236, o19x1124, o19x1173,
   o19x1277, o19x1129, o19x1280, o19x1272, o19x1359] q19x1f1_part_0146 q19x1f1_part_0147
    q19x1f1_part_0148 q19x1f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0151 : Tree := (.leaf [o19x843, o19x1330,
   o19x1153, o19x1001, o19x1328])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0152 : Tree := (.leaf [o19x957,o19x1329,o19x1280])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0153 : Tree := (.leaf
    [o19x843,o19x1330,o19x1331,o19x1329,o19x1346,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0154 : Tree := (.leaf [o19x843,o19x1280])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0155 : Tree := (.split [o19x1227, o19x1276, o19x1169,
    o19x985, o19x1277, o19x986, o19x1174, o19x990, o19x1129,
   o19x938, o19x1318, o19x1319, o19x1020, o19x1320, o19x1321, o19x1272, o19x1142, o19x1230,
   o19x887, o19x1341, o19x1359, o19x1361, o19x1219, o19x1261] q19x1f1_part_0151 q19x1f1_part_0152
    q19x1f1_part_0153 q19x1f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0156 : Tree := (.leaf [o19x843, o19x1191, o19x987, o19x1132,
   o19x1213])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0157 : Tree := (.leaf [o19x957,o19x1263,o19x1277])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0158 : Tree := (.leaf
    [o19x1277,o19x990,o19x1134,o19x1321,o19x1272,o19x887,o19x1153,o19x1361])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0159 : Tree := (.leaf [o19x1191,o19x1132,o19x1134,o19x1256])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0160 : Tree := (.split [o19x1276, o19x1193, o19x1169,
    o19x1170, o19x1237, o19x1124, o19x1125, o19x1174,
   o19x1117, o19x1198, o19x1142, o19x1226, o19x1206, o19x1360, o19x1207, o19x1208, o19x1157,
   o19x1209, o19x1218, o19x1219, o19x1261] q19x1f1_part_0156 q19x1f1_part_0157 q19x1f1_part_0158
    q19x1f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0161 : Tree := (.split [o19x1119, o19x1121, o19x1122,
    o19x1192, o19x1195, o19x1126, o19x1127, o19x1128,
   o19x1240, o19x1130, o19x1177, o19x1199, o19x1201, o19x1224, o19x1144, o19x1225, o19x1216,
   o19x1355, o19x1347, o19x1217, o19x1246, o19x1205, o19x1293, o19x1154, o19x1249, o19x1349,
   o19x1210, o19x1356, o19x1162, o19x1163, o19x1357, o19x1258, o19x1358] q19x1f1_part_0145
    q19x1f1_part_0150 q19x1f1_part_0155 q19x1f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0162 : Tree := (.split [o19x1190, o19x1220, o19x1120,
    o19x1171, o19x1194, o19x1123, o19x1304, o19x1196,
   o19x1305, o19x1176, o19x1036, o19x1232, o19x1306, o19x1133, o19x1291, o19x1037, o19x1292,
   o19x1307, o19x1145, o19x1308, o19x1245, o19x1202, o19x1203, o19x1148, o19x1309, o19x1204,
   o19x1150, o19x1214, o19x1310, o19x1211, o19x1311, o19x1312, o19x1161, o19x1313, o19x1314,
   o19x1315, o19x1164, o19x1166, o19x1316, o19x1168] q19x1f1_part_0102 q19x1f1_part_0123
    q19x1f1_part_0140 q19x1f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0163 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0164 : Tree := (.leaf [o19x1273])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0165 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0166 : Tree := (.leaf [o19x814,o19x816])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0167 : Tree := (.split [o19x1303, o19x812, o19x840, o19x1122,
   o19x1386, o19x828, o19x1184] q19x1f1_part_0163 q19x1f1_part_0164 q19x1f1_part_0165
    q19x1f1_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0168 : Tree := (.leaf [o19x1303, o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0169 : Tree := (.leaf [o19x1194,o19x1282,o19x1386,o19x1224])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0170 : Tree := (.leaf [o19x840,o19x1194])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0171 : Tree := (.leaf [o19x1303,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0172 : Tree := (.split [o19x1387, o19x1388, o19x1075,
    o19x1389, o19x1390, o19x943, o19x1391, o19x1234,
   o19x1216, o19x1217, o19x1392, o19x1393] q19x1f1_part_0168 q19x1f1_part_0169 q19x1f1_part_0170
    q19x1f1_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0173 : Tree := (.leaf [o19x1303,
   o19x812, o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0174 : Tree := (.leaf
    [o19x1387,o19x1194,o19x943,o19x1234,o19x1217])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0175 : Tree := (.leaf [o19x843,o19x1194,o19x1185])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0176 : Tree := (.leaf [o19x1303,o19x812,o19x1386])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0177 : Tree := (.split [o19x840, o19x1122, o19x1075, o19x828,
    o19x1178, o19x1273, o19x1184] q19x1f1_part_0173 q19x1f1_part_0174 q19x1f1_part_0175
    q19x1f1_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0178 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0179 : Tree := (.leaf [o19x1395,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0180 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0181 : Tree := (.leaf [o19x1395,o19x1396])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0182 : Tree := (.split [o19x1303, o19x812, o19x1388,
    o19x1386, o19x1390, o19x1216, o19x1394, o19x1393] q19x1f1_part_0178 q19x1f1_part_0179
    q19x1f1_part_0180 q19x1f1_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0183 : Tree := (.split [o19x1188, o19x1231, o19x1121,
   o19x1193, o19x1170, o19x1058, o19x1172, o19x1125, o19x1175, o19x1059, o19x1127, o19x1128,
   o19x1176, o19x1061, o19x1130, o19x1232, o19x824, o19x1374, o19x1199, o19x1375, o19x1376,
   o19x1201, o19x1134, o19x1135, o19x1377, o19x1378, o19x1379, o19x1141, o19x1380, o19x892,
   o19x1182, o19x1149, o19x1381, o19x1382, o19x1383, o19x1384, o19x1252, o19x1210, o19x1159,
   o19x1160, o19x1072, o19x1164, o19x1385] q19x1f1_part_0167 q19x1f1_part_0172 q19x1f1_part_0177
    q19x1f1_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0184 : Tree := (.leaf [o19x1409, o19x1127, o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0185 : Tree := (.leaf [o19x921])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0186 : Tree := (.leaf [o19x1194])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0187 : Tree := (.leaf [o19x1409])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0188 : Tree := (.split [o19x1121, o19x1058, o19x1405,
    o19x1176, o19x1406,
   o19x1407, o19x1408, o19x1160] q19x1f1_part_0184 q19x1f1_part_0185 q19x1f1_part_0186
    q19x1f1_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0190 : Tree := (.leaf [o19x1298])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0191 : Tree := (.leaf [o19x1410])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0193 : Tree := (.split [o19x921,o19x1409] q19x1f1_part_0189
    q19x1f1_part_0190 q19x1f1_part_0191 q19x1f1_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0194 : Tree := (.leaf [o19x1194,o19x1058,o19x1127])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0195 : Tree := (.leaf [o19x921,o19x1410])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0196 : Tree := (.leaf [o19x1194,o19x1058,o19x1238,o19x1127])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0197 : Tree := (.leaf [o19x921,o19x1409])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0198 : Tree := (.split
    [o19x1121,o19x1275,o19x1192,o19x1176,o19x960] q19x1f1_part_0194 q19x1f1_part_0195
    q19x1f1_part_0196 q19x1f1_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0200 : Tree := (.leaf [o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0202 : Tree := (.leaf [o19x1274])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0203 : Tree := (.split [o19x921,o19x1409] q19x1f1_part_0199
    q19x1f1_part_0200 q19x1f1_part_0201 q19x1f1_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0204 : Tree := (.split [o19x967, o19x1231, o19x1281,
    o19x1122, o19x1193, o19x1235, o19x1397, o19x1237,
   o19x1172, o19x1282, o19x1386, o19x1398, o19x1285, o19x1399, o19x1199, o19x1201, o19x1273,
   o19x1391, o19x1224, o19x1283, o19x1216, o19x1217, o19x1400, o19x1401, o19x1402, o19x1403,
   o19x1404, o19x1252, o19x1301] q19x1f1_part_0188 q19x1f1_part_0193 q19x1f1_part_0198
    q19x1f1_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0205 : Tree := (.leaf [o19x1190,
   o19x1188, o19x1058, o19x828, o19x1211])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0206 : Tree := (.leaf
    [o19x1281,o19x1058,o19x1059,o19x943,o19x1211,o19x1417,o19x1259])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0207 : Tree := (.leaf [o19x1190,o19x1281,o19x1169,o19x1211])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0208 : Tree := (.leaf
    [o19x1281,o19x1059,o19x943,o19x828,o19x1178,o19x1234,o19x1072,o19x1385])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0209 : Tree := (.split [o19x840,
   o19x1231, o19x1170, o19x1175, o19x1127, o19x1061, o19x1200, o19x1134, o19x1378, o19x1273,
   o19x892, o19x1182, o19x1416, o19x1202, o19x1212, o19x1159, o19x1218] q19x1f1_part_0205
    q19x1f1_part_0206 q19x1f1_part_0207 q19x1f1_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0210 : Tree := (.leaf [o19x1170, o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0211 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0212 : Tree := (.leaf [o19x1264])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0214 : Tree := (.split [o19x967, o19x1231, o19x1281,
    o19x1192, o19x1235, o19x1236, o19x1123, o19x1172,
   o19x1282, o19x1127, o19x1285, o19x1273, o19x1416] q19x1f1_part_0210 q19x1f1_part_0211
    q19x1f1_part_0212 q19x1f1_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0215 : Tree := (.leaf [o19x840, o19x1190, o19x1061, o19x1134,
    o19x1212])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0216 : Tree := (.leaf [o19x967,o19x1264,o19x1282])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0217 : Tree := (.leaf [o19x1190,o19x1132,o19x1134,o19x1254])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0218 : Tree := (.leaf
    [o19x1282,o19x1399,o19x1132,o19x1378,o19x1273,o19x892,o19x1159,o19x1418])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0219 : Tree := (.split [o19x1281, o19x1192, o19x1169,
    o19x1170, o19x1123, o19x1238, o19x1126, o19x1175,
   o19x1036, o19x1200, o19x1224, o19x1202, o19x1203, o19x1149, o19x1204, o19x1211, o19x1417,
   o19x1218, o19x1219, o19x1259] q19x1f1_part_0215 q19x1f1_part_0216 q19x1f1_part_0217
    q19x1f1_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0220 : Tree := (.leaf [o19x840,
   o19x1387, o19x1159, o19x1072, o19x1385])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0221 : Tree := (.leaf [o19x967,o19x1386,o19x1285])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0222 : Tree := (.leaf [o19x840,o19x1285])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0223 : Tree := (.leaf
    [o19x840,o19x1387,o19x1388,o19x1386,o19x1405,o19x1072])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0224 : Tree := (.split [o19x1231, o19x1281, o19x1170,
    o19x1058, o19x1282, o19x1175, o19x1059, o19x1127,
   o19x1399, o19x1374, o19x1375, o19x1376, o19x943, o19x1377, o19x1378, o19x1273, o19x1234,
   o19x1145, o19x892, o19x1400, o19x1416, o19x1218, o19x1256, o19x1259] q19x1f1_part_0220
    q19x1f1_part_0221 q19x1f1_part_0222 q19x1f1_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0225 : Tree := (.split [o19x1120, o19x1121, o19x1122,
    o19x1193, o19x1194, o19x1125, o19x1239, o19x1128,
   o19x1176, o19x1129, o19x1130, o19x1199, o19x1201, o19x1141, o19x1223, o19x1226, o19x1216,
   o19x1217, o19x1411, o19x1406, o19x1412, o19x1408, o19x1205, o19x1413, o19x1152, o19x1252,
   o19x1210, o19x1301, o19x1160, o19x1164, o19x1414, o19x1257, o19x1415] q19x1f1_part_0209
    q19x1f1_part_0214 q19x1f1_part_0219 q19x1f1_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0226 : Tree := (.leaf [o19x1199])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0227 : Tree := (.leaf [o19x1199])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0228 : Tree := (.leaf [o19x1199])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0229 : Tree := (.leaf [o19x856,o19x1047])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0230 : Tree := (.split [o19x1170, o19x1175, o19x891,
    o19x1384,
   o19x1160, o19x1385] q19x1f1_part_0226 q19x1f1_part_0227 q19x1f1_part_0228 q19x1f1_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0231 : Tree := (.leaf [o19x921,o19x967,o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0232 : Tree := (.leaf [o19x1121,o19x1160,o19x1385])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0233 : Tree := (.leaf [o19x967,o19x1404])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0234 : Tree := (.leaf [o19x1121,o19x1160,o19x1385])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0235 : Tree := (.leaf [o19x1404,o19x1385])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0236 : Tree := (.split [o19x1170,o19x1398,o19x1199,o19x1384]
    q19x1f1_part_0232 q19x1f1_part_0233 q19x1f1_part_0234 q19x1f1_part_0235)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0237 : Tree := (.leaf [o19x1274, o19x856, o19x891, o19x1047,
   o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0238 : Tree := (.leaf [o19x921,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0239 : Tree := (.leaf [o19x891,o19x1404])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0240 : Tree := (.leaf
    [o19x1274,o19x856,o19x891,o19x1047,o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0241 : Tree := (.split [o19x1170, o19x1398, o19x1384,
    o19x1385] q19x1f1_part_0237 q19x1f1_part_0238 q19x1f1_part_0239 q19x1f1_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0242 : Tree := (.split [o19x1303, o19x1387, o19x1388,
    o19x1231, o19x1193, o19x1395, o19x1058, o19x1172,
   o19x1282, o19x1386, o19x1405, o19x1125, o19x1059, o19x1419, o19x1399, o19x1420, o19x1421,
   o19x1390, o19x1375, o19x1376, o19x1201, o19x1134, o19x1378, o19x1273, o19x1379, o19x1216,
   o19x1380, o19x1422, o19x1383, o19x1393] q19x1f1_part_0230 q19x1f1_part_0231 q19x1f1_part_0236
    q19x1f1_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0243 : Tree := (.split [o19x1191, o19x1119, o19x1221,
    o19x1362, o19x1195, o19x1124, o19x1363, o19x1117,
   o19x1305, o19x1228, o19x1197, o19x1177, o19x1306, o19x1198, o19x1131, o19x1299, o19x1118,
   o19x1364, o19x1142, o19x1365, o19x1243, o19x1215, o19x1366, o19x1367, o19x1206, o19x1271,
   o19x1368, o19x1369, o19x1207, o19x1208, o19x1155, o19x1370, o19x1209, o19x1311, o19x1371,
   o19x1163, o19x1372, o19x1165, o19x1373, o19x1167] q19x1f1_part_0183 q19x1f1_part_0204
    q19x1f1_part_0225 q19x1f1_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x1f1_part_0244 : Tree := (.split [] q19x1f1_part_0044 q19x1f1_part_0081
    q19x1f1_part_0162 q19x1f1_part_0243)

/-- Generated certificate tree. -/
noncomputable def q19x1f1 : Tree := q19x1f1_part_0244
theorem okq19x1f1 : (covered 19 dirs19 (0, 4, 4) (-1, 0, 0) (0, 1, 1) q19x1f1 |||
  (sunMask% [
      "800000002z10/201z119/4z70/80000000004008z135/az50/401a000002z18/28z31/18000000",
      "02z31/403003z15/2z75/2z13/100002z80/40000000008z57/201z12/1z41/8z10/8z134/4008",
      "z106/2z19/80700000001z24/204z20/4z24/802z65/40c0000006z17/8z38/18z12/8z89/2z30",
      "/1z10/4z45/41000001z78/4040000004z49/140000001z17/8z21/4z24/28z21/4z90/4241200",
      "0100088z37/1z34/103000000008z26/bz20/2z44/1z92/80000008408z101/93z18/13z15/2z2",
      "08/1904z14/2410000000004z95/801z144/88z76/18400000002102z48/1z90/4z84/2z128/4z",
      "55/48z21/8z74/3z185/c2z14/8408z76/2z48/1z161/2z89/8z36/6z12/4z115/cz126/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
