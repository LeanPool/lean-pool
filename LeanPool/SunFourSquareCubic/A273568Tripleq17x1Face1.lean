/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x1f1` for the tripleq17x1face1 case. -/
noncomputable def q17x1f1Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0001 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0002 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0003 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0004 : Tree := (.split [o17x777, o17x753] q17x1f1Part0000
    q17x1f1Part0001 q17x1f1Part0002 q17x1f1Part0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0005 : Tree := (.leaf [o17x1108,o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0006 : Tree := (.leaf [o17x777,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0007 : Tree := (.leaf [o17x778,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0008 : Tree := (.split [o17x810, o17x815, o17x1077, o17x1078,
    o17x1079, o17x1080, o17x1081, o17x1082, o17x1083, o17x1084, o17x1085, o17x1086, o17x1087,
    o17x1088, o17x1089, o17x1090, o17x1091, o17x1092, o17x1093, o17x1094, o17x1095, o17x1096,
    o17x1097, o17x1098, o17x1099, o17x1100, o17x1101, o17x1102, o17x1103, o17x1104, o17x1105,
    o17x1106, o17x1107] q17x1f1Part0004 q17x1f1Part0005 q17x1f1Part0006 q17x1f1Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0013 : Tree := (.split [o17x810,
   o17x815, o17x1083, o17x1123, o17x1124, o17x1090, o17x1093, o17x1094, o17x1125, o17x1104,
   o17x1126, o17x1105] q17x1f1Part0009 q17x1f1Part0010 q17x1f1Part0011 q17x1f1Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0014 : Tree := (.leaf [o17x810, o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0015 : Tree := (.leaf [o17x1133,o17x1134,o17x1135,o17x1136])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0016 : Tree := (.leaf [o17x810,o17x1133,o17x1137,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0017 : Tree := (.leaf [o17x810,o17x1134,o17x1083,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0018 : Tree := (.split [o17x1123, o17x1124, o17x1094,
    o17x1095, o17x1127, o17x1128, o17x1129, o17x1130,
   o17x1131, o17x1132] q17x1f1Part0014 q17x1f1Part0015 q17x1f1Part0016 q17x1f1Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0019 : Tree := (.leaf [o17x1124, o17x1093,
   o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0020 : Tree := (.leaf [o17x1138,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0021 : Tree := (.leaf [o17x1138,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0022 : Tree := (.leaf [o17x1124,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0023 : Tree := (.split [o17x810, o17x815, o17x1133, o17x1083,
    o17x1123, o17x1094] q17x1f1Part0019 q17x1f1Part0020 q17x1f1Part0021 q17x1f1Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0024 : Tree := (.leaf [o17x1123, o17x1090,
   o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0025 : Tree := (.leaf [o17x1139,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0026 : Tree := (.leaf [o17x1123,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0027 : Tree := (.leaf [o17x1139,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0028 : Tree := (.split [o17x810, o17x815, o17x1134, o17x1083,
    o17x1124, o17x1095] q17x1f1Part0024 q17x1f1Part0025 q17x1f1Part0026 q17x1f1Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0029 : Tree := (.split [o17x1108, o17x1109, o17x1081,
    o17x1082, o17x1084, o17x1085, o17x1086, o17x1087,
   o17x1096, o17x1097, o17x1098, o17x1099, o17x1111, o17x1112, o17x1113, o17x1114, o17x1115,
   o17x1116, o17x1117, o17x1118, o17x1119, o17x1120, o17x1121, o17x1122] q17x1f1Part0013
    q17x1f1Part0018 q17x1f1Part0023 q17x1f1Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0030 : Tree := (.leaf [o17x777, o17x1110, o17x1082,
    o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0031 : Tree := (.leaf [o17x777,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0032 : Tree := (.leaf [o17x777,o17x1110,o17x1143,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0033 : Tree := (.leaf
    [o17x1109,o17x1077,o17x1090,o17x1095,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0034 : Tree := (.split [o17x810, o17x815, o17x1108, o17x1140,
    o17x1080, o17x1081, o17x1083, o17x1084, o17x1085,
   o17x1123, o17x1089, o17x1094, o17x1141, o17x1097, o17x1098, o17x1142, o17x1102, o17x1118]
    q17x1f1Part0030 q17x1f1Part0031 q17x1f1Part0032 q17x1f1Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0035 : Tree := (.leaf [o17x778, o17x1140, o17x1081,
    o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0036 : Tree := (.leaf [o17x778,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0037 : Tree := (.leaf
    [o17x1108,o17x1078,o17x1093,o17x1094,o17x1097])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0038 : Tree := (.leaf [o17x778,o17x1140,o17x1147,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0039 : Tree := (.split [o17x810, o17x815, o17x1109, o17x1110,
    o17x1079, o17x1082, o17x1083, o17x1084, o17x1085,
   o17x1124, o17x1092, o17x1095, o17x1096, o17x1144, o17x1145, o17x1100, o17x1146, o17x1119]
    q17x1f1Part0035 q17x1f1Part0036 q17x1f1Part0037 q17x1f1Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0040 : Tree := (.split [o17x1040, o17x1041, o17x1042,
    o17x1043, o17x1044, o17x1045, o17x1046,
    o17x1047, o17x1048, o17x1049, o17x1050, o17x1051, o17x1052, o17x1053, o17x811, o17x1054,
    o17x1055, o17x1056, o17x1057, o17x1058, o17x1059, o17x1060, o17x1061, o17x1062, o17x1063,
    o17x1064, o17x1065, o17x1066, o17x1067, o17x1068, o17x1069, o17x1070, o17x1071, o17x1072,
    o17x1073, o17x1074, o17x1075, o17x1076] q17x1f1Part0008 q17x1f1Part0029 q17x1f1Part0034
    q17x1f1Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0041 : Tree := (.leaf [o17x1133, o17x1134, o17x1086,
   o17x1087, o17x1051, o17x1053])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0042 : Tree := (.leaf
    [o17x1108,o17x1109,o17x1133,o17x1134,o17x1182,o17x1183])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0045 : Tree := (.leaf [o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0046 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0047 : Tree := (.split
    [o17x1108,o17x1133,o17x1086,o17x1087,o17x1053,o17x1184] q17x1f1Part0043 q17x1f1Part0044
    q17x1f1Part0045 q17x1f1Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0050 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0051 : Tree := (.leaf [o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0052 : Tree := (.split
    [o17x1109,o17x1134,o17x1086,o17x1087,o17x1051,o17x1185] q17x1f1Part0048 q17x1f1Part0049
    q17x1f1Part0050 q17x1f1Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0053 : Tree := (.split [o17x900, o17x1040, o17x1168,
    o17x1041, o17x1169, o17x1044, o17x1045, o17x1170, o17x1171,
   o17x1172, o17x1173, o17x1174, o17x1175, o17x1176, o17x1177, o17x1115, o17x1116, o17x1178,
   o17x1179, o17x1063, o17x1180, o17x1181, o17x1070] q17x1f1Part0041 q17x1f1Part0042
    q17x1f1Part0047 q17x1f1Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0054 : Tree := (.leaf [o17x1186, o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0055 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0056 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0057 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0058 : Tree := (.split [o17x900, o17x1108, o17x1109,
    o17x1133, o17x1040, o17x1134, o17x1041, o17x1171,
   o17x1173, o17x1182, o17x1183] q17x1f1Part0054 q17x1f1Part0055 q17x1f1Part0056
    q17x1f1Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0059 : Tree := (.leaf [o17x1168, o17x1086, o17x1195])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0060 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0061 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0062 : Tree := (.leaf
    [o17x1168,o17x1086,o17x1176,o17x1196,o17x1115])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0063 : Tree := (.split [o17x970, o17x1173] q17x1f1Part0059
    q17x1f1Part0060 q17x1f1Part0061 q17x1f1Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0064 : Tree := (.leaf [o17x962,o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0065 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0066 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0067 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0068 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0069 : Tree := (.split [o17x962] q17x1f1Part0065
    q17x1f1Part0066 q17x1f1Part0067 q17x1f1Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0070 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0071 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0072 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0073 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0074 : Tree := (.split [o17x1109,o17x1176,o17x1183,o17x1196]
    q17x1f1Part0070 q17x1f1Part0071 q17x1f1Part0072 q17x1f1Part0073)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0075 : Tree := (.split [o17x900, o17x1108, o17x1133,
    o17x1040, o17x1041, o17x1045, o17x1170, o17x1171,
   o17x1188, o17x1053, o17x1189, o17x1175, o17x1182, o17x1177, o17x1190, o17x1191, o17x1192,
   o17x1181, o17x1184, o17x1070, o17x1193, o17x1194] q17x1f1Part0063 q17x1f1Part0064
    q17x1f1Part0069 q17x1f1Part0074)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0076 : Tree := (.leaf [o17x1169, o17x1087, o17x1205])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0077 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0078 : Tree := (.leaf
    [o17x1169,o17x1087,o17x1206,o17x1177,o17x1116])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0079 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0080 : Tree := (.split [o17x1029, o17x1171] q17x1f1Part0076
    q17x1f1Part0077 q17x1f1Part0078 q17x1f1Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0081 : Tree := (.leaf [o17x877,o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0082 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0083 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0084 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0085 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0086 : Tree := (.split [o17x1108,o17x1206,o17x1182,o17x1177]
    q17x1f1Part0082 q17x1f1Part0083 q17x1f1Part0084 q17x1f1Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0087 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0088 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0089 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0090 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0091 : Tree := (.split [o17x877] q17x1f1Part0087
    q17x1f1Part0088 q17x1f1Part0089 q17x1f1Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0092 : Tree := (.split [o17x900, o17x1109, o17x1040,
    o17x1134, o17x1041, o17x1044, o17x1172, o17x1173,
   o17x1198, o17x1051, o17x1199, o17x1174, o17x1176, o17x1200, o17x1183, o17x1201, o17x1202,
   o17x1179, o17x1185, o17x1063, o17x1203, o17x1204] q17x1f1Part0080 q17x1f1Part0081
    q17x1f1Part0086 q17x1f1Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0093 : Tree := (.split [o17x1081, o17x1082, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1150, o17x1151,
   o17x1096, o17x1152, o17x1127, o17x1098, o17x1153, o17x1128, o17x1050, o17x1052, o17x1146,
   o17x1142, o17x1154, o17x1155, o17x1156, o17x1157, o17x1158, o17x1060, o17x1159, o17x1160,
   o17x1161, o17x1162, o17x1066, o17x1163, o17x1164, o17x1165, o17x1166, o17x1167] q17x1f1Part0053
    q17x1f1Part0058 q17x1f1Part0075 q17x1f1Part0092)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0094 : Tree := (.leaf [o17x777, o17x1187, o17x815,
   o17x1042, o17x1225, o17x1226, o17x1227])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0095 : Tree := (.leaf [o17x1187, o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0096 : Tree := (.leaf [o17x1082,o17x1147,o17x1128,o17x1237])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0097 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0098 : Tree := (.leaf
    [o17x815,o17x1082,o17x1147,o17x1042,o17x1128])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0099 : Tree := (.split [o17x1228, o17x1229, o17x943, o17x944,
    o17x1111, o17x1230, o17x1175, o17x930, o17x1231,
   o17x1232, o17x1233, o17x967, o17x1234, o17x1067, o17x1165, o17x1235, o17x1236, o17x1167]
    q17x1f1Part0095 q17x1f1Part0096 q17x1f1Part0097 q17x1f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0100 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0101 : Tree := (.leaf [o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0102 : Tree := (.leaf [o17x1241,o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0103 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0104 : Tree := (.split [o17x777, o17x1187, o17x1229,
    o17x1238, o17x1239, o17x1102, o17x1175, o17x930, o17x1067,
   o17x1226] q17x1f1Part0100 q17x1f1Part0101 q17x1f1Part0102 q17x1f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0105 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0106 : Tree := (.leaf [o17x1082,o17x943,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0107 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0108 : Tree := (.leaf [o17x1082,o17x1238,o17x1099,o17x1244])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0109 : Tree := (.split [o17x815, o17x1084, o17x1042,
    o17x1096, o17x1048, o17x1242, o17x1239, o17x944, o17x1102,
   o17x1175, o17x930, o17x1165, o17x1070, o17x1243] q17x1f1Part0105 q17x1f1Part0106
    q17x1f1Part0107 q17x1f1Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0110 : Tree := (.split [o17x1140, o17x1081, o17x1137,
    o17x1085, o17x1086,
   o17x1043, o17x1044, o17x1089, o17x1046, o17x1047, o17x1094, o17x1098, o17x1049, o17x1217,
   o17x945, o17x1056, o17x1058, o17x1138, o17x1195, o17x1115, o17x1116, o17x1218, o17x1219,
   o17x1220, o17x1221, o17x1222, o17x1223, o17x1224] q17x1f1Part0094 q17x1f1Part0099
    q17x1f1Part0104 q17x1f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0111 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0112 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0113 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0114 : Tree := (.leaf [o17x1049])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0115 : Tree := (.split [o17x1081, o17x1086,
   o17x895, o17x963, o17x943, o17x1231, o17x1249] q17x1f1Part0111 q17x1f1Part0112
    q17x1f1Part0113 q17x1f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0116 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0117 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0118 : Tree := (.leaf [o17x1251,o17x1249])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0119 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0120 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0121 : Tree := (.leaf [o17x1173,o17x1249,o17x1252])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0122 : Tree := (.split
    [o17x1081,o17x1086,o17x1241,o17x1250,o17x1234] q17x1f1Part0118 q17x1f1Part0119
    q17x1f1Part0120 q17x1f1Part0121)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0123 : Tree := (.split [o17x901, o17x1082, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1171, o17x970, o17x971,
   o17x1127, o17x1153, o17x1128, o17x944, o17x1230, o17x1189, o17x1245, o17x1175, o17x930,
   o17x1154, o17x1182, o17x1190, o17x1246, o17x1115, o17x1116, o17x1247, o17x948, o17x1237,
   o17x1248, o17x1222, o17x957, o17x1066, o17x1165, o17x1181] q17x1f1Part0115 q17x1f1Part0116
    q17x1f1Part0117 q17x1f1Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0124 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0126 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0128 : Tree := (.split [o17x1137, o17x1220] q17x1f1Part0124
    q17x1f1Part0125 q17x1f1Part0126 q17x1f1Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0129 : Tree := (.leaf [o17x962,o17x901,o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0130 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0131 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0132 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0134 : Tree := (.split [o17x1082,o17x1137] q17x1f1Part0130
    q17x1f1Part0131 q17x1f1Part0132 q17x1f1Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0136 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0139 : Tree := (.split [o17x1082,o17x1137] q17x1f1Part0135
    q17x1f1Part0136 q17x1f1Part0137 q17x1f1Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0140 : Tree := (.split [o17x1187, o17x1228, o17x1229,
    o17x1251, o17x1086, o17x1043, o17x1240, o17x895, o17x963,
   o17x1171, o17x970, o17x971, o17x1127, o17x1217, o17x944, o17x1230, o17x1253, o17x945,
   o17x1056, o17x1175, o17x930, o17x1129, o17x1182, o17x1246, o17x1232, o17x1233, o17x1219,
   o17x1237, o17x1254, o17x1248, o17x957, o17x1067, o17x1223] q17x1f1Part0128 q17x1f1Part0129
    q17x1f1Part0134 q17x1f1Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0141 : Tree := (.leaf [o17x1109, o17x1140])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0142 : Tree := (.leaf [o17x1147,o17x930,o17x1222,o17x1181])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0143 : Tree := (.leaf
    [o17x1140,o17x1147,o17x930,o17x1249,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0144 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0145 : Tree := (.split [o17x815, o17x1137, o17x1085,
    o17x1048, o17x1099,
   o17x1239, o17x1051, o17x1102, o17x1056, o17x1058, o17x1121] q17x1f1Part0141 q17x1f1Part0142
    q17x1f1Part0143 q17x1f1Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0146 : Tree := (.leaf [o17x1251, o17x970, o17x1055, o17x1058,
    o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0147 : Tree := (.leaf [o17x970,o17x1172,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0148 : Tree := (.leaf [o17x970,o17x1055,o17x1249,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0149 : Tree := (.leaf [o17x1168,o17x1087,o17x1172])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0150 : Tree := (.split [o17x901, o17x1147, o17x1148,
    o17x1171, o17x1182, o17x1195, o17x1234, o17x1181] q17x1f1Part0146 q17x1f1Part0147
    q17x1f1Part0148 q17x1f1Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0151 : Tree := (.leaf [o17x815, o17x1140, o17x1085,
    o17x1042])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0152 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0153 : Tree := (.leaf [o17x815,o17x1140,o17x1229])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0154 : Tree := (.leaf [o17x815,o17x1137,o17x1085])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0155 : Tree := (.split [o17x1147, o17x1251, o17x970, o17x971,
    o17x1046, o17x1135, o17x1217, o17x1230, o17x1055,
   o17x1056, o17x930, o17x1182, o17x1058, o17x1195, o17x1249, o17x1222, o17x1256, o17x1181,
   o17x1223] q17x1f1Part0151 q17x1f1Part0152 q17x1f1Part0153 q17x1f1Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0156 : Tree := (.leaf [o17x815, o17x1109, o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0157 : Tree := (.leaf [o17x901,o17x1168])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0158 : Tree := (.leaf [o17x930,o17x1223])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0159 : Tree := (.leaf [o17x1109,o17x1084,o17x1095])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0160 : Tree := (.split [o17x1085, o17x1147, o17x1087,
    o17x1173, o17x1046, o17x1135, o17x1048, o17x1099,
   o17x1051, o17x1055, o17x1130, o17x1181] q17x1f1Part0156 q17x1f1Part0157 q17x1f1Part0158
    q17x1f1Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0161 : Tree := (.split [o17x1040, o17x1081, o17x1082,
    o17x1086, o17x1044, o17x1047, o17x1094, o17x1096,
   o17x1152, o17x1127, o17x1098, o17x1153, o17x1049, o17x1128, o17x1111, o17x1175, o17x1129,
   o17x1138, o17x1115, o17x1255, o17x1231, o17x1116, o17x1247, o17x1232, o17x1131, o17x1060,
   o17x1159, o17x1161, o17x1132, o17x1066, o17x1067, o17x1165, o17x1070, o17x1235, o17x1243,
   o17x1136, o17x1166, o17x1167] q17x1f1Part0145 q17x1f1Part0150 q17x1f1Part0155
    q17x1f1Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0162 : Tree := (.split [o17x1108, o17x1133, o17x1041,
    o17x1123, o17x1208, o17x1209, o17x1045, o17x1170,
   o17x1210, o17x1211, o17x1141, o17x1188, o17x1097, o17x1050, o17x1212, o17x1112, o17x1053,
   o17x1114, o17x1142, o17x1213, o17x1214, o17x1157, o17x1059, o17x1178, o17x1163, o17x1184,
   o17x1215, o17x1216, o17x1075] q17x1f1Part0110 q17x1f1Part0123 q17x1f1Part0140
    q17x1f1Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0163 : Tree := (.leaf [o17x1186, o17x778, o17x810,
   o17x1043, o17x1272, o17x1273, o17x1274])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0164 : Tree := (.leaf [o17x1186, o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0165 : Tree := (.leaf [o17x1081,o17x1143,o17x1127,o17x1284])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0166 : Tree := (.leaf
    [o17x810,o17x1081,o17x1143,o17x1043,o17x1127])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0167 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0168 : Tree := (.split [o17x1275, o17x1276, o17x1003,
    o17x1277, o17x1005, o17x1114, o17x1174, o17x991,
   o17x1278, o17x1279, o17x1025, o17x1280, o17x1061, o17x1160, o17x1281, o17x1282, o17x1283,
   o17x1166] q17x1f1Part0164 q17x1f1Part0165 q17x1f1Part0166 q17x1f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0169 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0170 : Tree := (.leaf [o17x1081,o17x1003,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0171 : Tree := (.leaf [o17x1081,o17x1288,o17x1097,o17x1289])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0172 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0173 : Tree := (.split [o17x810, o17x1085, o17x1043,
    o17x1098, o17x1049, o17x1285, o17x1286, o17x1005,
   o17x1100, o17x1174, o17x991, o17x1160, o17x1063, o17x1287] q17x1f1Part0169 q17x1f1Part0170
    q17x1f1Part0171 q17x1f1Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0174 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0175 : Tree := (.leaf [o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0176 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0177 : Tree := (.leaf [o17x1292,o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0178 : Tree := (.split [o17x1186, o17x778, o17x1276,
    o17x1288, o17x1277, o17x1100, o17x1290, o17x991, o17x1061,
   o17x1273] q17x1f1Part0174 q17x1f1Part0175 q17x1f1Part0176 q17x1f1Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0179 : Tree := (.split [o17x1110, o17x1082, o17x1083,
    o17x1084, o17x1042,
   o17x1087, o17x1045, o17x1092, o17x1046, o17x1047, o17x1095, o17x1096, o17x1048, o17x1264,
   o17x1006, o17x1054, o17x1057, o17x1139, o17x1115, o17x1205, o17x1116, o17x1265, o17x1266,
   o17x1267, o17x1268, o17x1269, o17x1270, o17x1271] q17x1f1Part0163 q17x1f1Part0168
    q17x1f1Part0173 q17x1f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0180 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0181 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0182 : Tree := (.leaf [o17x1048])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0183 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0184 : Tree := (.split [o17x1082, o17x1087, o17x897,
    o17x1023, o17x1003, o17x1278, o17x1296] q17x1f1Part0180 q17x1f1Part0181 q17x1f1Part0182
    q17x1f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0185 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0186 : Tree := (.leaf [o17x1298,o17x1296])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0187 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0188 : Tree := (.leaf [o17x1171,o17x1296,o17x1299])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0189 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0190 : Tree := (.split
    [o17x1082,o17x1087,o17x1292,o17x1297,o17x1280] q17x1f1Part0186 q17x1f1Part0187
    q17x1f1Part0188 q17x1f1Part0189)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0191 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0192 : Tree := (.split [o17x900, o17x1081, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1029, o17x1030,
   o17x1173, o17x1152, o17x1127, o17x1128, o17x1277, o17x1199, o17x1005, o17x1293, o17x1290,
   o17x991, o17x1200, o17x1183, o17x1155, o17x1115, o17x1255, o17x1294, o17x1116, o17x1022,
   o17x1060, o17x1179, o17x1160, o17x1266, o17x1284, o17x1295, o17x1009, o17x1270] q17x1f1Part0184
    q17x1f1Part0185 q17x1f1Part0190 q17x1f1Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0193 : Tree := (.leaf [o17x1108, o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0194 : Tree := (.leaf [o17x1143,o17x991,o17x1179,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0195 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0196 : Tree := (.leaf
    [o17x1110,o17x1143,o17x991,o17x1296,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0197 : Tree := (.split [o17x810, o17x1083, o17x1084,
    o17x1097, o17x1049,
   o17x1286, o17x1053, o17x1100, o17x1054, o17x1057, o17x1122] q17x1f1Part0193 q17x1f1Part0194
    q17x1f1Part0195 q17x1f1Part0196)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0198 : Tree := (.leaf [o17x1298, o17x1029, o17x811, o17x1057,
    o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0199 : Tree := (.leaf [o17x1029,o17x1170,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0200 : Tree := (.leaf [o17x1169,o17x1086,o17x1170])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0201 : Tree := (.leaf [o17x1029,o17x811,o17x1296,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0202 : Tree := (.split [o17x900, o17x1143, o17x1149,
    o17x1173, o17x1183, o17x1205, o17x1280, o17x1179] q17x1f1Part0198 q17x1f1Part0199
    q17x1f1Part0200 q17x1f1Part0201)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0203 : Tree := (.leaf [o17x810, o17x1108, o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0204 : Tree := (.leaf [o17x900,o17x1169])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0205 : Tree := (.leaf [o17x1108,o17x1085,o17x1094])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0206 : Tree := (.leaf [o17x991,o17x1266])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0207 : Tree := (.split [o17x1084, o17x1143, o17x1086,
    o17x1171, o17x1047, o17x1301, o17x1097, o17x1049,
   o17x1053, o17x811, o17x1129, o17x1179] q17x1f1Part0203 q17x1f1Part0204 q17x1f1Part0205
    q17x1f1Part0206)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0208 : Tree := (.leaf [o17x810, o17x1110, o17x1084,
    o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0209 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0210 : Tree := (.leaf [o17x810,o17x1083,o17x1084])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0211 : Tree := (.leaf [o17x810,o17x1110,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0212 : Tree := (.split [o17x1143, o17x1298, o17x1029,
    o17x1030, o17x1047, o17x1301, o17x1277, o17x1264,
   o17x811, o17x991, o17x1054, o17x1057, o17x1205, o17x1296, o17x1302, o17x1179, o17x1266,
   o17x1270] q17x1f1Part0208 q17x1f1Part0209 q17x1f1Part0210 q17x1f1Part0211)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0213 : Tree := (.split [o17x1041, o17x1081, o17x1082,
    o17x1087, o17x1045, o17x1046, o17x1095, o17x1096,
   o17x1152, o17x1127, o17x1048, o17x1098, o17x1153, o17x1128, o17x1114, o17x1174, o17x1139,
   o17x1130, o17x1278, o17x1115, o17x1255, o17x1116, o17x1247, o17x1279, o17x1131, o17x1060,
   o17x1061, o17x1160, o17x1063, o17x1132, o17x1066, o17x1163, o17x1164, o17x1282, o17x1287,
   o17x1166, o17x1300, o17x1167] q17x1f1Part0197 q17x1f1Part0202 q17x1f1Part0207
    q17x1f1Part0212)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0214 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0217 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0218 : Tree := (.split [o17x1083,
   o17x1267] q17x1f1Part0214 q17x1f1Part0215 q17x1f1Part0216 q17x1f1Part0217)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0219 : Tree := (.leaf [o17x877,o17x900,o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0221 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0224 : Tree := (.split [o17x1081,o17x1083] q17x1f1Part0220
    q17x1f1Part0221 q17x1f1Part0222 q17x1f1Part0223)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0225 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0226 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0228 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0229 : Tree := (.split [o17x1081,o17x1083] q17x1f1Part0225
    q17x1f1Part0226 q17x1f1Part0227 q17x1f1Part0228)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0230 : Tree := (.split [o17x1186, o17x1275, o17x1276,
    o17x1298, o17x1042, o17x1087, o17x1291, o17x1029,
   o17x1030, o17x897, o17x1173, o17x1023, o17x1128, o17x1277, o17x1264, o17x1005, o17x1303,
   o17x1006, o17x1290, o17x991, o17x1054, o17x1130, o17x1183, o17x1294, o17x1279, o17x1022,
   o17x1061, o17x1266, o17x1284, o17x1304, o17x1295, o17x1281, o17x1269] q17x1f1Part0218
    q17x1f1Part0219 q17x1f1Part0224 q17x1f1Part0229)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0231 : Tree := (.split [o17x1109, o17x1040, o17x1134,
    o17x1124, o17x1208, o17x1209, o17x1044, o17x1172,
   o17x1257, o17x1258, o17x1144, o17x1145, o17x1198, o17x1051, o17x1111, o17x1052, o17x1259,
   o17x1113, o17x1146, o17x1260, o17x1261, o17x1156, o17x1159, o17x1185, o17x1065, o17x1180,
   o17x1262, o17x1263, o17x1073] q17x1f1Part0179 q17x1f1Part0192 q17x1f1Part0213
    q17x1f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x1f1Part0232 : Tree := (.split [] q17x1f1Part0040 q17x1f1Part0093
    q17x1f1Part0162 q17x1f1Part0231)

/-- Generated certificate tree. -/
noncomputable def q17x1f1 : Tree := q17x1f1Part0232
theorem okq17x1f1 : (covered 17 dirs17 (0, 4, 4) (-1, 0, 0) (0, 1, 1) q17x1f1 |||
  (sunMask% [
      "48z13/2z10/4z42/8z47/8z27/1z50/4z113/4az10/8z255/9z10/40000000001z51/4z36/121z",
      "14/4z125/8z53/4z20/4z813/304140414z17/28000000001z80/24z26/400004z161/12z22/6z",
      "307/2z75/4z65/4z166/1z294/2z157/4z82/2z32/2z199/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
