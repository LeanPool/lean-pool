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
noncomputable def q17x1f1_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0001 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0002 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0003 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0004 : Tree := (.split [o17x777, o17x753] q17x1f1_part_0000
    q17x1f1_part_0001 q17x1f1_part_0002 q17x1f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0005 : Tree := (.leaf [o17x1108,o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0006 : Tree := (.leaf [o17x777,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0007 : Tree := (.leaf [o17x778,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0008 : Tree := (.split [o17x810, o17x815, o17x1077, o17x1078,
    o17x1079, o17x1080, o17x1081, o17x1082, o17x1083, o17x1084, o17x1085, o17x1086, o17x1087,
    o17x1088, o17x1089, o17x1090, o17x1091, o17x1092, o17x1093, o17x1094, o17x1095, o17x1096,
    o17x1097, o17x1098, o17x1099, o17x1100, o17x1101, o17x1102, o17x1103, o17x1104, o17x1105,
    o17x1106, o17x1107] q17x1f1_part_0004 q17x1f1_part_0005 q17x1f1_part_0006 q17x1f1_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0013 : Tree := (.split [o17x810,
   o17x815, o17x1083, o17x1123, o17x1124, o17x1090, o17x1093, o17x1094, o17x1125, o17x1104,
   o17x1126, o17x1105] q17x1f1_part_0009 q17x1f1_part_0010 q17x1f1_part_0011 q17x1f1_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0014 : Tree := (.leaf [o17x810, o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0015 : Tree := (.leaf [o17x1133,o17x1134,o17x1135,o17x1136])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0016 : Tree := (.leaf [o17x810,o17x1133,o17x1137,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0017 : Tree := (.leaf [o17x810,o17x1134,o17x1083,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0018 : Tree := (.split [o17x1123, o17x1124, o17x1094,
    o17x1095, o17x1127, o17x1128, o17x1129, o17x1130,
   o17x1131, o17x1132] q17x1f1_part_0014 q17x1f1_part_0015 q17x1f1_part_0016 q17x1f1_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0019 : Tree := (.leaf [o17x1124, o17x1093,
   o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0020 : Tree := (.leaf [o17x1138,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0021 : Tree := (.leaf [o17x1138,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0022 : Tree := (.leaf [o17x1124,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0023 : Tree := (.split [o17x810, o17x815, o17x1133, o17x1083,
    o17x1123, o17x1094] q17x1f1_part_0019 q17x1f1_part_0020 q17x1f1_part_0021 q17x1f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0024 : Tree := (.leaf [o17x1123, o17x1090,
   o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0025 : Tree := (.leaf [o17x1139,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0026 : Tree := (.leaf [o17x1123,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0027 : Tree := (.leaf [o17x1139,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0028 : Tree := (.split [o17x810, o17x815, o17x1134, o17x1083,
    o17x1124, o17x1095] q17x1f1_part_0024 q17x1f1_part_0025 q17x1f1_part_0026 q17x1f1_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0029 : Tree := (.split [o17x1108, o17x1109, o17x1081,
    o17x1082, o17x1084, o17x1085, o17x1086, o17x1087,
   o17x1096, o17x1097, o17x1098, o17x1099, o17x1111, o17x1112, o17x1113, o17x1114, o17x1115,
   o17x1116, o17x1117, o17x1118, o17x1119, o17x1120, o17x1121, o17x1122] q17x1f1_part_0013
    q17x1f1_part_0018 q17x1f1_part_0023 q17x1f1_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0030 : Tree := (.leaf [o17x777, o17x1110, o17x1082,
    o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0031 : Tree := (.leaf [o17x777,o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0032 : Tree := (.leaf [o17x777,o17x1110,o17x1143,o17x1138])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0033 : Tree := (.leaf
    [o17x1109,o17x1077,o17x1090,o17x1095,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0034 : Tree := (.split [o17x810, o17x815, o17x1108, o17x1140,
    o17x1080, o17x1081, o17x1083, o17x1084, o17x1085,
   o17x1123, o17x1089, o17x1094, o17x1141, o17x1097, o17x1098, o17x1142, o17x1102, o17x1118]
    q17x1f1_part_0030 q17x1f1_part_0031 q17x1f1_part_0032 q17x1f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0035 : Tree := (.leaf [o17x778, o17x1140, o17x1081,
    o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0036 : Tree := (.leaf [o17x778,o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0037 : Tree := (.leaf
    [o17x1108,o17x1078,o17x1093,o17x1094,o17x1097])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0038 : Tree := (.leaf [o17x778,o17x1140,o17x1147,o17x1139])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0039 : Tree := (.split [o17x810, o17x815, o17x1109, o17x1110,
    o17x1079, o17x1082, o17x1083, o17x1084, o17x1085,
   o17x1124, o17x1092, o17x1095, o17x1096, o17x1144, o17x1145, o17x1100, o17x1146, o17x1119]
    q17x1f1_part_0035 q17x1f1_part_0036 q17x1f1_part_0037 q17x1f1_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0040 : Tree := (.split [o17x1040, o17x1041, o17x1042,
    o17x1043, o17x1044, o17x1045, o17x1046,
    o17x1047, o17x1048, o17x1049, o17x1050, o17x1051, o17x1052, o17x1053, o17x811, o17x1054,
    o17x1055, o17x1056, o17x1057, o17x1058, o17x1059, o17x1060, o17x1061, o17x1062, o17x1063,
    o17x1064, o17x1065, o17x1066, o17x1067, o17x1068, o17x1069, o17x1070, o17x1071, o17x1072,
    o17x1073, o17x1074, o17x1075, o17x1076] q17x1f1_part_0008 q17x1f1_part_0029 q17x1f1_part_0034
    q17x1f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0041 : Tree := (.leaf [o17x1133, o17x1134, o17x1086,
   o17x1087, o17x1051, o17x1053])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0042 : Tree := (.leaf
    [o17x1108,o17x1109,o17x1133,o17x1134,o17x1182,o17x1183])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0045 : Tree := (.leaf [o17x970])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0046 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0047 : Tree := (.split
    [o17x1108,o17x1133,o17x1086,o17x1087,o17x1053,o17x1184] q17x1f1_part_0043 q17x1f1_part_0044
    q17x1f1_part_0045 q17x1f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0050 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0051 : Tree := (.leaf [o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0052 : Tree := (.split
    [o17x1109,o17x1134,o17x1086,o17x1087,o17x1051,o17x1185] q17x1f1_part_0048 q17x1f1_part_0049
    q17x1f1_part_0050 q17x1f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0053 : Tree := (.split [o17x900, o17x1040, o17x1168,
    o17x1041, o17x1169, o17x1044, o17x1045, o17x1170, o17x1171,
   o17x1172, o17x1173, o17x1174, o17x1175, o17x1176, o17x1177, o17x1115, o17x1116, o17x1178,
   o17x1179, o17x1063, o17x1180, o17x1181, o17x1070] q17x1f1_part_0041 q17x1f1_part_0042
    q17x1f1_part_0047 q17x1f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0054 : Tree := (.leaf [o17x1186, o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0055 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0056 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0057 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0058 : Tree := (.split [o17x900, o17x1108, o17x1109,
    o17x1133, o17x1040, o17x1134, o17x1041, o17x1171,
   o17x1173, o17x1182, o17x1183] q17x1f1_part_0054 q17x1f1_part_0055 q17x1f1_part_0056
    q17x1f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0059 : Tree := (.leaf [o17x1168, o17x1086, o17x1195])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0060 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0061 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0062 : Tree := (.leaf
    [o17x1168,o17x1086,o17x1176,o17x1196,o17x1115])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0063 : Tree := (.split [o17x970, o17x1173] q17x1f1_part_0059
    q17x1f1_part_0060 q17x1f1_part_0061 q17x1f1_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0064 : Tree := (.leaf [o17x962,o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0065 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0066 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0067 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0068 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0069 : Tree := (.split [o17x962] q17x1f1_part_0065
    q17x1f1_part_0066 q17x1f1_part_0067 q17x1f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0070 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0071 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0072 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0073 : Tree := (.leaf [o17x1134])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0074 : Tree := (.split [o17x1109,o17x1176,o17x1183,o17x1196]
    q17x1f1_part_0070 q17x1f1_part_0071 q17x1f1_part_0072 q17x1f1_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0075 : Tree := (.split [o17x900, o17x1108, o17x1133,
    o17x1040, o17x1041, o17x1045, o17x1170, o17x1171,
   o17x1188, o17x1053, o17x1189, o17x1175, o17x1182, o17x1177, o17x1190, o17x1191, o17x1192,
   o17x1181, o17x1184, o17x1070, o17x1193, o17x1194] q17x1f1_part_0063 q17x1f1_part_0064
    q17x1f1_part_0069 q17x1f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0076 : Tree := (.leaf [o17x1169, o17x1087, o17x1205])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0077 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0078 : Tree := (.leaf
    [o17x1169,o17x1087,o17x1206,o17x1177,o17x1116])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0079 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0080 : Tree := (.split [o17x1029, o17x1171] q17x1f1_part_0076
    q17x1f1_part_0077 q17x1f1_part_0078 q17x1f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0081 : Tree := (.leaf [o17x877,o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0082 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0083 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0084 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0085 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0086 : Tree := (.split [o17x1108,o17x1206,o17x1182,o17x1177]
    q17x1f1_part_0082 q17x1f1_part_0083 q17x1f1_part_0084 q17x1f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0087 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0088 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0089 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0090 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0091 : Tree := (.split [o17x877] q17x1f1_part_0087
    q17x1f1_part_0088 q17x1f1_part_0089 q17x1f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0092 : Tree := (.split [o17x900, o17x1109, o17x1040,
    o17x1134, o17x1041, o17x1044, o17x1172, o17x1173,
   o17x1198, o17x1051, o17x1199, o17x1174, o17x1176, o17x1200, o17x1183, o17x1201, o17x1202,
   o17x1179, o17x1185, o17x1063, o17x1203, o17x1204] q17x1f1_part_0080 q17x1f1_part_0081
    q17x1f1_part_0086 q17x1f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0093 : Tree := (.split [o17x1081, o17x1082, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1150, o17x1151,
   o17x1096, o17x1152, o17x1127, o17x1098, o17x1153, o17x1128, o17x1050, o17x1052, o17x1146,
   o17x1142, o17x1154, o17x1155, o17x1156, o17x1157, o17x1158, o17x1060, o17x1159, o17x1160,
   o17x1161, o17x1162, o17x1066, o17x1163, o17x1164, o17x1165, o17x1166, o17x1167] q17x1f1_part_0053
    q17x1f1_part_0058 q17x1f1_part_0075 q17x1f1_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0094 : Tree := (.leaf [o17x777, o17x1187, o17x815,
   o17x1042, o17x1225, o17x1226, o17x1227])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0095 : Tree := (.leaf [o17x1187, o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0096 : Tree := (.leaf [o17x1082,o17x1147,o17x1128,o17x1237])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0097 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0098 : Tree := (.leaf
    [o17x815,o17x1082,o17x1147,o17x1042,o17x1128])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0099 : Tree := (.split [o17x1228, o17x1229, o17x943, o17x944,
    o17x1111, o17x1230, o17x1175, o17x930, o17x1231,
   o17x1232, o17x1233, o17x967, o17x1234, o17x1067, o17x1165, o17x1235, o17x1236, o17x1167]
    q17x1f1_part_0095 q17x1f1_part_0096 q17x1f1_part_0097 q17x1f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0100 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0101 : Tree := (.leaf [o17x1240])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0102 : Tree := (.leaf [o17x1241,o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0103 : Tree := (.leaf [o17x815])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0104 : Tree := (.split [o17x777, o17x1187, o17x1229,
    o17x1238, o17x1239, o17x1102, o17x1175, o17x930, o17x1067,
   o17x1226] q17x1f1_part_0100 q17x1f1_part_0101 q17x1f1_part_0102 q17x1f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0105 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0106 : Tree := (.leaf [o17x1082,o17x943,o17x1131])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0107 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0108 : Tree := (.leaf [o17x1082,o17x1238,o17x1099,o17x1244])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0109 : Tree := (.split [o17x815, o17x1084, o17x1042,
    o17x1096, o17x1048, o17x1242, o17x1239, o17x944, o17x1102,
   o17x1175, o17x930, o17x1165, o17x1070, o17x1243] q17x1f1_part_0105 q17x1f1_part_0106
    q17x1f1_part_0107 q17x1f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0110 : Tree := (.split [o17x1140, o17x1081, o17x1137,
    o17x1085, o17x1086,
   o17x1043, o17x1044, o17x1089, o17x1046, o17x1047, o17x1094, o17x1098, o17x1049, o17x1217,
   o17x945, o17x1056, o17x1058, o17x1138, o17x1195, o17x1115, o17x1116, o17x1218, o17x1219,
   o17x1220, o17x1221, o17x1222, o17x1223, o17x1224] q17x1f1_part_0094 q17x1f1_part_0099
    q17x1f1_part_0104 q17x1f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0111 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0112 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0113 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0114 : Tree := (.leaf [o17x1049])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0115 : Tree := (.split [o17x1081, o17x1086,
   o17x895, o17x963, o17x943, o17x1231, o17x1249] q17x1f1_part_0111 q17x1f1_part_0112
    q17x1f1_part_0113 q17x1f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0116 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0117 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0118 : Tree := (.leaf [o17x1251,o17x1249])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0119 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0120 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0121 : Tree := (.leaf [o17x1173,o17x1249,o17x1252])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0122 : Tree := (.split
    [o17x1081,o17x1086,o17x1241,o17x1250,o17x1234] q17x1f1_part_0118 q17x1f1_part_0119
    q17x1f1_part_0120 q17x1f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0123 : Tree := (.split [o17x901, o17x1082, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1171, o17x970, o17x971,
   o17x1127, o17x1153, o17x1128, o17x944, o17x1230, o17x1189, o17x1245, o17x1175, o17x930,
   o17x1154, o17x1182, o17x1190, o17x1246, o17x1115, o17x1116, o17x1247, o17x948, o17x1237,
   o17x1248, o17x1222, o17x957, o17x1066, o17x1165, o17x1181] q17x1f1_part_0115 q17x1f1_part_0116
    q17x1f1_part_0117 q17x1f1_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0124 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0126 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0128 : Tree := (.split [o17x1137, o17x1220] q17x1f1_part_0124
    q17x1f1_part_0125 q17x1f1_part_0126 q17x1f1_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0129 : Tree := (.leaf [o17x962,o17x901,o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0130 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0131 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0132 : Tree := (.leaf [o17x965])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0134 : Tree := (.split [o17x1082,o17x1137] q17x1f1_part_0130
    q17x1f1_part_0131 q17x1f1_part_0132 q17x1f1_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0136 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0139 : Tree := (.split [o17x1082,o17x1137] q17x1f1_part_0135
    q17x1f1_part_0136 q17x1f1_part_0137 q17x1f1_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0140 : Tree := (.split [o17x1187, o17x1228, o17x1229,
    o17x1251, o17x1086, o17x1043, o17x1240, o17x895, o17x963,
   o17x1171, o17x970, o17x971, o17x1127, o17x1217, o17x944, o17x1230, o17x1253, o17x945,
   o17x1056, o17x1175, o17x930, o17x1129, o17x1182, o17x1246, o17x1232, o17x1233, o17x1219,
   o17x1237, o17x1254, o17x1248, o17x957, o17x1067, o17x1223] q17x1f1_part_0128 q17x1f1_part_0129
    q17x1f1_part_0134 q17x1f1_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0141 : Tree := (.leaf [o17x1109, o17x1140])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0142 : Tree := (.leaf [o17x1147,o17x930,o17x1222,o17x1181])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0143 : Tree := (.leaf
    [o17x1140,o17x1147,o17x930,o17x1249,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0144 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0145 : Tree := (.split [o17x815, o17x1137, o17x1085,
    o17x1048, o17x1099,
   o17x1239, o17x1051, o17x1102, o17x1056, o17x1058, o17x1121] q17x1f1_part_0141 q17x1f1_part_0142
    q17x1f1_part_0143 q17x1f1_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0146 : Tree := (.leaf [o17x1251, o17x970, o17x1055, o17x1058,
    o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0147 : Tree := (.leaf [o17x970,o17x1172,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0148 : Tree := (.leaf [o17x970,o17x1055,o17x1249,o17x1222])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0149 : Tree := (.leaf [o17x1168,o17x1087,o17x1172])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0150 : Tree := (.split [o17x901, o17x1147, o17x1148,
    o17x1171, o17x1182, o17x1195, o17x1234, o17x1181] q17x1f1_part_0146 q17x1f1_part_0147
    q17x1f1_part_0148 q17x1f1_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0151 : Tree := (.leaf [o17x815, o17x1140, o17x1085,
    o17x1042])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0152 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0153 : Tree := (.leaf [o17x815,o17x1140,o17x1229])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0154 : Tree := (.leaf [o17x815,o17x1137,o17x1085])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0155 : Tree := (.split [o17x1147, o17x1251, o17x970, o17x971,
    o17x1046, o17x1135, o17x1217, o17x1230, o17x1055,
   o17x1056, o17x930, o17x1182, o17x1058, o17x1195, o17x1249, o17x1222, o17x1256, o17x1181,
   o17x1223] q17x1f1_part_0151 q17x1f1_part_0152 q17x1f1_part_0153 q17x1f1_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0156 : Tree := (.leaf [o17x815, o17x1109, o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0157 : Tree := (.leaf [o17x901,o17x1168])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0158 : Tree := (.leaf [o17x930,o17x1223])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0159 : Tree := (.leaf [o17x1109,o17x1084,o17x1095])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0160 : Tree := (.split [o17x1085, o17x1147, o17x1087,
    o17x1173, o17x1046, o17x1135, o17x1048, o17x1099,
   o17x1051, o17x1055, o17x1130, o17x1181] q17x1f1_part_0156 q17x1f1_part_0157 q17x1f1_part_0158
    q17x1f1_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0161 : Tree := (.split [o17x1040, o17x1081, o17x1082,
    o17x1086, o17x1044, o17x1047, o17x1094, o17x1096,
   o17x1152, o17x1127, o17x1098, o17x1153, o17x1049, o17x1128, o17x1111, o17x1175, o17x1129,
   o17x1138, o17x1115, o17x1255, o17x1231, o17x1116, o17x1247, o17x1232, o17x1131, o17x1060,
   o17x1159, o17x1161, o17x1132, o17x1066, o17x1067, o17x1165, o17x1070, o17x1235, o17x1243,
   o17x1136, o17x1166, o17x1167] q17x1f1_part_0145 q17x1f1_part_0150 q17x1f1_part_0155
    q17x1f1_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0162 : Tree := (.split [o17x1108, o17x1133, o17x1041,
    o17x1123, o17x1208, o17x1209, o17x1045, o17x1170,
   o17x1210, o17x1211, o17x1141, o17x1188, o17x1097, o17x1050, o17x1212, o17x1112, o17x1053,
   o17x1114, o17x1142, o17x1213, o17x1214, o17x1157, o17x1059, o17x1178, o17x1163, o17x1184,
   o17x1215, o17x1216, o17x1075] q17x1f1_part_0110 q17x1f1_part_0123 q17x1f1_part_0140
    q17x1f1_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0163 : Tree := (.leaf [o17x1186, o17x778, o17x810,
   o17x1043, o17x1272, o17x1273, o17x1274])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0164 : Tree := (.leaf [o17x1186, o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0165 : Tree := (.leaf [o17x1081,o17x1143,o17x1127,o17x1284])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0166 : Tree := (.leaf
    [o17x810,o17x1081,o17x1143,o17x1043,o17x1127])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0167 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0168 : Tree := (.split [o17x1275, o17x1276, o17x1003,
    o17x1277, o17x1005, o17x1114, o17x1174, o17x991,
   o17x1278, o17x1279, o17x1025, o17x1280, o17x1061, o17x1160, o17x1281, o17x1282, o17x1283,
   o17x1166] q17x1f1_part_0164 q17x1f1_part_0165 q17x1f1_part_0166 q17x1f1_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0169 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0170 : Tree := (.leaf [o17x1081,o17x1003,o17x1132])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0171 : Tree := (.leaf [o17x1081,o17x1288,o17x1097,o17x1289])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0172 : Tree := (.leaf [o17x1186])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0173 : Tree := (.split [o17x810, o17x1085, o17x1043,
    o17x1098, o17x1049, o17x1285, o17x1286, o17x1005,
   o17x1100, o17x1174, o17x991, o17x1160, o17x1063, o17x1287] q17x1f1_part_0169 q17x1f1_part_0170
    q17x1f1_part_0171 q17x1f1_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0174 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0175 : Tree := (.leaf [o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0176 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0177 : Tree := (.leaf [o17x1292,o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0178 : Tree := (.split [o17x1186, o17x778, o17x1276,
    o17x1288, o17x1277, o17x1100, o17x1290, o17x991, o17x1061,
   o17x1273] q17x1f1_part_0174 q17x1f1_part_0175 q17x1f1_part_0176 q17x1f1_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0179 : Tree := (.split [o17x1110, o17x1082, o17x1083,
    o17x1084, o17x1042,
   o17x1087, o17x1045, o17x1092, o17x1046, o17x1047, o17x1095, o17x1096, o17x1048, o17x1264,
   o17x1006, o17x1054, o17x1057, o17x1139, o17x1115, o17x1205, o17x1116, o17x1265, o17x1266,
   o17x1267, o17x1268, o17x1269, o17x1270, o17x1271] q17x1f1_part_0163 q17x1f1_part_0168
    q17x1f1_part_0173 q17x1f1_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0180 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0181 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0182 : Tree := (.leaf [o17x1048])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0183 : Tree := (.leaf [o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0184 : Tree := (.split [o17x1082, o17x1087, o17x897,
    o17x1023, o17x1003, o17x1278, o17x1296] q17x1f1_part_0180 q17x1f1_part_0181 q17x1f1_part_0182
    q17x1f1_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0185 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0186 : Tree := (.leaf [o17x1298,o17x1296])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0187 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0188 : Tree := (.leaf [o17x1171,o17x1296,o17x1299])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0189 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0190 : Tree := (.split
    [o17x1082,o17x1087,o17x1292,o17x1297,o17x1280] q17x1f1_part_0186 q17x1f1_part_0187
    q17x1f1_part_0188 q17x1f1_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0191 : Tree := (.leaf [o17x877,o17x1207])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0192 : Tree := (.split [o17x900, o17x1081, o17x1147,
    o17x1143, o17x1148, o17x1149, o17x1029, o17x1030,
   o17x1173, o17x1152, o17x1127, o17x1128, o17x1277, o17x1199, o17x1005, o17x1293, o17x1290,
   o17x991, o17x1200, o17x1183, o17x1155, o17x1115, o17x1255, o17x1294, o17x1116, o17x1022,
   o17x1060, o17x1179, o17x1160, o17x1266, o17x1284, o17x1295, o17x1009, o17x1270] q17x1f1_part_0184
    q17x1f1_part_0185 q17x1f1_part_0190 q17x1f1_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0193 : Tree := (.leaf [o17x1108, o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0194 : Tree := (.leaf [o17x1143,o17x991,o17x1179,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0195 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0196 : Tree := (.leaf
    [o17x1110,o17x1143,o17x991,o17x1296,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0197 : Tree := (.split [o17x810, o17x1083, o17x1084,
    o17x1097, o17x1049,
   o17x1286, o17x1053, o17x1100, o17x1054, o17x1057, o17x1122] q17x1f1_part_0193 q17x1f1_part_0194
    q17x1f1_part_0195 q17x1f1_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0198 : Tree := (.leaf [o17x1298, o17x1029, o17x811, o17x1057,
    o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0199 : Tree := (.leaf [o17x1029,o17x1170,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0200 : Tree := (.leaf [o17x1169,o17x1086,o17x1170])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0201 : Tree := (.leaf [o17x1029,o17x811,o17x1296,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0202 : Tree := (.split [o17x900, o17x1143, o17x1149,
    o17x1173, o17x1183, o17x1205, o17x1280, o17x1179] q17x1f1_part_0198 q17x1f1_part_0199
    q17x1f1_part_0200 q17x1f1_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0203 : Tree := (.leaf [o17x810, o17x1108, o17x1083])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0204 : Tree := (.leaf [o17x900,o17x1169])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0205 : Tree := (.leaf [o17x1108,o17x1085,o17x1094])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0206 : Tree := (.leaf [o17x991,o17x1266])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0207 : Tree := (.split [o17x1084, o17x1143, o17x1086,
    o17x1171, o17x1047, o17x1301, o17x1097, o17x1049,
   o17x1053, o17x811, o17x1129, o17x1179] q17x1f1_part_0203 q17x1f1_part_0204 q17x1f1_part_0205
    q17x1f1_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0208 : Tree := (.leaf [o17x810, o17x1110, o17x1084,
    o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0209 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0210 : Tree := (.leaf [o17x810,o17x1083,o17x1084])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0211 : Tree := (.leaf [o17x810,o17x1110,o17x1276])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0212 : Tree := (.split [o17x1143, o17x1298, o17x1029,
    o17x1030, o17x1047, o17x1301, o17x1277, o17x1264,
   o17x811, o17x991, o17x1054, o17x1057, o17x1205, o17x1296, o17x1302, o17x1179, o17x1266,
   o17x1270] q17x1f1_part_0208 q17x1f1_part_0209 q17x1f1_part_0210 q17x1f1_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0213 : Tree := (.split [o17x1041, o17x1081, o17x1082,
    o17x1087, o17x1045, o17x1046, o17x1095, o17x1096,
   o17x1152, o17x1127, o17x1048, o17x1098, o17x1153, o17x1128, o17x1114, o17x1174, o17x1139,
   o17x1130, o17x1278, o17x1115, o17x1255, o17x1116, o17x1247, o17x1279, o17x1131, o17x1060,
   o17x1061, o17x1160, o17x1063, o17x1132, o17x1066, o17x1163, o17x1164, o17x1282, o17x1287,
   o17x1166, o17x1300, o17x1167] q17x1f1_part_0197 q17x1f1_part_0202 q17x1f1_part_0207
    q17x1f1_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0214 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0217 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0218 : Tree := (.split [o17x1083,
   o17x1267] q17x1f1_part_0214 q17x1f1_part_0215 q17x1f1_part_0216 q17x1f1_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0219 : Tree := (.leaf [o17x877,o17x900,o17x1081])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0221 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0224 : Tree := (.split [o17x1081,o17x1083] q17x1f1_part_0220
    q17x1f1_part_0221 q17x1f1_part_0222 q17x1f1_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0225 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0226 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0228 : Tree := (.leaf [o17x1027])
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0229 : Tree := (.split [o17x1081,o17x1083] q17x1f1_part_0225
    q17x1f1_part_0226 q17x1f1_part_0227 q17x1f1_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0230 : Tree := (.split [o17x1186, o17x1275, o17x1276,
    o17x1298, o17x1042, o17x1087, o17x1291, o17x1029,
   o17x1030, o17x897, o17x1173, o17x1023, o17x1128, o17x1277, o17x1264, o17x1005, o17x1303,
   o17x1006, o17x1290, o17x991, o17x1054, o17x1130, o17x1183, o17x1294, o17x1279, o17x1022,
   o17x1061, o17x1266, o17x1284, o17x1304, o17x1295, o17x1281, o17x1269] q17x1f1_part_0218
    q17x1f1_part_0219 q17x1f1_part_0224 q17x1f1_part_0229)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0231 : Tree := (.split [o17x1109, o17x1040, o17x1134,
    o17x1124, o17x1208, o17x1209, o17x1044, o17x1172,
   o17x1257, o17x1258, o17x1144, o17x1145, o17x1198, o17x1051, o17x1111, o17x1052, o17x1259,
   o17x1113, o17x1146, o17x1260, o17x1261, o17x1156, o17x1159, o17x1185, o17x1065, o17x1180,
   o17x1262, o17x1263, o17x1073] q17x1f1_part_0179 q17x1f1_part_0192 q17x1f1_part_0213
    q17x1f1_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x1f1_part_0232 : Tree := (.split [] q17x1f1_part_0040 q17x1f1_part_0093
    q17x1f1_part_0162 q17x1f1_part_0231)

/-- Generated certificate tree. -/
noncomputable def q17x1f1 : Tree := q17x1f1_part_0232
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
