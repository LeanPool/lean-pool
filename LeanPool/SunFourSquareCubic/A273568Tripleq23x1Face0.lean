/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x1f0` for the tripleq23x1face0 case. -/
noncomputable def q23x1f0_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0001 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0002 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0003 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0004 : Tree := (.split [] q23x1f0_part_0000 q23x1f0_part_0001
    q23x1f0_part_0002 q23x1f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0005 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0006 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0007 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0008 : Tree := (.split [o23x993, o23x994, o23x995, o23x996,
    o23x997, o23x998, o23x999, o23x1000, o23x1001,
    o23x1002, o23x1003, o23x1004, o23x1005, o23x1006, o23x1007, o23x1008, o23x1009, o23x1010,
    o23x1011, o23x1012, o23x1013, o23x1014, o23x1015, o23x1016, o23x1017, o23x1018, o23x1019,
    o23x1020, o23x1021, o23x1022, o23x1023, o23x1024, o23x1025, o23x1026, o23x1027, o23x1028,
    o23x1029, o23x1030, o23x1031, o23x1032, o23x1033, o23x1034] q23x1f0_part_0004 q23x1f0_part_0005
    q23x1f0_part_0006 q23x1f0_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0009 : Tree := (.leaf [o23x997, o23x1007, o23x1012])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0010 : Tree := (.leaf [o23x1074,o23x1075])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0011 : Tree := (.leaf [o23x998,o23x1012])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0012 : Tree := (.leaf [o23x997,o23x1007])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0013 : Tree := (.split [o23x993, o23x994, o23x1001, o23x1003,
    o23x1069,
   o23x1070, o23x1015, o23x1071, o23x1072, o23x1016, o23x1019, o23x1022, o23x1073, o23x1031]
    q23x1f0_part_0009 q23x1f0_part_0010 q23x1f0_part_0011 q23x1f0_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0014 : Tree := (.leaf [o23x993, o23x994, o23x1001, o23x1003])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0015 : Tree := (.leaf
    [o23x1092,o23x1093,o23x1094,o23x1095,o23x1096,o23x1097])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0016 : Tree := (.leaf
    [o23x993,o23x994,o23x1093,o23x1003,o23x1095,o23x1074])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0017 : Tree := (.leaf
    [o23x993,o23x994,o23x1092,o23x1094,o23x1001,o23x1075])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0018 : Tree := (.split [o23x1076, o23x1077, o23x1078,
    o23x1079, o23x1080, o23x1081, o23x1071, o23x1072,
   o23x1082, o23x1083, o23x1084, o23x1085, o23x1086, o23x1087, o23x1088, o23x1089, o23x1090,
   o23x1091] q23x1f0_part_0014 q23x1f0_part_0015 q23x1f0_part_0016 q23x1f0_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0019 : Tree := (.leaf [o23x1069, o23x1015, o23x1019])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0021 : Tree := (.leaf [o23x1015,o23x1019])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0022 : Tree := (.leaf [o23x1069,o23x1015,o23x1019])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0023 : Tree := (.split [o23x993, o23x994, o23x1093, o23x1001,
    o23x1003, o23x1095, o23x1076, o23x1078, o23x1074,
   o23x1098] q23x1f0_part_0019 q23x1f0_part_0020 q23x1f0_part_0021 q23x1f0_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0024 : Tree := (.leaf [o23x1070, o23x1016, o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0026 : Tree := (.leaf [o23x1070,o23x1016,o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0027 : Tree := (.leaf [o23x1016,o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0028 : Tree := (.split [o23x993, o23x994, o23x1092, o23x1094,
    o23x1001, o23x1003, o23x1077, o23x1079, o23x1075,
   o23x1099] q23x1f0_part_0024 q23x1f0_part_0025 q23x1f0_part_0026 q23x1f0_part_0027)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0029 : Tree := (.split [o23x1035, o23x1036, o23x1037,
    o23x1038, o23x1005, o23x1006, o23x1039, o23x1040,
   o23x1041, o23x1042, o23x1043, o23x1044, o23x1045, o23x1046, o23x1047, o23x1048, o23x1049,
   o23x1050, o23x1051, o23x1052, o23x1053, o23x1054, o23x1055, o23x1056, o23x1057, o23x1058,
   o23x1059, o23x1060, o23x1061, o23x1062, o23x1027, o23x1034, o23x1063, o23x1064, o23x1065,
   o23x1066, o23x1067, o23x1068] q23x1f0_part_0013 q23x1f0_part_0018 q23x1f0_part_0023
    q23x1f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0030 : Tree := (.leaf [o23x997])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0031 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0032 : Tree := (.leaf [o23x1106,o23x1107,o23x1108])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0033 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0034 : Tree := (.split [o23x1103, o23x1104, o23x1018,
    o23x1105] q23x1f0_part_0030 q23x1f0_part_0031 q23x1f0_part_0032 q23x1f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0035 : Tree := (.leaf [o23x1103,o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0036 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0037 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0038 : Tree := (.leaf [o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0039 : Tree := (.leaf [o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0040 : Tree := (.split
    [o23x1103,o23x1104,o23x1106,o23x1107,o23x1105,o23x1108] q23x1f0_part_0036 q23x1f0_part_0037
    q23x1f0_part_0038 q23x1f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0041 : Tree := (.leaf
    [o23x1036,o23x998,o23x999,o23x1110,o23x1016])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0042 : Tree := (.split [o23x993, o23x994, o23x1035, o23x1100,
    o23x995, o23x1000, o23x1037, o23x1002, o23x1003,
   o23x1005, o23x1043, o23x1012, o23x1070, o23x1074, o23x1013, o23x1047, o23x1014, o23x1015,
   o23x1071, o23x1101, o23x1102, o23x1022, o23x1025, o23x1026, o23x1032, o23x1034, o23x1066]
    q23x1f0_part_0034 q23x1f0_part_0035 q23x1f0_part_0040 q23x1f0_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0043 : Tree := (.leaf [o23x998])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0044 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0045 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0046 : Tree := (.leaf [o23x1115,o23x1116,o23x1117])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0047 : Tree := (.split [o23x1113, o23x1100, o23x1114,
    o23x1017] q23x1f0_part_0043 q23x1f0_part_0044 q23x1f0_part_0045 q23x1f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0048 : Tree := (.leaf [o23x1113,o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0049 : Tree := (.leaf
    [o23x1035,o23x997,o23x1004,o23x1118,o23x1015])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0050 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0051 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0052 : Tree := (.leaf [o23x1035])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0053 : Tree := (.leaf [o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0054 : Tree := (.split
    [o23x1113,o23x1100,o23x1115,o23x1116,o23x1114,o23x1117] q23x1f0_part_0050 q23x1f0_part_0051
    q23x1f0_part_0052 q23x1f0_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0055 : Tree := (.split [o23x993, o23x994, o23x1036, o23x1104,
    o23x996, o23x1000, o23x1001, o23x1038, o23x1002,
   o23x1006, o23x1069, o23x1007, o23x1041, o23x1013, o23x1048, o23x1075, o23x1014, o23x1111,
   o23x1072, o23x1016, o23x1112, o23x1019, o23x1023, o23x1024, o23x1027, o23x1030, o23x1067]
    q23x1f0_part_0047 q23x1f0_part_0048 q23x1f0_part_0049 q23x1f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0056 : Tree := (.split [o23x955, o23x956, o23x957, o23x958,
    o23x959, o23x960, o23x961, o23x962,
    o23x963, o23x964, o23x965, o23x966, o23x967, o23x968, o23x969, o23x970, o23x971, o23x972,
    o23x973, o23x974, o23x975, o23x976, o23x977, o23x978, o23x979, o23x980, o23x981, o23x982,
    o23x983, o23x984, o23x985, o23x986, o23x987, o23x988, o23x989, o23x990, o23x991, o23x992]
    q23x1f0_part_0008 q23x1f0_part_0029 q23x1f0_part_0042 q23x1f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0057 : Tree := (.leaf [o23x1035, o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0058 : Tree := (.leaf [o23x1035,o23x1036])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0059 : Tree := (.leaf [o23x1035,o23x1078,o23x1179,o23x1180])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0060 : Tree := (.leaf [o23x1036,o23x1079,o23x1181,o23x1182])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0061 : Tree := (.split [o23x1092,
   o23x1093, o23x1094, o23x1095, o23x1171, o23x1172, o23x1049, o23x1173, o23x1174, o23x1052,
   o23x1175, o23x1176, o23x1177, o23x1178] q23x1f0_part_0057 q23x1f0_part_0058 q23x1f0_part_0059
    q23x1f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0062 : Tree := (.leaf [o23x1035, o23x1036, o23x1092,
    o23x1093, o23x1094, o23x1095, o23x1175, o23x1176,
   o23x1177, o23x1178])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0063 : Tree := (.leaf [o23x1078, o23x1074, o23x1175,
    o23x1177])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0064 : Tree := (.leaf
    [o23x1074,o23x1184,o23x1175,o23x1177,o23x1185,o23x1090])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0065 : Tree := (.leaf [o23x1078,o23x1074,o23x1184,o23x1088])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0066 : Tree := (.leaf
    [o23x1092,o23x1179,o23x1184,o23x1175,o23x1177])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0067 : Tree := (.split [o23x1035, o23x1093, o23x1094,
    o23x1095, o23x1013, o23x1171, o23x1172, o23x1180,
   o23x1178, o23x1183] q23x1f0_part_0063 q23x1f0_part_0064 q23x1f0_part_0065 q23x1f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0068 : Tree := (.leaf [o23x1079, o23x1075, o23x1176,
    o23x1178])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0069 : Tree := (.leaf
    [o23x1075,o23x1187,o23x1176,o23x1178,o23x1188,o23x1091])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0070 : Tree := (.leaf
    [o23x1093,o23x1187,o23x1181,o23x1176,o23x1178])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0071 : Tree := (.leaf [o23x1079,o23x1075,o23x1187,o23x1084])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0072 : Tree := (.split [o23x1036, o23x1092, o23x1094,
    o23x1095, o23x1171, o23x1172, o23x1014, o23x1177,
   o23x1182, o23x1186] q23x1f0_part_0068 q23x1f0_part_0069 q23x1f0_part_0070 q23x1f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0073 : Tree := (.split [o23x1154,
   o23x955, o23x1155, o23x956, o23x1156, o23x1040, o23x1041, o23x1043, o23x1045, o23x1047,
   o23x1048, o23x1080, o23x1050, o23x1081, o23x1051, o23x1157, o23x1158, o23x1159, o23x1160,
   o23x1085, o23x1086, o23x1161, o23x1162, o23x1163, o23x1087, o23x1089, o23x1164, o23x1165,
   o23x1166, o23x1065, o23x1068, o23x1167, o23x1168, o23x1169, o23x1170] q23x1f0_part_0061
    q23x1f0_part_0062 q23x1f0_part_0067 q23x1f0_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0074 : Tree := (.leaf [o23x1109, o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0075 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0076 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0077 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0078 : Tree := (.split [o23x1154, o23x1035, o23x1036,
    o23x955, o23x1092, o23x956, o23x1093, o23x1189, o23x1047,
   o23x1190, o23x1048, o23x1080, o23x1081, o23x1085, o23x1086, o23x1177, o23x1178, o23x1087,
   o23x1089] q23x1f0_part_0074 q23x1f0_part_0075 q23x1f0_part_0076 q23x1f0_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0079 : Tree := (.leaf [o23x1156, o23x1040, o23x1086,
    o23x1088, o23x1183])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0080 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0081 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0082 : Tree := (.leaf
    [o23x1156,o23x1040,o23x1189,o23x1086,o23x1177,o23x1089])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0083 : Tree := (.split [o23x1207, o23x1078, o23x1043,
    o23x1045, o23x1074, o23x1208, o23x1209,
   o23x1210] q23x1f0_part_0079 q23x1f0_part_0080 q23x1f0_part_0081 q23x1f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0084 : Tree := (.leaf [o23x1192,o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0085 : Tree := (.leaf [o23x1192,o23x1078])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0086 : Tree := (.leaf [o23x1092, o23x1040,
   o23x1045, o23x1175])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0087 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0088 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0089 : Tree := (.leaf [o23x1092,o23x1045,o23x1014])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0090 : Tree := (.split [o23x1036, o23x1189, o23x1086,
    o23x1177, o23x1185, o23x1089] q23x1f0_part_0086 q23x1f0_part_0087 q23x1f0_part_0088
    q23x1f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0091 : Tree := (.split [o23x1154, o23x1035, o23x955, o23x956,
    o23x1093, o23x1095, o23x1193, o23x1013, o23x1047,
   o23x1048, o23x1184, o23x1080, o23x1081, o23x1051, o23x1181, o23x1160, o23x1194, o23x1085,
   o23x1195, o23x1161, o23x1162, o23x1196, o23x1197, o23x1163, o23x1198, o23x1199, o23x1178,
   o23x1087, o23x1200, o23x1201, o23x1202, o23x1203, o23x1204, o23x1205, o23x1090, o23x990,
   o23x1206] q23x1f0_part_0083 q23x1f0_part_0084 q23x1f0_part_0085 q23x1f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0092 : Tree := (.leaf [o23x1155, o23x1045, o23x1084,
    o23x1087, o23x1229])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0093 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0094 : Tree := (.leaf
    [o23x1155,o23x1045,o23x1190,o23x1085,o23x1178,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0095 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0096 : Tree := (.split [o23x1040, o23x1041, o23x1079,
    o23x1225, o23x1226, o23x1075, o23x1227,
   o23x1228] q23x1f0_part_0092 q23x1f0_part_0093 q23x1f0_part_0094 q23x1f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0097 : Tree := (.leaf [o23x1191,o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0098 : Tree := (.leaf [o23x1093, o23x1040,
   o23x1045, o23x1176])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0099 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0100 : Tree := (.leaf [o23x1093,o23x1040,o23x1013])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0101 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0102 : Tree := (.split [o23x1035, o23x1190, o23x1085,
    o23x1178, o23x1087, o23x1188] q23x1f0_part_0098 q23x1f0_part_0099 q23x1f0_part_0100
    q23x1f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0103 : Tree := (.leaf [o23x1191,o23x1079])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0104 : Tree := (.split [o23x1154, o23x1036, o23x955,
    o23x1092, o23x956, o23x1094, o23x1211, o23x1047, o23x1048,
   o23x1014, o23x1179, o23x1080, o23x1050, o23x1081, o23x1187, o23x1212, o23x1159, o23x1086,
   o23x1177, o23x1213, o23x1214, o23x1215, o23x1216, o23x1217, o23x1089, o23x1200, o23x1218,
   o23x1165, o23x1166, o23x1219, o23x1220, o23x1221, o23x1222, o23x1223, o23x1091, o23x1224,
   o23x989] q23x1f0_part_0096 q23x1f0_part_0097 q23x1f0_part_0102 q23x1f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0105 : Tree := (.split [o23x1037, o23x1038, o23x1120,
    o23x1042, o23x1044, o23x1121, o23x1122, o23x1123,
   o23x1124, o23x1125, o23x1126, o23x1127, o23x1057, o23x1058, o23x1061, o23x1062, o23x1128,
   o23x1129, o23x1130, o23x1131, o23x1132, o23x1133, o23x1134, o23x1135, o23x1136, o23x1137,
   o23x1138, o23x1139, o23x1140, o23x1141, o23x1142, o23x1143, o23x1144, o23x1145, o23x1146,
   o23x1147, o23x1148, o23x1149, o23x1150, o23x1151, o23x1152, o23x1153] q23x1f0_part_0073
    q23x1f0_part_0078 q23x1f0_part_0091 q23x1f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0106 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0108 : Tree := (.leaf [o23x1258,o23x1259])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0109 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0110 : Tree := (.split [o23x993, o23x1109, o23x1103,
    o23x1256, o23x963, o23x1257] q23x1f0_part_0106 q23x1f0_part_0107 q23x1f0_part_0108
    q23x1f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0111 : Tree := (.leaf [o23x993, o23x1109])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0112 : Tree := (.leaf
    [o23x1038,o23x966,o23x1122,o23x1194,o23x1271,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0113 : Tree := (.leaf [o23x1109,o23x1003,o23x966,o23x1194])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0114 : Tree := (.leaf
    [o23x993,o23x1038,o23x1003,o23x966,o23x1122,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0115 : Tree := (.split [o23x1260, o23x1261, o23x1096,
    o23x1080, o23x1262, o23x1263, o23x1264, o23x1160,
   o23x1265, o23x1266, o23x1267, o23x1268, o23x1269, o23x1163, o23x1270, o23x1147] q23x1f0_part_0111
    q23x1f0_part_0112 q23x1f0_part_0113 q23x1f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0116 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0117 : Tree := (.leaf [o23x1194,o23x1269,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0118 : Tree := (.leaf [o23x1269,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0119 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0120 : Tree := (.split [o23x1109, o23x1103, o23x1261,
    o23x1256, o23x1003, o23x1014, o23x1080, o23x1262,
   o23x1266, o23x1268, o23x1147, o23x1272] q23x1f0_part_0116 q23x1f0_part_0117 q23x1f0_part_0118
    q23x1f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0121 : Tree := (.leaf [o23x994, o23x1109, o23x1103])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0122 : Tree := (.leaf [o23x1260,o23x968,o23x1160,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0123 : Tree := (.leaf [o23x1109,o23x1103,o23x1256,o23x1257])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0124 : Tree := (.leaf
    [o23x994,o23x1002,o23x1006,o23x1122,o23x1015,o23x1127,o23x1062,o23x1022])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0125 : Tree := (.split [o23x993, o23x1038, o23x1003,
    o23x1273, o23x963, o23x1014, o23x966, o23x1274, o23x1032,
   o23x1275, o23x1270, o23x1147] q23x1f0_part_0121 q23x1f0_part_0122 q23x1f0_part_0123
    q23x1f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0126 : Tree := (.split [o23x1100, o23x1000, o23x1244,
   o23x958, o23x959, o23x1245, o23x1246, o23x1247, o23x1040, o23x1078, o23x1248, o23x964,
   o23x1070, o23x1249, o23x1250, o23x1251, o23x1056, o23x1252, o23x1253, o23x974, o23x1061,
   o23x976, o23x1025, o23x1026, o23x1162, o23x1063, o23x1254, o23x1066, o23x1255] q23x1f0_part_0110
    q23x1f0_part_0115 q23x1f0_part_0120 q23x1f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0127 : Tree := (.leaf [o23x1284, o23x1000, o23x958,
   o23x1038, o23x1268])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0128 : Tree := (.leaf [o23x1192,o23x1284,o23x1285])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0129 : Tree := (.leaf
    [o23x1284,o23x1000,o23x958,o23x1286,o23x1287,o23x1268])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0130 : Tree := (.leaf [o23x958,o23x1038,o23x1137,o23x1150])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0131 : Tree := (.split [o23x1244, o23x1247, o23x1040,
    o23x1053, o23x1255] q23x1f0_part_0127 q23x1f0_part_0128 q23x1f0_part_0129 q23x1f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0132 : Tree := (.leaf [o23x1285])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0133 : Tree := (.leaf [o23x1285])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0134 : Tree := (.leaf [o23x1285])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0136 : Tree := (.split [o23x1192,o23x1284,o23x1288]
    q23x1f0_part_0132 q23x1f0_part_0133 q23x1f0_part_0134 q23x1f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0137 : Tree := (.leaf [o23x1247])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0139 : Tree := (.leaf [o23x1247])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0140 : Tree := (.leaf [o23x1247])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0141 : Tree := (.split [o23x1192,o23x1284,o23x1285]
    q23x1f0_part_0137 q23x1f0_part_0138 q23x1f0_part_0139 q23x1f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0142 : Tree := (.leaf [o23x1244, o23x958])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0143 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0144 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0145 : Tree := (.leaf [o23x958,o23x1048])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0146 : Tree := (.split [o23x1038, o23x1040, o23x1044,
    o23x1193, o23x1286, o23x1053, o23x1137, o23x1204,
   o23x1255, o23x1150] q23x1f0_part_0142 q23x1f0_part_0143 q23x1f0_part_0144 q23x1f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0147 : Tree := (.split [o23x1276, o23x1277, o23x1078,
    o23x1208, o23x1278, o23x1096, o23x1279, o23x1209,
   o23x1184, o23x1080, o23x1280, o23x1181, o23x1122, o23x1160, o23x1281, o23x1194, o23x1127,
   o23x1249, o23x1162, o23x1133, o23x1197, o23x1163, o23x1136, o23x1178, o23x1087, o23x1088,
   o23x1200, o23x1201, o23x1282, o23x1283, o23x1143, o23x1147, o23x1151, o23x1206] q23x1f0_part_0131
    q23x1f0_part_0136 q23x1f0_part_0141 q23x1f0_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0148 : Tree := (.leaf [o23x966, o23x1251])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0149 : Tree := (.leaf [o23x1096,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0151 : Tree := (.leaf [o23x1096,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0152 : Tree := (.split [o23x1100, o23x958, o23x964,
   o23x1252, o23x1293] q23x1f0_part_0148 q23x1f0_part_0149 q23x1f0_part_0150 q23x1f0_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0153 : Tree := (.leaf [o23x1276,o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0154 : Tree := (.leaf [o23x958,o23x964])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0155 : Tree := (.leaf [o23x1192])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0156 : Tree := (.leaf [o23x964,o23x1296])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0157 : Tree := (.leaf [o23x958,o23x964])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0158 : Tree := (.split
    [o23x1294,o23x1096,o23x1287,o23x1295,o23x1087,o23x1293] q23x1f0_part_0154 q23x1f0_part_0155
    q23x1f0_part_0156 q23x1f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0159 : Tree := (.leaf [o23x1100])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0160 : Tree := (.leaf [o23x1293])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0161 : Tree := (.leaf [o23x1297,o23x1293])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0162 : Tree := (.leaf [o23x1151])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0163 : Tree := (.split
    [o23x958,o23x964,o23x1096,o23x1279,o23x1251,o23x1087] q23x1f0_part_0159 q23x1f0_part_0160
    q23x1f0_part_0161 q23x1f0_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0164 : Tree := (.split [o23x1109, o23x1260, o23x1261,
    o23x1000, o23x1244, o23x1247, o23x1040, o23x1078,
   o23x1248, o23x1193, o23x1080, o23x1289, o23x1262, o23x1264, o23x1281, o23x1194, o23x1127,
   o23x1249, o23x1250, o23x1056, o23x1290, o23x1266, o23x1253, o23x1268, o23x1269, o23x1291,
   o23x1163, o23x1292, o23x1063, o23x1147, o23x1272] q23x1f0_part_0152 q23x1f0_part_0153
    q23x1f0_part_0158 q23x1f0_part_0163)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0165 : Tree := (.leaf [o23x1036, o23x1100, o23x1003])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0166 : Tree := (.leaf
    [o23x1123,o23x1072,o23x1274,o23x1215,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0167 : Tree := (.leaf [o23x1100,o23x1003,o23x1274,o23x1163])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0168 : Tree := (.leaf
    [o23x1036,o23x1003,o23x1048,o23x1123,o23x1072])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0169 : Tree := (.split [o23x993, o23x1000, o23x1244, o23x959,
    o23x1273, o23x1006,
   o23x1247, o23x1044, o23x963, o23x966, o23x968, o23x1054, o23x1249, o23x1059, o23x1060,
   o23x1062, o23x1026, o23x1087, o23x1255] q23x1f0_part_0165 q23x1f0_part_0166 q23x1f0_part_0167
    q23x1f0_part_0168)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0170 : Tree := (.leaf [o23x1244, o23x1049, o23x1255])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0171 : Tree := (.leaf [o23x1184,o23x1255])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0172 : Tree := (.leaf [o23x1244,o23x1184,o23x1255])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0173 : Tree := (.leaf [o23x1156,o23x1086,o23x1089])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0174 : Tree := (.split [o23x1276, o23x1044, o23x1172,
    o23x1181, o23x1157, o23x1072, o23x1194, o23x1162,
   o23x1197, o23x1163, o23x1178, o23x1087] q23x1f0_part_0170 q23x1f0_part_0171 q23x1f0_part_0172
    q23x1f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0175 : Tree := (.leaf [o23x993, o23x1260,
   o23x1100, o23x966, o23x968])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0176 : Tree := (.leaf [o23x1276,o23x1072])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0177 : Tree := (.leaf [o23x993,o23x1260,o23x1261,o23x1100])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0178 : Tree := (.leaf
    [o23x993,o23x959,o23x1273,o23x1006,o23x966,o23x968,o23x1059,o23x1062])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0179 : Tree := (.split [o23x1000, o23x1244, o23x1247,
    o23x1289, o23x1262, o23x1263, o23x1123, o23x1054,
   o23x1194, o23x1249, o23x1250, o23x974, o23x1274, o23x1025, o23x1269, o23x1215, o23x1197,
   o23x1163, o23x1087, o23x1063, o23x1254, o23x1255, o23x1301] q23x1f0_part_0175 q23x1f0_part_0176
    q23x1f0_part_0177 q23x1f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0180 : Tree := (.leaf [o23x993, o23x1036,
   o23x1089])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0181 : Tree := (.leaf
    [o23x1276,o23x1156,o23x1162,o23x1180,o23x1178])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0182 : Tree := (.leaf
    [o23x1249,o23x1026,o23x1162,o23x1180,o23x1178,o23x1255])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0183 : Tree := (.leaf
    [o23x1036,o23x1094,o23x1077,o23x1097,o23x1082,o23x1089])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0184 : Tree := (.split [o23x959, o23x1302, o23x1044, o23x963,
    o23x1048, o23x965, o23x1049, o23x1081, o23x966,
   o23x1123, o23x968, o23x1072, o23x1054, o23x1303, o23x1250, o23x1059, o23x1060, o23x1062,
   o23x1304, o23x1086, o23x1163, o23x1087, o23x1063, o23x992] q23x1f0_part_0180 q23x1f0_part_0181
    q23x1f0_part_0182 q23x1f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0185 : Tree := (.split [o23x956, o23x1037, o23x958, o23x1038,
    o23x1298, o23x1040, o23x1042, o23x1078, o23x1096,
   o23x1080, o23x1122, o23x1053, o23x1160, o23x1281, o23x1127, o23x1056, o23x1252, o23x1057,
   o23x1267, o23x1061, o23x1299, o23x1136, o23x1088, o23x1139, o23x1270, o23x1147, o23x1066,
   o23x1151, o23x1300] q23x1f0_part_0169 q23x1f0_part_0174 q23x1f0_part_0179 q23x1f0_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0186 : Tree := (.split [o23x1035, o23x955, o23x1093, o23x960,
    o23x1095, o23x1076, o23x1230, o23x1120, o23x962,
   o23x1043, o23x1045, o23x1121, o23x1074, o23x1013, o23x1047, o23x1050, o23x1051, o23x1174,
   o23x1052, o23x1071, o23x1231, o23x1176, o23x1158, o23x970, o23x1055, o23x971, o23x1232,
   o23x1233, o23x1083, o23x1234, o23x1235, o23x1236, o23x1237, o23x1085, o23x1130, o23x979,
   o23x1098, o23x1238, o23x1239, o23x1240, o23x1241, o23x1142, o23x1203, o23x1144, o23x1242,
   o23x1091, o23x1243, o23x1068, o23x990, o23x1108] q23x1f0_part_0126 q23x1f0_part_0147
    q23x1f0_part_0164 q23x1f0_part_0185)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0187 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0189 : Tree := (.leaf [o23x993])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0190 : Tree := (.leaf [o23x1328,o23x1329])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0191 : Tree := (.split [o23x994, o23x1113, o23x1119,
    o23x1326, o23x962, o23x1327] q23x1f0_part_0187 q23x1f0_part_0188 q23x1f0_part_0189
    q23x1f0_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0192 : Tree := (.leaf [o23x994, o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0193 : Tree := (.leaf
    [o23x1037,o23x965,o23x1125,o23x1212,o23x1086,o23x1340])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0194 : Tree := (.leaf
    [o23x994,o23x1001,o23x1037,o23x965,o23x1125,o23x1086])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0195 : Tree := (.leaf [o23x1119,o23x1001,o23x965,o23x1212])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0196 : Tree := (.split [o23x1330, o23x1331, o23x1332,
    o23x1081, o23x1097, o23x1333, o23x1159, o23x1334,
   o23x1252, o23x1335, o23x1336, o23x1337, o23x1338, o23x1339, o23x1166, o23x1145] q23x1f0_part_0192
    q23x1f0_part_0193 q23x1f0_part_0194 q23x1f0_part_0195)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0197 : Tree := (.leaf [o23x993, o23x1113, o23x1119])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0198 : Tree := (.leaf [o23x1330,o23x1125,o23x1159,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0199 : Tree := (.leaf
    [o23x993,o23x1000,o23x1005,o23x1016,o23x1125,o23x1126,o23x1019,o23x1061])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0200 : Tree := (.leaf [o23x1113,o23x1119,o23x1326,o23x1327])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0201 : Tree := (.split [o23x994, o23x1001, o23x1037,
    o23x1341, o23x962, o23x1013, o23x965, o23x1342, o23x1030,
   o23x1337, o23x1343, o23x1145] q23x1f0_part_0197 q23x1f0_part_0198 q23x1f0_part_0199
    q23x1f0_part_0200)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0202 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0203 : Tree := (.leaf [o23x1212,o23x1338,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0204 : Tree := (.leaf [o23x994])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0205 : Tree := (.leaf [o23x1338,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0206 : Tree := (.split [o23x1113, o23x1119, o23x1331,
    o23x1001, o23x1326, o23x1013, o23x1332, o23x1081,
   o23x1335, o23x1339, o23x1145, o23x1344] q23x1f0_part_0202 q23x1f0_part_0203 q23x1f0_part_0204
    q23x1f0_part_0205)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0207 : Tree := (.split [o23x1104, o23x958, o23x959,
   o23x1002, o23x1317, o23x1318, o23x1230, o23x1069, o23x961, o23x1319, o23x1079, o23x1045,
   o23x1320, o23x1321, o23x971, o23x1058, o23x1267, o23x1059, o23x1322, o23x1323, o23x975,
   o23x1062, o23x1023, o23x1024, o23x1164, o23x1324, o23x1064, o23x1325, o23x1067] q23x1f0_part_0191
    q23x1f0_part_0196 q23x1f0_part_0201 q23x1f0_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0208 : Tree := (.leaf [o23x1349, o23x1037, o23x959,
   o23x1002, o23x1339])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0209 : Tree := (.leaf [o23x1191,o23x1349,o23x1350])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0210 : Tree := (.leaf [o23x1037,o23x959,o23x1131,o23x1149])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0211 : Tree := (.leaf
    [o23x1349,o23x959,o23x1002,o23x1351,o23x1352,o23x1339])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0212 : Tree := (.split [o23x1317, o23x1045, o23x1320,
    o23x1054, o23x1325] q23x1f0_part_0208 q23x1f0_part_0209 q23x1f0_part_0210 q23x1f0_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0213 : Tree := (.leaf [o23x1350])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0214 : Tree := (.leaf [o23x1350])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0216 : Tree := (.leaf [o23x1350])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0217 : Tree := (.split [o23x1191,o23x1349,o23x1277]
    q23x1f0_part_0213 q23x1f0_part_0214 q23x1f0_part_0215 q23x1f0_part_0216)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0218 : Tree := (.leaf [o23x959, o23x1317])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0219 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0220 : Tree := (.leaf [o23x959,o23x1047])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0221 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0222 : Tree := (.split [o23x1037, o23x1211, o23x1042,
    o23x1045, o23x1054, o23x1352, o23x1131, o23x1222,
   o23x1149, o23x1325] q23x1f0_part_0218 q23x1f0_part_0219 q23x1f0_part_0220 q23x1f0_part_0221)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0223 : Tree := (.leaf [o23x1320])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0225 : Tree := (.leaf [o23x1320])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0226 : Tree := (.leaf [o23x1320])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0227 : Tree := (.split [o23x1191,o23x1349,o23x1350]
    q23x1f0_part_0223 q23x1f0_part_0224 q23x1f0_part_0225 q23x1f0_part_0226)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0228 : Tree := (.split [o23x1154, o23x1079, o23x1044,
    o23x1226, o23x1179, o23x1279, o23x1081, o23x1187,
   o23x1227, o23x1280, o23x1345, o23x1097, o23x1125, o23x1126, o23x1321, o23x1212, o23x1346,
   o23x1159, o23x1084, o23x1086, o23x1177, o23x1347, o23x1214, o23x1215, o23x1134, o23x1348,
   o23x1200, o23x1139, o23x1141, o23x1166, o23x1220, o23x1145, o23x1148, o23x1224] q23x1f0_part_0212
    q23x1f0_part_0217 q23x1f0_part_0222 q23x1f0_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0229 : Tree := (.leaf [o23x1035, o23x1104, o23x1001])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0230 : Tree := (.leaf
    [o23x1071,o23x1124,o23x1342,o23x1200,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0231 : Tree := (.leaf
    [o23x1035,o23x1001,o23x1047,o23x1071,o23x1124])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0232 : Tree := (.leaf [o23x1104,o23x1001,o23x1342,o23x1166])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0233 : Tree := (.split [o23x994, o23x958, o23x1002, o23x1317,
    o23x1005, o23x1341,
   o23x962, o23x1042, o23x965, o23x1053, o23x969, o23x1321, o23x1055, o23x1056, o23x1061,
   o23x1023, o23x1086, o23x1325] q23x1f0_part_0229 q23x1f0_part_0230 q23x1f0_part_0231
    q23x1f0_part_0232)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0234 : Tree := (.leaf [o23x1317, o23x1052, o23x1325])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0235 : Tree := (.leaf [o23x1187,o23x1325])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0236 : Tree := (.leaf [o23x1155,o23x1085,o23x1087])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0237 : Tree := (.leaf [o23x1317,o23x1187,o23x1325])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0238 : Tree := (.split [o23x1154, o23x1042, o23x1171,
    o23x1179, o23x1071, o23x1158, o23x1212, o23x1086,
   o23x1177, o23x1215, o23x1200, o23x1166] q23x1f0_part_0234 q23x1f0_part_0235 q23x1f0_part_0236
    q23x1f0_part_0237)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0239 : Tree := (.leaf [o23x994, o23x1035,
   o23x1085])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0240 : Tree := (.leaf
    [o23x1154,o23x1155,o23x1085,o23x1200,o23x1182])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0241 : Tree := (.leaf
    [o23x1035,o23x1095,o23x1076,o23x1096,o23x1083,o23x1085])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0242 : Tree := (.leaf
    [o23x1321,o23x1023,o23x1177,o23x1200,o23x1182,o23x1325])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0243 : Tree := (.split [o23x958, o23x1298, o23x962, o23x1042,
    o23x1047, o23x965, o23x1080, o23x1052, o23x966,
   o23x1053, o23x1071, o23x969, o23x1124, o23x1355, o23x1055, o23x1056, o23x1322, o23x1061,
   o23x1356, o23x1086, o23x1087, o23x1166, o23x1064, o23x987] q23x1f0_part_0239 q23x1f0_part_0240
    q23x1f0_part_0241 q23x1f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0244 : Tree := (.leaf [o23x994, o23x1330,
   o23x1104, o23x965, o23x969])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0245 : Tree := (.leaf [o23x1154,o23x1071])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0246 : Tree := (.leaf
    [o23x994,o23x958,o23x1005,o23x1341,o23x965,o23x969,o23x1056,o23x1061])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0247 : Tree := (.leaf [o23x994,o23x1330,o23x1331,o23x1104])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0248 : Tree := (.split [o23x1002, o23x1317, o23x1320,
    o23x1332, o23x1357, o23x1053, o23x1124, o23x1333,
   o23x1321, o23x1212, o23x971, o23x1322, o23x1342, o23x1024, o23x1086, o23x1338, o23x1200,
   o23x1166, o23x1220, o23x1324, o23x1064, o23x1358, o23x1325] q23x1f0_part_0244 q23x1f0_part_0245
    q23x1f0_part_0246 q23x1f0_part_0247)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0249 : Tree := (.split [o23x955, o23x1037, o23x959, o23x1038,
    o23x1302, o23x1079, o23x1044, o23x1045, o23x1081,
   o23x1097, o23x1054, o23x1125, o23x1126, o23x1346, o23x1159, o23x1252, o23x1058, o23x1267,
   o23x1059, o23x1353, o23x1062, o23x1084, o23x1133, o23x1337, o23x1141, o23x1145, o23x1148,
   o23x1067, o23x1354] q23x1f0_part_0233 q23x1f0_part_0238 q23x1f0_part_0243 q23x1f0_part_0248)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0250 : Tree := (.leaf [o23x965, o23x1323])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0251 : Tree := (.leaf [o23x1097,o23x1086])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0252 : Tree := (.leaf [o23x1097,o23x1086])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0254 : Tree := (.split [o23x1104, o23x959, o23x961,
   o23x1267, o23x1362] q23x1f0_part_0250 q23x1f0_part_0251 q23x1f0_part_0252 q23x1f0_part_0253)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0255 : Tree := (.leaf [o23x1154,o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0256 : Tree := (.leaf [o23x1104])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0257 : Tree := (.leaf [o23x1362])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0258 : Tree := (.leaf [o23x1148])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0259 : Tree := (.leaf [o23x1363,o23x1362])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0260 : Tree := (.split
    [o23x959,o23x961,o23x1280,o23x1097,o23x1267,o23x1086] q23x1f0_part_0256 q23x1f0_part_0257
    q23x1f0_part_0258 q23x1f0_part_0259)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0261 : Tree := (.leaf [o23x959,o23x961])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0262 : Tree := (.leaf [o23x1191])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0263 : Tree := (.leaf [o23x959,o23x961])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0264 : Tree := (.leaf [o23x961,o23x1366])
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0265 : Tree := (.split
    [o23x1364,o23x1097,o23x1351,o23x1086,o23x1365,o23x1362] q23x1f0_part_0261 q23x1f0_part_0262
    q23x1f0_part_0263 q23x1f0_part_0264)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0266 : Tree := (.split [o23x1119, o23x1330, o23x1331,
    o23x1002, o23x1317, o23x1211, o23x1319, o23x1079,
   o23x1045, o23x1320, o23x1332, o23x1357, o23x1081, o23x1126, o23x1321, o23x1212, o23x1346,
   o23x1334, o23x1058, o23x1335, o23x1359, o23x1059, o23x1322, o23x1360, o23x1338, o23x1339,
   o23x1361, o23x1166, o23x1145, o23x1064, o23x1344] q23x1f0_part_0254 q23x1f0_part_0255
    q23x1f0_part_0260 q23x1f0_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0267 : Tree := (.split [o23x1036, o23x1092, o23x956,
    o23x1094, o23x957, o23x1077, o23x1245, o23x1039, o23x1040,
   o23x1041, o23x963, o23x1121, o23x1048, o23x1075, o23x1014, o23x1049, o23x1173, o23x1050,
   o23x1051, o23x967, o23x1157, o23x1175, o23x1072, o23x1305, o23x1082, o23x1306, o23x1307,
   o23x1060, o23x974, o23x1308, o23x1309, o23x1310, o23x1311, o23x1312, o23x1216, o23x1135,
   o23x983, o23x1138, o23x1089, o23x1313, o23x1099, o23x1314, o23x1219, o23x1315, o23x1146,
   o23x1065, o23x1316, o23x1090, o23x1117, o23x989] q23x1f0_part_0207 q23x1f0_part_0228
    q23x1f0_part_0249 q23x1f0_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x1f0_part_0268 : Tree := (.split [] q23x1f0_part_0056 q23x1f0_part_0105
    q23x1f0_part_0186 q23x1f0_part_0267)

/-- Generated certificate tree. -/
noncomputable def q23x1f0 : Tree := q23x1f0_part_0268
theorem okq23x1f0 : (covered 23 dirs23 (0, 4, 4) (1, 0, 0) (0, 1, 1) q23x1f0 |||
  (sunMask% [
      "1z90/81000000000402400008008002z54/8084z96/4z282/84004810012z22/24z30/1z72/800",
      "04z76/8003z17/2cz38/4z154/1z326/a1z32/48z16/21z10/1z96/2z46/1z24/1z31/80000000",
      "020038z31/1cz27/32z39/4z34/12z28/90008z29/8z38/4z27/1z176/400000001z61/2000000",
      "08z14/1z30/4008z15/2z23/4z43/22z20/2z68/4z13/8081z50/2z14/42z28/2z57/2z48/2008",
      "z30/2z28/8600280001ez19/10010001z27/312z38/1z40/908z48/2100004z14/6004z19/8010",
      "002z36/1z69/8z356/200008z234/104z85/8z132/4z136/2z161/2z31/1z20/481z31/4z27/10",
      "020000210228000000001z26/10000004z24/392z24/88002401000000001z40/a1cz13/870000",
      "01800040000004z96/10000800000001z77/2z11/14000004z75/c100090401202009z25/48z22",
      "/1z122/2z11/4z19/808z71/428z29/2z15/4z98/8z17/1z38/28z50/1z165/280000000400000",
      "002z60/40100008408z13/3010000005z36/11z16/8000001z26/320000002090000000c800001",
      "0000000002401z40/8802z12/3808000000002020101000000002022az30/111z21/150000142z",
      "12/4z14/10800000004z15/2z53/1z20/1z35/21z179/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
