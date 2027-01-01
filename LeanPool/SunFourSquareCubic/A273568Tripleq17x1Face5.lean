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


/-- Subdivision tree `q17x1f5` for the tripleq17x1face5 case. -/
noncomputable def q17x1f5_part_0000 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0001 : Tree := (.leaf [o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0002 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0003 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0004 : Tree := (.split [o17x898,
    o17x812, o17x839, o17x848, o17x942, o17x748, o17x865, o17x764] q17x1f5_part_0000
    q17x1f5_part_0001 q17x1f5_part_0002 q17x1f5_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0005 : Tree := (.leaf [o17x739, o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0006 : Tree := (.leaf [o17x739,o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0007 : Tree := (.leaf [o17x1187,o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0008 : Tree := (.leaf [o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0009 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0011 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0012 : Tree := (.split [o17x1187] q17x1f5_part_0008
    q17x1f5_part_0009 q17x1f5_part_0010 q17x1f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0013 : Tree := (.split [o17x812, o17x910, o17x839, o17x848,
    o17x942, o17x748, o17x764, o17x887] q17x1f5_part_0005 q17x1f5_part_0006 q17x1f5_part_0007
    q17x1f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0014 : Tree := (.leaf [o17x812, o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0015 : Tree := (.leaf [o17x812,o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0016 : Tree := (.leaf [o17x1512,o17x1324])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0017 : Tree := (.leaf [o17x1512,o17x1324])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0018 : Tree := (.split [o17x839, o17x1171, o17x1356]
    q17x1f5_part_0014 q17x1f5_part_0015 q17x1f5_part_0016 q17x1f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0019 : Tree := (.leaf [o17x839,o17x865])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0020 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0021 : Tree := (.leaf [o17x1512])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0022 : Tree := (.leaf [o17x1512])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0023 : Tree := (.split [o17x812,o17x748] q17x1f5_part_0019
    q17x1f5_part_0020 q17x1f5_part_0021 q17x1f5_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0024 : Tree := (.leaf [o17x779,o17x954])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0025 : Tree := (.leaf [o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0026 : Tree := (.leaf [o17x1067,o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0027 : Tree := (.leaf [o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0028 : Tree := (.split [o17x1171,o17x1512,o17x1324,o17x1356]
    q17x1f5_part_0024 q17x1f5_part_0025 q17x1f5_part_0026 q17x1f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0029 : Tree := (.leaf [o17x1324,o17x871])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0031 : Tree := (.leaf [o17x1082,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0032 : Tree := (.leaf [o17x1082,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0033 : Tree := (.split [o17x1171,o17x1512,o17x1356]
    q17x1f5_part_0029 q17x1f5_part_0030 q17x1f5_part_0031 q17x1f5_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0034 : Tree := (.split [o17x1187, o17x898, o17x848, o17x1170,
    o17x942, o17x1241, o17x1511, o17x1253, o17x1355,
   o17x764, o17x1221] q17x1f5_part_0018 q17x1f5_part_0023 q17x1f5_part_0028 q17x1f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0035 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0036 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0038 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0039 : Tree := (.split [o17x812, o17x1241, o17x764]
    q17x1f5_part_0035 q17x1f5_part_0036 q17x1f5_part_0037 q17x1f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0041 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0043 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0044 : Tree := (.split [o17x812,o17x839,o17x764]
    q17x1f5_part_0040 q17x1f5_part_0041 q17x1f5_part_0042 q17x1f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0045 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0046 : Tree := (.leaf [o17x812,o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0047 : Tree := (.leaf [o17x1082,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0048 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0049 : Tree := (.split [o17x1241,o17x1512,o17x764,o17x1356]
    q17x1f5_part_0045 q17x1f5_part_0046 q17x1f5_part_0047 q17x1f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0050 : Tree := (.leaf [o17x878,o17x839,o17x1512,o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0051 : Tree := (.split [o17x1187, o17x898, o17x942, o17x817,
    o17x1511, o17x1253, o17x1355, o17x1513, o17x1221,
   o17x1514, o17x1515] q17x1f5_part_0039 q17x1f5_part_0044 q17x1f5_part_0049 q17x1f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0052 : Tree := (.split [o17x962, o17x901, o17x783, o17x895,
    o17x963, o17x970, o17x882, o17x971,
    o17x883, o17x956, o17x943, o17x801, o17x976, o17x945, o17x993, o17x1347, o17x1344, o17x830,
    o17x1509, o17x931, o17x966, o17x1510, o17x1380, o17x1358, o17x1360] q17x1f5_part_0004
    q17x1f5_part_0013 q17x1f5_part_0034 q17x1f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0053 : Tree := (.leaf [o17x962, o17x901, o17x739,
   o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0054 : Tree := (.leaf [o17x877,o17x901,o17x813,o17x739])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0055 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0056 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0057 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0058 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0059 : Tree := (.split [o17x962,o17x901,o17x1187,o17x1513]
    q17x1f5_part_0055 q17x1f5_part_0056 q17x1f5_part_0057 q17x1f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0060 : Tree := (.leaf
    [o17x1187,o17x940,o17x740,o17x1228,o17x1229])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0061 : Tree := (.split [o17x898, o17x812, o17x941, o17x839,
    o17x922, o17x956, o17x942, o17x817, o17x929,
   o17x1189, o17x1516, o17x846, o17x885, o17x1517, o17x947, o17x864, o17x1196, o17x1518, o17x903,
   o17x1519, o17x1347, o17x1520, o17x1514, o17x931, o17x894, o17x906, o17x1521, o17x950, o17x967,
   o17x1522, o17x1181, o17x1342, o17x979, o17x893, o17x1523] q17x1f5_part_0053 q17x1f5_part_0054
    q17x1f5_part_0059 q17x1f5_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0062 : Tree := (.leaf [o17x764, o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0063 : Tree := (.leaf [o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0064 : Tree := (.leaf [o17x1080,o17x1238])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0065 : Tree := (.leaf [o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0066 : Tree := (.split [o17x882, o17x1516, o17x1328,
    o17x1359] q17x1f5_part_0062 q17x1f5_part_0063 q17x1f5_part_0064 q17x1f5_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0067 : Tree := (.leaf [o17x783,o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0068 : Tree := (.leaf [o17x783,o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0069 : Tree := (.leaf [o17x1160,o17x1328])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0071 : Tree := (.split [o17x882,o17x1516,o17x1359]
    q17x1f5_part_0067 q17x1f5_part_0068 q17x1f5_part_0069 q17x1f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0072 : Tree := (.leaf [o17x1516,o17x1328])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0073 : Tree := (.leaf [o17x1516,o17x1328])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0074 : Tree := (.leaf [o17x1108,o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0075 : Tree := (.leaf [o17x1108,o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0076 : Tree := (.split [o17x1133,o17x882,o17x1359]
    q17x1f5_part_0072 q17x1f5_part_0073 q17x1f5_part_0074 q17x1f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0077 : Tree := (.leaf [o17x1516])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0078 : Tree := (.leaf [o17x1516])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0079 : Tree := (.leaf [o17x1133,o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0080 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0081 : Tree := (.split [o17x1108,o17x1053] q17x1f5_part_0077
    q17x1f5_part_0078 q17x1f5_part_0079 q17x1f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0082 : Tree := (.split [o17x1187,
   o17x898, o17x1143, o17x883, o17x956, o17x1525, o17x1230, o17x976, o17x1356, o17x933, o17x1067]
    q17x1f5_part_0066 q17x1f5_part_0071 q17x1f5_part_0076 q17x1f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0083 : Tree := (.leaf [o17x783, o17x764])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0084 : Tree := (.leaf [o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0085 : Tree := (.leaf [o17x1108])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0086 : Tree := (.leaf [o17x1108,o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0087 : Tree := (.split [o17x956, o17x1516, o17x1067,
    o17x1359] q17x1f5_part_0083 q17x1f5_part_0084 q17x1f5_part_0085 q17x1f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0088 : Tree := (.leaf [o17x1133,o17x1169,o17x1516,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0090 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0091 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0092 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0093 : Tree := (.split [o17x1108,o17x956,o17x1067]
    q17x1f5_part_0089 q17x1f5_part_0090 q17x1f5_part_0091 q17x1f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0095 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0097 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0098 : Tree := (.split [o17x1108,o17x1133,o17x1067]
    q17x1f5_part_0094 q17x1f5_part_0095 q17x1f5_part_0096 q17x1f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0099 : Tree := (.split [o17x1187, o17x898, o17x1525,
    o17x1230, o17x1114, o17x976, o17x1356, o17x1526, o17x933,
   o17x1527, o17x1528] q17x1f5_part_0087 q17x1f5_part_0088 q17x1f5_part_0093 q17x1f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0100 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0101 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0102 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0103 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0104 : Tree := (.split [o17x1187, o17x1108, o17x1133,
    o17x1143, o17x1230, o17x1053, o17x1163, o17x1067] q17x1f5_part_0100 q17x1f5_part_0101
    q17x1f5_part_0102 q17x1f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0105 : Tree := (.leaf [o17x898, o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0107 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0108 : Tree := (.leaf [o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0109 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0110 : Tree := (.split [o17x898] q17x1f5_part_0106
    q17x1f5_part_0107 q17x1f5_part_0108 q17x1f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0111 : Tree := (.leaf [o17x1041,o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0112 : Tree := (.leaf [o17x1041,o17x1163])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0113 : Tree := (.split [o17x1108, o17x1133, o17x1197,
    o17x1143, o17x1230, o17x1053, o17x1067, o17x1181] q17x1f5_part_0105 q17x1f5_part_0110
    q17x1f5_part_0111 q17x1f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0114 : Tree := (.split [o17x962, o17x901, o17x1082, o17x895,
    o17x1170, o17x963, o17x1171, o17x970, o17x971,
   o17x1097, o17x944, o17x1241, o17x1253, o17x930, o17x1355, o17x1346, o17x1524, o17x1248,
   o17x1381, o17x1509, o17x1126, o17x1267, o17x1387, o17x1388, o17x1223] q17x1f5_part_0082
    q17x1f5_part_0099 q17x1f5_part_0104 q17x1f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0115 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0116 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0117 : Tree := (.leaf [o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0118 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0119 : Tree := (.split [o17x962, o17x901, o17x898, o17x1536]
    q17x1f5_part_0115 q17x1f5_part_0116 q17x1f5_part_0117 q17x1f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0120 : Tree := (.leaf
    [o17x898,o17x940,o17x941,o17x1040,o17x1228])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0121 : Tree := (.leaf [o17x962,o17x901,o17x1040,o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0122 : Tree := (.leaf [o17x962,o17x900,o17x1109,o17x1040])
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0123 : Tree := (.split [o17x1187, o17x1108, o17x1133,
    o17x1229, o17x1209, o17x902, o17x1217, o17x1241,
   o17x1230, o17x1114, o17x1512, o17x1142, o17x1175, o17x1129, o17x1529, o17x1182, o17x1368,
   o17x1233, o17x948, o17x1530, o17x1531, o17x887, o17x1532, o17x1527, o17x1387, o17x1191,
   o17x1533, o17x1184, o17x1223, o17x1193, o17x1136, o17x909, o17x1166, o17x1534, o17x1535]
    q17x1f5_part_0119 q17x1f5_part_0120 q17x1f5_part_0121 q17x1f5_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f5_part_0124 : Tree := (.split [] q17x1f5_part_0052 q17x1f5_part_0061
    q17x1f5_part_0114 q17x1f5_part_0123)

/-- Generated certificate tree. -/
noncomputable def q17x1f5 : Tree := q17x1f5_part_0124
theorem okq17x1f5 : (covered 17 dirs17 (0, 4, 4) (0, 0, -1) (1, 1, 0) q17x1f5 |||
  (sunMask% [
      "8084000004z19/2z17/2z19/1z272/802000000044z23/800001z32/4z35/442z1150/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
