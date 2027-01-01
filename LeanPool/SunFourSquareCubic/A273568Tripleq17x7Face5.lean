/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x7f5` for the tripleq17x7face5 case. -/
noncomputable def q17x7f5_part_0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0006 : Tree := (.leaf [o17x4715,o17x1354])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0007 : Tree := (.leaf [o17x1354,o17x4844,o17x4955,o17x4974])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0008 : Tree := (.split [o17x1324,o17x4963] q17x7f5_part_0004
    q17x7f5_part_0005 q17x7f5_part_0006 q17x7f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0009 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0010 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0011 : Tree := (.leaf [o17x1082,o17x4844])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0012 : Tree := (.leaf [o17x1082,o17x1114,o17x4844,o17x1181])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0013 : Tree := (.split [o17x4974] q17x7f5_part_0009
    q17x7f5_part_0010 q17x7f5_part_0011 q17x7f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0014 : Tree := (.split [o17x1187, o17x4731, o17x1241,
    o17x1364, o17x1511, o17x4734, o17x5058, o17x1221,
   o17x4711, o17x4953, o17x4949, o17x4712, o17x5059, o17x4968, o17x5060, o17x4970, o17x4801]
    q17x7f5_part_0002 q17x7f5_part_0003 q17x7f5_part_0008 q17x7f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0015 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0017 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0018 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0019 : Tree := (.leaf [o17x1082,o17x4844])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0020 : Tree := (.leaf [o17x1082,o17x4805,o17x4695])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0021 : Tree := (.split
    [o17x4734,o17x1389,o17x1236,o17x4970,o17x4801] q17x7f5_part_0017 q17x7f5_part_0018
    q17x7f5_part_0019 q17x7f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0022 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0023 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0025 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0026 : Tree := (.split [o17x878,o17x885,o17x4695,o17x5062]
    q17x7f5_part_0022 q17x7f5_part_0023 q17x7f5_part_0024 q17x7f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0027 : Tree := (.split [o17x1187, o17x1150, o17x1364,
    o17x1511, o17x5058, o17x1514, o17x894, o17x4949,
   o17x5059, o17x1181, o17x5061, o17x5060, o17x4974] q17x7f5_part_0015 q17x7f5_part_0016
    q17x7f5_part_0021 q17x7f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0028 : Tree := (.split [o17x962, o17x4665, o17x4698,
    o17x4896, o17x895, o17x963, o17x4868, o17x882,
    o17x883, o17x4972, o17x4900, o17x829, o17x955, o17x5054, o17x4973, o17x801, o17x1516,
    o17x945, o17x1347, o17x1344, o17x4680, o17x5055, o17x5056, o17x931, o17x1358, o17x4904,
    o17x1360, o17x4910, o17x935, o17x5057, o17x1343, o17x1361] q17x7f5_part_0000 q17x7f5_part_0001
    q17x7f5_part_0014 q17x7f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0029 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0030 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0031 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0032 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0033 : Tree := (.leaf [o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0035 : Tree := (.split [o17x4665, o17x4698, o17x4896]
    q17x7f5_part_0031 q17x7f5_part_0032 q17x7f5_part_0033 q17x7f5_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0036 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0037 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0038 : Tree := (.leaf [o17x4698,o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0039 : Tree := (.leaf [o17x1133,o17x1202])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0040 : Tree := (.split [o17x4715,o17x5070,o17x955,o17x904]
    q17x7f5_part_0036 q17x7f5_part_0037 q17x7f5_part_0038 q17x7f5_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0041 : Tree := (.leaf [o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0043 : Tree := (.leaf [o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0045 : Tree := (.split [o17x4665,o17x4698,o17x1241]
    q17x7f5_part_0041 q17x7f5_part_0042 q17x7f5_part_0043 q17x7f5_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0046 : Tree := (.leaf [o17x4715, o17x4698])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0047 : Tree := (.leaf [o17x4715,o17x5070])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0048 : Tree := (.leaf [o17x4715,o17x4698])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0049 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0050 : Tree := (.split [o17x1133, o17x4884, o17x4833,
    o17x1297, o17x4927, o17x1112, o17x1241, o17x4990,
   o17x1389, o17x4714, o17x1233, o17x4773] q17x7f5_part_0046 q17x7f5_part_0047 q17x7f5_part_0048
    q17x7f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0051 : Tree := (.split [o17x962, o17x1187, o17x895, o17x4956,
    o17x5007, o17x4972, o17x4900, o17x5066, o17x1150,
   o17x858, o17x973, o17x902, o17x4848, o17x798, o17x1217, o17x5008, o17x1230, o17x1364,
   o17x1511, o17x4894, o17x5058, o17x4680, o17x5067, o17x5068, o17x1358, o17x935, o17x5060,
   o17x5069] q17x7f5_part_0035 q17x7f5_part_0040 q17x7f5_part_0045 q17x7f5_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0052 : Tree := (.leaf [o17x895, o17x876])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0053 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0054 : Tree := (.leaf [o17x1133])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0055 : Tree := (.leaf [o17x1133,o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0056 : Tree := (.split [o17x4715, o17x4989, o17x4732,
    o17x5070, o17x5066, o17x858, o17x4905, o17x1230] q17x7f5_part_0052 q17x7f5_part_0053
    q17x7f5_part_0054 q17x7f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0057 : Tree := (.leaf
    [o17x962,o17x4764,o17x899,o17x4832,o17x5066,o17x892])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0058 : Tree := (.leaf [o17x4715, o17x5070,
   o17x1199, o17x1348])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0059 : Tree := (.leaf [o17x838,o17x5070,o17x4680])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0060 : Tree := (.leaf [o17x4821,o17x1041,o17x1241,o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0061 : Tree := (.leaf [o17x4821,o17x1041,o17x1199,o17x1241])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0062 : Tree := (.split [o17x1133, o17x5066, o17x4905,
    o17x4848, o17x1297, o17x5058] q17x7f5_part_0058 q17x7f5_part_0059 q17x7f5_part_0060
    q17x7f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0063 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0064 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0065 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0066 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0067 : Tree := (.split [o17x1133, o17x838, o17x4757,
    o17x4847, o17x4832, o17x1127, o17x1199, o17x4854, o17x892] q17x7f5_part_0063 q17x7f5_part_0064
    q17x7f5_part_0065 q17x7f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0068 : Tree := (.split [o17x1187, o17x940, o17x740, o17x4869,
    o17x4884, o17x4778, o17x5007, o17x4972, o17x4833,
   o17x798, o17x5008, o17x4927, o17x5071, o17x1511, o17x4714, o17x1129, o17x1182, o17x1008,
   o17x904, o17x1233, o17x1202, o17x1358, o17x4969, o17x982, o17x5006, o17x5069] q17x7f5_part_0056
    q17x7f5_part_0057 q17x7f5_part_0062 q17x7f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0069 : Tree := (.split [o17x812, o17x4717, o17x941, o17x5054,
    o17x1212, o17x859, o17x4973, o17x4718, o17x1516,
   o17x846, o17x885, o17x1517, o17x4768, o17x1246, o17x4966, o17x5015, o17x1519, o17x1347,
   o17x5063, o17x1514, o17x931, o17x894, o17x906, o17x1521, o17x4772, o17x5059, o17x5064,
   o17x1181, o17x5019, o17x1342, o17x5065, o17x1523, o17x4974] q17x7f5_part_0029 q17x7f5_part_0030
    q17x7f5_part_0051 q17x7f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0070 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0072 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0073 : Tree := (.leaf [o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0074 : Tree := (.split [o17x4665,
   o17x4698, o17x882, o17x1354, o17x1516, o17x4955, o17x4970] q17x7f5_part_0070 q17x7f5_part_0071
    q17x7f5_part_0072 q17x7f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0075 : Tree := (.leaf [o17x4955])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0077 : Tree := (.leaf [o17x4881,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0078 : Tree := (.leaf [o17x4881,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0079 : Tree := (.split
    [o17x4665,o17x4698,o17x882,o17x1516,o17x1181,o17x4970] q17x7f5_part_0075 q17x7f5_part_0076
    q17x7f5_part_0077 q17x7f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0083 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0084 : Tree := (.split [o17x4665, o17x4698, o17x4881,
    o17x882, o17x1210, o17x1385, o17x4955, o17x4970,
   o17x1384] q17x7f5_part_0080 q17x7f5_part_0081 q17x7f5_part_0082 q17x7f5_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0085 : Tree := (.leaf [o17x4665, o17x4698, o17x882,
    o17x1516])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0086 : Tree := (.leaf
    [o17x4665,o17x4698,o17x882,o17x4901,o17x1516])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0087 : Tree := (.leaf [o17x4821,o17x882])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0088 : Tree := (.leaf [o17x4821,o17x902,o17x5076])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0089 : Tree := (.split [o17x4881, o17x4972, o17x4914,
    o17x4907, o17x1385, o17x4919, o17x1528, o17x1181,
   o17x4970] q17x7f5_part_0085 q17x7f5_part_0086 q17x7f5_part_0087 q17x7f5_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0090 : Tree := (.split [o17x1187,
   o17x1143, o17x4896, o17x4731, o17x4868, o17x883, o17x955, o17x4886, o17x973, o17x4891,
   o17x5008, o17x4973, o17x1230, o17x801, o17x4844, o17x945, o17x1338, o17x5055, o17x4963,
   o17x1358, o17x4858, o17x5059, o17x1374, o17x1343, o17x4801, o17x1361] q17x7f5_part_0074
    q17x7f5_part_0079 q17x7f5_part_0084 q17x7f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0091 : Tree := (.leaf [o17x4734])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0092 : Tree := (.leaf [o17x4734])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0093 : Tree := (.leaf [o17x4881,o17x4901,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0094 : Tree := (.leaf [o17x4881,o17x4901,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0095 : Tree := (.split [o17x4665, o17x4698,
   o17x4896, o17x883, o17x1516, o17x945, o17x4680, o17x4963, o17x4970, o17x1343, o17x4801,
   o17x1361] q17x7f5_part_0091 q17x7f5_part_0092 q17x7f5_part_0093 q17x7f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0096 : Tree := (.leaf [o17x4665, o17x4698, o17x4970,
    o17x1343])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0097 : Tree := (.leaf
    [o17x4665,o17x4698,o17x878,o17x858,o17x885,o17x1343])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0098 : Tree := (.leaf
    [o17x4665,o17x4698,o17x4881,o17x4901,o17x1385,o17x4963,o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0099 : Tree := (.leaf [o17x4821,o17x878,o17x4884])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0100 : Tree := (.split [o17x4896, o17x883, o17x955, o17x4842,
    o17x1511, o17x1516, o17x945, o17x4680, o17x5055,
   o17x5069] q17x7f5_part_0096 q17x7f5_part_0097 q17x7f5_part_0098 q17x7f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0101 : Tree := (.leaf [o17x4698, o17x1338, o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0102 : Tree := (.leaf [o17x1511,o17x1338,o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0103 : Tree := (.leaf [o17x1338,o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0104 : Tree := (.leaf [o17x4889,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0105 : Tree := (.split [o17x4821, o17x4896, o17x883,
    o17x4901, o17x4914, o17x5055, o17x1385, o17x4801] q17x7f5_part_0101 q17x7f5_part_0102
    q17x7f5_part_0103 q17x7f5_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0106 : Tree := (.leaf [o17x1511, o17x1338, o17x5055])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0107 : Tree := (.leaf [o17x1511,o17x1338,o17x5055])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0109 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0110 : Tree := (.split [o17x4821, o17x883, o17x4901,
    o17x4841, o17x4914, o17x1385, o17x4854, o17x4889] q17x7f5_part_0106 q17x7f5_part_0107
    q17x7f5_part_0108 q17x7f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0111 : Tree := (.split [o17x1187, o17x4805, o17x4972,
    o17x4900, o17x4886, o17x973, o17x902, o17x4891, o17x5008,
   o17x1112, o17x4973, o17x1230, o17x4957, o17x1114, o17x4824, o17x4894, o17x894, o17x1358,
   o17x1191, o17x1528, o17x5059, o17x1360, o17x5076, o17x1181] q17x7f5_part_0095 q17x7f5_part_0100
    q17x7f5_part_0105 q17x7f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0112 : Tree := (.leaf [o17x882, o17x883, o17x4970, o17x1343])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0113 : Tree := (.leaf [o17x882,o17x883,o17x4901,o17x4970])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0114 : Tree := (.leaf [o17x1286,o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0115 : Tree := (.leaf [o17x4901,o17x4889])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0116 : Tree := (.split [o17x4973] q17x7f5_part_0112
    q17x7f5_part_0113 q17x7f5_part_0114 q17x7f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0117 : Tree := (.leaf [o17x883])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0118 : Tree := (.leaf [o17x4841,o17x5076])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0119 : Tree := (.leaf [o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0120 : Tree := (.leaf [o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0121 : Tree := (.split [o17x4900,o17x4901,o17x4889]
    q17x7f5_part_0117 q17x7f5_part_0118 q17x7f5_part_0119 q17x7f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0123 : Tree := (.leaf [o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0124 : Tree := (.leaf [o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0125 : Tree := (.leaf [o17x1041,o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0126 : Tree := (.split [o17x4900,o17x4901,o17x4889]
    q17x7f5_part_0122 q17x7f5_part_0123 q17x7f5_part_0124 q17x7f5_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0131 : Tree := (.split
    [o17x1041,o17x4900,o17x4901,o17x4841,o17x4889] q17x7f5_part_0127 q17x7f5_part_0128
    q17x7f5_part_0129 q17x7f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0132 : Tree := (.split [o17x1187, o17x4821, o17x1143,
    o17x4896, o17x4790, o17x4868, o17x4881, o17x4791,
   o17x1210, o17x1094, o17x4842, o17x4891, o17x4914, o17x4907, o17x4844, o17x4828, o17x1385,
   o17x4954, o17x1191, o17x5059, o17x4899, o17x1067, o17x4861, o17x1361] q17x7f5_part_0116
    q17x7f5_part_0121 q17x7f5_part_0126 q17x7f5_part_0131)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0133 : Tree := (.leaf [o17x4973])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0134 : Tree := (.leaf [o17x1041,o17x4973])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0135 : Tree := (.leaf [o17x1041,o17x4973])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0136 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0137 : Tree := (.split [o17x1187, o17x1127, o17x5059,
    o17x4899,
   o17x5076, o17x1361] q17x7f5_part_0133 q17x7f5_part_0134 q17x7f5_part_0135 q17x7f5_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0138 : Tree := (.leaf [o17x1127,o17x4973,o17x4899,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0139 : Tree := (.leaf [o17x4891])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0140 : Tree := (.leaf [o17x1127,o17x4899,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0141 : Tree := (.leaf [o17x1127,o17x1204])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0142 : Tree := (.split [o17x1187,o17x1041,o17x5059,o17x5076]
    q17x7f5_part_0138 q17x7f5_part_0139 q17x7f5_part_0140 q17x7f5_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0143 : Tree := (.leaf [o17x5076, o17x1523])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0144 : Tree := (.leaf [o17x1187,o17x5076])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0147 : Tree := (.split [o17x1041, o17x1210, o17x1127,
    o17x4822, o17x4888, o17x5059, o17x4899, o17x1215,
   o17x1361] q17x7f5_part_0143 q17x7f5_part_0144 q17x7f5_part_0145 q17x7f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0149 : Tree := (.leaf [o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0151 : Tree := (.leaf [o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0152 : Tree := (.split
    [o17x1187,o17x1041,o17x1127,o17x1204,o17x1361] q17x7f5_part_0148 q17x7f5_part_0149
    q17x7f5_part_0150 q17x7f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0153 : Tree := (.split [o17x4821, o17x1197, o17x4805,
    o17x1143, o17x4790, o17x4868, o17x4881, o17x4791,
   o17x4900, o17x4901, o17x4841, o17x973, o17x902, o17x4914, o17x1178, o17x1160, o17x1385,
   o17x1191, o17x1067, o17x1164, o17x4889] q17x7f5_part_0137 q17x7f5_part_0142 q17x7f5_part_0147
    q17x7f5_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0154 : Tree := (.split [o17x962, o17x4819, o17x4846,
    o17x1082, o17x895, o17x963, o17x4906, o17x1150, o17x4872,
   o17x4823, o17x1241, o17x1364, o17x1253, o17x1389, o17x1346, o17x1524, o17x1248, o17x5072,
   o17x1126, o17x957, o17x4836, o17x5073, o17x4967, o17x4904, o17x4968, o17x4910, o17x4969,
   o17x5065, o17x5060, o17x1236, o17x5074, o17x1320, o17x4974, o17x5075] q17x7f5_part_0090
    q17x7f5_part_0111 q17x7f5_part_0132 q17x7f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0155 : Tree := (.leaf [o17x4698, o17x858])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0156 : Tree := (.leaf [o17x858,o17x798,o17x1253])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0157 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0158 : Tree := (.leaf [o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0159 : Tree := (.split [o17x878, o17x1082, o17x883, o17x4842,
    o17x4973,
   o17x4718, o17x1516, o17x885, o17x935] q17x7f5_part_0155 q17x7f5_part_0156 q17x7f5_part_0157
    q17x7f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0160 : Tree := (.leaf
    [o17x4821,o17x878,o17x5066,o17x4973,o17x4718,o17x1422])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0161 : Tree := (.leaf [o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0162 : Tree := (.leaf [o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0163 : Tree := (.leaf [o17x900,o17x4973])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0164 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0165 : Tree := (.split [o17x4821,o17x1041,o17x1082,o17x4805]
    q17x7f5_part_0161 q17x7f5_part_0162 q17x7f5_part_0163 q17x7f5_part_0164)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0166 : Tree := (.leaf
    [o17x4821,o17x1041,o17x1082,o17x4805,o17x4997,o17x5079,o17x1204,o17x5080])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0167 : Tree := (.split [o17x962, o17x4846, o17x4884,
    o17x4972,
   o17x4900, o17x1150, o17x4841, o17x4886, o17x5008, o17x1112, o17x1511, o17x1260, o17x1348,
   o17x894, o17x5067, o17x1521, o17x1528, o17x5059, o17x5064, o17x1359, o17x5076, o17x4933,
   o17x1181, o17x1236, o17x4974] q17x7f5_part_0159 q17x7f5_part_0160 q17x7f5_part_0165
    q17x7f5_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0168 : Tree := (.leaf [o17x962, o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0169 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0170 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0171 : Tree := (.leaf [o17x4848])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0173 : Tree := (.split
    [o17x4920,o17x1127,o17x5071,o17x1293,o17x4767,o17x1019] q17x7f5_part_0169 q17x7f5_part_0170
    q17x7f5_part_0171 q17x7f5_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0174 : Tree := (.leaf [o17x4718])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0175 : Tree := (.leaf [o17x4718])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0176 : Tree := (.leaf [o17x4877])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0177 : Tree := (.leaf [o17x4877])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0178 : Tree := (.split [o17x962,o17x1293,o17x5079]
    q17x7f5_part_0174 q17x7f5_part_0175 q17x7f5_part_0176 q17x7f5_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0179 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0181 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0183 : Tree := (.split
    [o17x900,o17x5001,o17x1127,o17x1293,o17x4767,o17x4879,o17x4877] q17x7f5_part_0179
    q17x7f5_part_0180 q17x7f5_part_0181 q17x7f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0184 : Tree := (.split [o17x4821, o17x940, o17x1041,
    o17x1276, o17x4884, o17x4778, o17x4871, o17x4972,
   o17x4901, o17x4841, o17x5008, o17x4927, o17x1511, o17x1413, o17x1174, o17x1246, o17x1436,
   o17x5081, o17x1204, o17x4969, o17x1433] q17x7f5_part_0168 q17x7f5_part_0173 q17x7f5_part_0178
    q17x7f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0188 : Tree := (.leaf [o17x4856])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0189 : Tree := (.split [o17x900, o17x1436, o17x1385]
    q17x7f5_part_0185 q17x7f5_part_0186 q17x7f5_part_0187 q17x7f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0194 : Tree := (.split [o17x900,o17x1436,o17x4856,o17x4877]
    q17x7f5_part_0190 q17x7f5_part_0191 q17x7f5_part_0192 q17x7f5_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0196 : Tree := (.leaf [o17x4856])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0197 : Tree := (.leaf [o17x4856])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0198 : Tree := (.leaf [o17x4856])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0199 : Tree := (.split [o17x900,o17x1436,o17x1385]
    q17x7f5_part_0195 q17x7f5_part_0196 q17x7f5_part_0197 q17x7f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0204 : Tree := (.split [o17x900,o17x1436,o17x1385,o17x4856]
    q17x7f5_part_0200 q17x7f5_part_0201 q17x7f5_part_0202 q17x7f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0205 : Tree := (.split [o17x962, o17x4821, o17x1041,
    o17x4846, o17x1082, o17x4847, o17x4805, o17x963, o17x4868,
   o17x4881, o17x4900, o17x1150, o17x4901, o17x4841, o17x4882, o17x1260, o17x1204, o17x4817,
   o17x4860, o17x5065, o17x1236] q17x7f5_part_0189 q17x7f5_part_0194 q17x7f5_part_0199
    q17x7f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0210 : Tree := (.split [] q17x7f5_part_0206 q17x7f5_part_0207
    q17x7f5_part_0208 q17x7f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0211 : Tree := (.leaf [o17x4879])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0216 : Tree := (.split [] q17x7f5_part_0212 q17x7f5_part_0213
    q17x7f5_part_0214 q17x7f5_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0217 : Tree := (.leaf [o17x4879])
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0218 : Tree := (.split [o17x962, o17x900, o17x4821, o17x1041,
    o17x4847, o17x4868, o17x1293, o17x1436, o17x1204,
   o17x4856, o17x4877] q17x7f5_part_0210 q17x7f5_part_0211 q17x7f5_part_0216 q17x7f5_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0219 : Tree := (.split [o17x1187, o17x1133, o17x1209,
    o17x4791, o17x5007, o17x4833, o17x902, o17x1217,
   o17x1241, o17x1230, o17x1114, o17x1389, o17x1129, o17x1182, o17x5015, o17x5004, o17x1233,
   o17x948, o17x1530, o17x4894, o17x5072, o17x4963, o17x1532, o17x5068, o17x4836, o17x1132,
   o17x4857, o17x1191, o17x5077, o17x4968, o17x1136, o17x1166, o17x1534, o17x5060, o17x4889,
   o17x4862, o17x5078, o17x5006, o17x5069] q17x7f5_part_0167 q17x7f5_part_0184 q17x7f5_part_0205
    q17x7f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q17x7f5_part_0220 : Tree := (.split [] q17x7f5_part_0028 q17x7f5_part_0069
    q17x7f5_part_0154 q17x7f5_part_0219)

/-- Generated certificate tree. -/
noncomputable def q17x7f5 : Tree := q17x7f5_part_0220
theorem okq17x7f5 : (covered 17 dirs17 (3, 3, 5) (0, 0, -1) (1, 1, 0) q17x7f5 |||
  (sunMask% [
      "2z803/2z855/1z31/1z13/12z23/4z13/9z23/2000812400000248z17/200001z19/4z18/2z24/",
      "1400000001z110/21000008z140/420000004z167/80000000002z43/84z30/900000100004z32",
      "/4z136/4z391/1z27/cz15/20802z12/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
