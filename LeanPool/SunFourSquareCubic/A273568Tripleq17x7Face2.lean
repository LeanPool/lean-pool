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


/-- Subdivision tree `q17x7f2` for the tripleq17x7face2 case. -/
noncomputable def q17x7f2_part_0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0007 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0008 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0009 : Tree := (.split [o17x777, o17x1110, o17x780, o17x4688,
    o17x1090, o17x4811, o17x4707, o17x4822, o17x4929,
   o17x4950, o17x1383] q17x7f2_part_0005 q17x7f2_part_0006 q17x7f2_part_0007 q17x7f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0010 : Tree := (.split [o17x4786, o17x954, o17x1091,
    o17x4810, o17x794, o17x1444, o17x1378, o17x811, o17x1100,
   o17x4897, o17x4781, o17x4931, o17x824, o17x4949] q17x7f2_part_0002 q17x7f2_part_0003
    q17x7f2_part_0004 q17x7f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0011 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0012 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0013 : Tree := (.leaf [o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0014 : Tree := (.leaf [o17x1137,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0015 : Tree := (.split [] q17x7f2_part_0011 q17x7f2_part_0012
    q17x7f2_part_0013 q17x7f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0017 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0018 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0019 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0020 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0021 : Tree := (.split [o17x4949] q17x7f2_part_0017
    q17x7f2_part_0018 q17x7f2_part_0019 q17x7f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0022 : Tree := (.leaf [o17x1137,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0023 : Tree := (.split [o17x810, o17x1110, o17x780, o17x4786,
    o17x1444, o17x1285, o17x1378, o17x4675, o17x4816,
   o17x4931] q17x7f2_part_0015 q17x7f2_part_0016 q17x7f2_part_0021 q17x7f2_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0024 : Tree := (.split [o17x4803, o17x1077, o17x814,
    o17x1080, o17x4687, o17x785, o17x1085,
    o17x4806, o17x4705, o17x792, o17x959, o17x4689, o17x4792, o17x1101, o17x1253, o17x804,
    o17x4691, o17x805, o17x4943, o17x4944, o17x807, o17x1336, o17x4945, o17x4946, o17x4678,
    o17x4947, o17x1308, o17x4701, o17x1309, o17x1310, o17x1105, o17x4948, o17x1036, o17x1340]
    q17x7f2_part_0000 q17x7f2_part_0001 q17x7f2_part_0010 q17x7f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0025 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0026 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0027 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0028 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0029 : Tree := (.leaf [o17x4805,o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0030 : Tree := (.split [o17x4803, o17x785, o17x4806,
    o17x4961, o17x794, o17x1092] q17x7f2_part_0026 q17x7f2_part_0027 q17x7f2_part_0028
    q17x7f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0031 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0032 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0034 : Tree := (.leaf [o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0035 : Tree := (.split [o17x4715, o17x4806, o17x4731,
    o17x4733, o17x1241, o17x833, o17x4962, o17x4963,
   o17x4964] q17x7f2_part_0031 q17x7f2_part_0032 q17x7f2_part_0033 q17x7f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0036 : Tree := (.leaf [o17x4806, o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0037 : Tree := (.leaf [o17x4715,o17x4823,o17x1338])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0038 : Tree := (.leaf [o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0039 : Tree := (.leaf [o17x4686,o17x4806,o17x794,o17x1092])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0040 : Tree := (.split [o17x4845, o17x4788, o17x4961,
    o17x4731, o17x833, o17x4844, o17x1383, o17x4965,
   o17x1308, o17x1530, o17x4963] q17x7f2_part_0036 q17x7f2_part_0037 q17x7f2_part_0038
    q17x7f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0041 : Tree := (.leaf [o17x785,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0042 : Tree := (.leaf [o17x785,o17x4961,o17x794,o17x1530])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0043 : Tree := (.leaf [o17x1530])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0044 : Tree := (.leaf [o17x785,o17x1530,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0045 : Tree := (.split
    [o17x4803,o17x4805,o17x4806,o17x4788,o17x4811,o17x1092,o17x833] q17x7f2_part_0041
    q17x7f2_part_0042 q17x7f2_part_0043 q17x7f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0046 : Tree := (.split [o17x777, o17x1080, o17x4786,
    o17x1137, o17x1085, o17x954,
   o17x4956, o17x1091, o17x4810, o17x1046, o17x955, o17x1217, o17x4907, o17x4716, o17x1286,
   o17x1378, o17x4957, o17x1100, o17x4958, o17x4959, o17x4944, o17x1261, o17x4710, o17x4894,
   o17x4960, o17x1343] q17x7f2_part_0030 q17x7f2_part_0035 q17x7f2_part_0040 q17x7f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0047 : Tree := (.leaf [o17x4958, o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0048 : Tree := (.leaf [o17x4698,o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0049 : Tree := (.leaf [o17x4958,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0050 : Tree := (.leaf [o17x4878,o17x4958])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0051 : Tree := (.split [o17x4715,
   o17x777, o17x941, o17x4961, o17x954, o17x1286, o17x1100] q17x7f2_part_0047 q17x7f2_part_0048
    q17x7f2_part_0049 q17x7f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0052 : Tree := (.leaf [o17x1100,
   o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0053 : Tree := (.leaf [o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0054 : Tree := (.leaf [o17x1100,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0055 : Tree := (.leaf [o17x1286,o17x1100,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0056 : Tree := (.split [o17x4715, o17x4665, o17x4698,
    o17x940, o17x954, o17x4972, o17x1383] q17x7f2_part_0052 q17x7f2_part_0053 q17x7f2_part_0054
    q17x7f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0057 : Tree := (.leaf [o17x4715, o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0058 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0059 : Tree := (.leaf [o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0060 : Tree := (.leaf [o17x4715,o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0061 : Tree := (.split [o17x4665, o17x4845, o17x4666,
    o17x4846, o17x1082, o17x4881, o17x883, o17x1046,
   o17x4973, o17x1100, o17x1383, o17x1385, o17x4858, o17x4974] q17x7f2_part_0057 q17x7f2_part_0058
    q17x7f2_part_0059 q17x7f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0062 : Tree := (.leaf [o17x4715, o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0063 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0064 : Tree := (.leaf
    [o17x4881,o17x4914,o17x1389,o17x1308,o17x4974])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0065 : Tree := (.leaf [o17x1080,o17x4686,o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0066 : Tree := (.split [o17x777, o17x4845, o17x4786, o17x954,
    o17x4878, o17x1046, o17x1286, o17x1100, o17x4958,
   o17x4858] q17x7f2_part_0062 q17x7f2_part_0063 q17x7f2_part_0064 q17x7f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0067 : Tree := (.split [o17x4731, o17x4956, o17x4868,
    o17x882, o17x955, o17x1352, o17x1217, o17x4872, o17x4823,
   o17x4907, o17x1241, o17x4892, o17x4716, o17x801, o17x1364, o17x4957, o17x4844, o17x4959,
   o17x4944, o17x4966, o17x1261, o17x807, o17x949, o17x1338, o17x4963, o17x957, o17x4967,
   o17x1358, o17x4904, o17x4968, o17x4969, o17x890, o17x4970, o17x1343] q17x7f2_part_0051
    q17x7f2_part_0056 q17x7f2_part_0061 q17x7f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0068 : Tree := (.leaf [o17x4731, o17x882, o17x4959])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0069 : Tree := (.leaf [o17x4846,o17x4731,o17x882])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0070 : Tree := (.leaf [o17x4846,o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0071 : Tree := (.leaf [o17x4731,o17x1285,o17x4975])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0072 : Tree := (.split [o17x777, o17x4686, o17x1137]
    q17x7f2_part_0068 q17x7f2_part_0069 q17x7f2_part_0070 q17x7f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0077 : Tree := (.split
    [o17x777,o17x4846,o17x4731,o17x882,o17x4970,o17x1343] q17x7f2_part_0073 q17x7f2_part_0074
    q17x7f2_part_0075 q17x7f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0078 : Tree := (.leaf [o17x777,o17x4731,o17x4901])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0079 : Tree := (.leaf [o17x777,o17x4731,o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0080 : Tree := (.leaf [o17x4731,o17x4900,o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0081 : Tree := (.leaf [o17x777,o17x1041,o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0082 : Tree := (.split [o17x4846,o17x1137,o17x4861,o17x4889]
    q17x7f2_part_0078 q17x7f2_part_0079 q17x7f2_part_0080 q17x7f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0083 : Tree := (.leaf [o17x4975])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0084 : Tree := (.leaf [o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0085 : Tree := (.leaf [o17x1041,o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0086 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0087 : Tree := (.split [o17x777,o17x4686,o17x1137,o17x1285]
    q17x7f2_part_0083 q17x7f2_part_0084 q17x7f2_part_0085 q17x7f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0088 : Tree := (.split [o17x4821, o17x1133, o17x4788,
    o17x4789, o17x1045, o17x4790, o17x4956, o17x4868,
   o17x4881, o17x1046, o17x955, o17x1352, o17x4843, o17x1141, o17x4914, o17x1217, o17x1212,
   o17x4823, o17x4907, o17x1241, o17x4892, o17x4716, o17x1286, o17x1364, o17x1293, o17x4844,
   o17x1383, o17x4944, o17x1385, o17x957, o17x4967, o17x4858, o17x1067, o17x4904] q17x7f2_part_0072
    q17x7f2_part_0077 q17x7f2_part_0082 q17x7f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0091 : Tree := (.leaf [o17x1050])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0092 : Tree := (.leaf [o17x1050])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0093 : Tree := (.split [o17x781, o17x4956, o17x4710,
    o17x4977, o17x1530, o17x1225, o17x4978] q17x7f2_part_0089 q17x7f2_part_0090 q17x7f2_part_0091
    q17x7f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0095 : Tree := (.leaf [o17x4731,o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0096 : Tree := (.leaf [o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0097 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0098 : Tree := (.split
    [o17x4956,o17x4914,o17x1241,o17x4957,o17x4965,o17x1530,o17x4979] q17x7f2_part_0094
    q17x7f2_part_0095 q17x7f2_part_0096 q17x7f2_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0099 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0102 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0103 : Tree := (.split
    [o17x4956,o17x955,o17x1050,o17x1212,o17x944,o17x1241,o17x4978] q17x7f2_part_0099
    q17x7f2_part_0100 q17x7f2_part_0101 q17x7f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0108 : Tree := (.split [o17x1041,o17x781,o17x1378,o17x4852]
    q17x7f2_part_0104 q17x7f2_part_0105 q17x7f2_part_0106 q17x7f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0109 : Tree := (.split [o17x777, o17x4821, o17x4686,
    o17x1137, o17x4804, o17x4788, o17x4789, o17x4790,
   o17x4976, o17x1046, o17x1217, o17x4907, o17x1285, o17x4892, o17x1230, o17x1286, o17x4844,
   o17x1383, o17x4824, o17x4826, o17x1261, o17x4894, o17x4967, o17x4975, o17x4858, o17x1164]
    q17x7f2_part_0093 q17x7f2_part_0098 q17x7f2_part_0103 q17x7f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0110 : Tree := (.split [o17x1187, o17x4895, o17x4787,
    o17x1043, o17x4896, o17x895, o17x4906, o17x1210,
   o17x4891, o17x1354, o17x1253, o17x945, o17x4951, o17x4897, o17x4893, o17x4952, o17x1371,
   o17x1324, o17x4953, o17x4954, o17x4899, o17x4955, o17x1374, o17x1376, o17x1236, o17x1274,
   o17x4801, o17x1361] q17x7f2_part_0046 q17x7f2_part_0067 q17x7f2_part_0088 q17x7f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0111 : Tree := (.leaf [o17x4818, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0112 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0113 : Tree := (.leaf [o17x938])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0114 : Tree := (.leaf [o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0115 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0116 : Tree := (.split [o17x780] q17x7f2_part_0112
    q17x7f2_part_0113 q17x7f2_part_0114 q17x7f2_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0117 : Tree := (.leaf [o17x4787,o17x4986])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0118 : Tree := (.leaf [o17x4818,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0119 : Tree := (.split [o17x810, o17x814,
   o17x1080, o17x785, o17x4804, o17x1086, o17x4705, o17x1090, o17x4811, o17x1100, o17x1101,
   o17x4812, o17x1336, o17x4675, o17x1453] q17x7f2_part_0111 q17x7f2_part_0116 q17x7f2_part_0117
    q17x7f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0120 : Tree := (.leaf [o17x810, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0121 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0122 : Tree := (.leaf [o17x810,o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0123 : Tree := (.leaf [o17x810,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0124 : Tree := (.split [o17x814, o17x4687,
   o17x1086, o17x4811, o17x959, o17x4689, o17x4987, o17x1036] q17x7f2_part_0120 q17x7f2_part_0121
    q17x7f2_part_0122 q17x7f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0125 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0126 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0127 : Tree := (.leaf [o17x4807])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0128 : Tree := (.leaf [o17x4807])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0129 : Tree := (.split [o17x814, o17x4687, o17x4805,
    o17x4787, o17x4811, o17x4987, o17x934, o17x1036] q17x7f2_part_0125 q17x7f2_part_0126
    q17x7f2_part_0127 q17x7f2_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0130 : Tree := (.leaf [o17x1187,
   o17x833, o17x1225, o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0131 : Tree := (.leaf [o17x4895,o17x833,o17x4987,o17x1036])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0132 : Tree := (.leaf [o17x4895,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0133 : Tree := (.leaf [o17x1187,o17x810,o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0134 : Tree := (.split [o17x4805, o17x1143, o17x4807,
    o17x4811, o17x4716, o17x1278, o17x4826] q17x7f2_part_0130 q17x7f2_part_0131 q17x7f2_part_0132
    q17x7f2_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0135 : Tree := (.leaf [o17x814,o17x959])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0136 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0137 : Tree := (.leaf [o17x4716,o17x4824])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0138 : Tree := (.leaf [o17x4808,o17x4986,o17x1453])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0139 : Tree := (.split
    [o17x810,o17x4805,o17x4787,o17x4811,o17x4812,o17x4987] q17x7f2_part_0135 q17x7f2_part_0136
    q17x7f2_part_0137 q17x7f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0140 : Tree := (.split [o17x1080, o17x785, o17x4804,
    o17x4705, o17x4896, o17x1090, o17x4929, o17x1100, o17x938,
   o17x4893, o17x4710, o17x4977, o17x4781, o17x1252, o17x1310] q17x7f2_part_0124 q17x7f2_part_0129
    q17x7f2_part_0134 q17x7f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0145 : Tree := (.split [o17x810, o17x1080, o17x785, o17x4808,
   o17x1101, o17x4812, o17x4893] q17x7f2_part_0141 q17x7f2_part_0142 q17x7f2_part_0143
    q17x7f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0146 : Tree := (.leaf [o17x810, o17x1080, o17x785, o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0147 : Tree := (.leaf [o17x4821,o17x4895,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0148 : Tree := (.leaf [o17x810,o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0149 : Tree := (.leaf [o17x810,o17x4821,o17x785,o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0150 : Tree := (.split [o17x1187, o17x4896, o17x1100,
    o17x4670, o17x4893, o17x4977, o17x4781, o17x4952,
   o17x4700, o17x4967] q17x7f2_part_0146 q17x7f2_part_0147 q17x7f2_part_0148 q17x7f2_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0151 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0154 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0155 : Tree := (.split [o17x1187,o17x810,o17x4821,o17x4785]
    q17x7f2_part_0151 q17x7f2_part_0152 q17x7f2_part_0153 q17x7f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0156 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0157 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0160 : Tree := (.split
    [o17x810,o17x4785,o17x1080,o17x1101,o17x4812] q17x7f2_part_0156 q17x7f2_part_0157
    q17x7f2_part_0158 q17x7f2_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0161 : Tree := (.split [o17x1137, o17x4804, o17x4805,
    o17x4787, o17x4788, o17x1043, o17x4790, o17x4807,
   o17x1090, o17x4811, o17x1050, o17x4824, o17x945, o17x1056, o17x938, o17x4826, o17x4710,
   o17x1225, o17x1160, o17x4953, o17x4955] q17x7f2_part_0145 q17x7f2_part_0150 q17x7f2_part_0155
    q17x7f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0162 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0163 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0164 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0165 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0166 : Tree := (.split [o17x4818, o17x4675] q17x7f2_part_0162
    q17x7f2_part_0163 q17x7f2_part_0164 q17x7f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0167 : Tree := (.leaf [o17x1486])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0168 : Tree := (.leaf [o17x4893,o17x1453])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0169 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0170 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0171 : Tree := (.split [o17x4675] q17x7f2_part_0167
    q17x7f2_part_0168 q17x7f2_part_0169 q17x7f2_part_0170)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0176 : Tree := (.split [o17x4785] q17x7f2_part_0172
    q17x7f2_part_0173 q17x7f2_part_0174 q17x7f2_part_0175)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0177 : Tree := (.leaf [o17x4785,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0178 : Tree := (.split [o17x810, o17x1080, o17x785, o17x4804,
    o17x4805, o17x4787, o17x1043, o17x4808, o17x1090,
   o17x4811, o17x4689, o17x1100, o17x1101, o17x1056, o17x4812, o17x1336, o17x4816, o17x4988]
    q17x7f2_part_0166 q17x7f2_part_0171 q17x7f2_part_0176 q17x7f2_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0179 : Tree := (.split [o17x4803, o17x777, o17x1110,
    o17x4786, o17x4806, o17x954, o17x4688, o17x1091, o17x4810,
   o17x1092, o17x4822, o17x1444, o17x4950, o17x1286, o17x1378, o17x811, o17x1383, o17x4980,
   o17x4981, o17x1247, o17x1265, o17x849, o17x4982, o17x4983, o17x1314, o17x1308, o17x1391,
   o17x1309, o17x4984, o17x4931, o17x4985, o17x824, o17x4949, o17x825] q17x7f2_part_0119
    q17x7f2_part_0140 q17x7f2_part_0161 q17x7f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x7f2_part_0180 : Tree := (.split [] q17x7f2_part_0024 q17x7f2_part_0025
    q17x7f2_part_0110 q17x7f2_part_0179)

/-- Generated certificate tree. -/
noncomputable def q17x7f2 : Tree := q17x7f2_part_0180
theorem okq17x7f2 : (covered 17 dirs17 (3, 3, 5) (0, 1, 0) (1, 0, 1) q17x7f2 |||
  (sunMask% [
      "8z53/2z67/4z117/8z192/8z27/8z116/10202z1079/294z20/1000000000100001c9z21/90400",
      "800004z42/52z21/240002z458/2c000302z59/2z78/1z33/1z398/40000000808001z33/8z147",
      "/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
