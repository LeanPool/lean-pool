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
noncomputable def q17x7f2Part0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0002 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0004 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0005 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0007 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0008 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0009 : Tree := (.split [o17x777, o17x1110, o17x780, o17x4688,
    o17x1090, o17x4811, o17x4707, o17x4822, o17x4929,
   o17x4950, o17x1383] q17x7f2Part0005 q17x7f2Part0006 q17x7f2Part0007 q17x7f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0010 : Tree := (.split [o17x4786, o17x954, o17x1091,
    o17x4810, o17x794, o17x1444, o17x1378, o17x811, o17x1100,
   o17x4897, o17x4781, o17x4931, o17x824, o17x4949] q17x7f2Part0002 q17x7f2Part0003
    q17x7f2Part0004 q17x7f2Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0011 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0012 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0013 : Tree := (.leaf [o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0014 : Tree := (.leaf [o17x1137,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0015 : Tree := (.split [] q17x7f2Part0011 q17x7f2Part0012
    q17x7f2Part0013 q17x7f2Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0016 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0017 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0018 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0019 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0020 : Tree := (.leaf [o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0021 : Tree := (.split [o17x4949] q17x7f2Part0017
    q17x7f2Part0018 q17x7f2Part0019 q17x7f2Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0022 : Tree := (.leaf [o17x1137,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0023 : Tree := (.split [o17x810, o17x1110, o17x780, o17x4786,
    o17x1444, o17x1285, o17x1378, o17x4675, o17x4816,
   o17x4931] q17x7f2Part0015 q17x7f2Part0016 q17x7f2Part0021 q17x7f2Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0024 : Tree := (.split [o17x4803, o17x1077, o17x814,
    o17x1080, o17x4687, o17x785, o17x1085,
    o17x4806, o17x4705, o17x792, o17x959, o17x4689, o17x4792, o17x1101, o17x1253, o17x804,
    o17x4691, o17x805, o17x4943, o17x4944, o17x807, o17x1336, o17x4945, o17x4946, o17x4678,
    o17x4947, o17x1308, o17x4701, o17x1309, o17x1310, o17x1105, o17x4948, o17x1036, o17x1340]
    q17x7f2Part0000 q17x7f2Part0001 q17x7f2Part0010 q17x7f2Part0023)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0025 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0026 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0027 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0028 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0029 : Tree := (.leaf [o17x4805,o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0030 : Tree := (.split [o17x4803, o17x785, o17x4806,
    o17x4961, o17x794, o17x1092] q17x7f2Part0026 q17x7f2Part0027 q17x7f2Part0028
    q17x7f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0031 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0032 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0034 : Tree := (.leaf [o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0035 : Tree := (.split [o17x4715, o17x4806, o17x4731,
    o17x4733, o17x1241, o17x833, o17x4962, o17x4963,
   o17x4964] q17x7f2Part0031 q17x7f2Part0032 q17x7f2Part0033 q17x7f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0036 : Tree := (.leaf [o17x4806, o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0037 : Tree := (.leaf [o17x4715,o17x4823,o17x1338])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0038 : Tree := (.leaf [o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0039 : Tree := (.leaf [o17x4686,o17x4806,o17x794,o17x1092])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0040 : Tree := (.split [o17x4845, o17x4788, o17x4961,
    o17x4731, o17x833, o17x4844, o17x1383, o17x4965,
   o17x1308, o17x1530, o17x4963] q17x7f2Part0036 q17x7f2Part0037 q17x7f2Part0038
    q17x7f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0041 : Tree := (.leaf [o17x785,o17x794])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0042 : Tree := (.leaf [o17x785,o17x4961,o17x794,o17x1530])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0043 : Tree := (.leaf [o17x1530])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0044 : Tree := (.leaf [o17x785,o17x1530,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0045 : Tree := (.split
    [o17x4803,o17x4805,o17x4806,o17x4788,o17x4811,o17x1092,o17x833] q17x7f2Part0041
    q17x7f2Part0042 q17x7f2Part0043 q17x7f2Part0044)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0046 : Tree := (.split [o17x777, o17x1080, o17x4786,
    o17x1137, o17x1085, o17x954,
   o17x4956, o17x1091, o17x4810, o17x1046, o17x955, o17x1217, o17x4907, o17x4716, o17x1286,
   o17x1378, o17x4957, o17x1100, o17x4958, o17x4959, o17x4944, o17x1261, o17x4710, o17x4894,
   o17x4960, o17x1343] q17x7f2Part0030 q17x7f2Part0035 q17x7f2Part0040 q17x7f2Part0045)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0047 : Tree := (.leaf [o17x4958, o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0048 : Tree := (.leaf [o17x4698,o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0049 : Tree := (.leaf [o17x4958,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0050 : Tree := (.leaf [o17x4878,o17x4958])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0051 : Tree := (.split [o17x4715,
   o17x777, o17x941, o17x4961, o17x954, o17x1286, o17x1100] q17x7f2Part0047 q17x7f2Part0048
    q17x7f2Part0049 q17x7f2Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0052 : Tree := (.leaf [o17x1100,
   o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0053 : Tree := (.leaf [o17x4971])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0054 : Tree := (.leaf [o17x1100,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0055 : Tree := (.leaf [o17x1286,o17x1100,o17x1385])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0056 : Tree := (.split [o17x4715, o17x4665, o17x4698,
    o17x940, o17x954, o17x4972, o17x1383] q17x7f2Part0052 q17x7f2Part0053 q17x7f2Part0054
    q17x7f2Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0057 : Tree := (.leaf [o17x4715, o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0058 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0059 : Tree := (.leaf [o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0060 : Tree := (.leaf [o17x4715,o17x1286])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0061 : Tree := (.split [o17x4665, o17x4845, o17x4666,
    o17x4846, o17x1082, o17x4881, o17x883, o17x1046,
   o17x4973, o17x1100, o17x1383, o17x1385, o17x4858, o17x4974] q17x7f2Part0057 q17x7f2Part0058
    q17x7f2Part0059 q17x7f2Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0062 : Tree := (.leaf [o17x4715, o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0063 : Tree := (.leaf [o17x4715])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0064 : Tree := (.leaf
    [o17x4881,o17x4914,o17x1389,o17x1308,o17x4974])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0065 : Tree := (.leaf [o17x1080,o17x4686,o17x1308])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0066 : Tree := (.split [o17x777, o17x4845, o17x4786, o17x954,
    o17x4878, o17x1046, o17x1286, o17x1100, o17x4958,
   o17x4858] q17x7f2Part0062 q17x7f2Part0063 q17x7f2Part0064 q17x7f2Part0065)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0067 : Tree := (.split [o17x4731, o17x4956, o17x4868,
    o17x882, o17x955, o17x1352, o17x1217, o17x4872, o17x4823,
   o17x4907, o17x1241, o17x4892, o17x4716, o17x801, o17x1364, o17x4957, o17x4844, o17x4959,
   o17x4944, o17x4966, o17x1261, o17x807, o17x949, o17x1338, o17x4963, o17x957, o17x4967,
   o17x1358, o17x4904, o17x4968, o17x4969, o17x890, o17x4970, o17x1343] q17x7f2Part0051
    q17x7f2Part0056 q17x7f2Part0061 q17x7f2Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0068 : Tree := (.leaf [o17x4731, o17x882, o17x4959])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0069 : Tree := (.leaf [o17x4846,o17x4731,o17x882])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0070 : Tree := (.leaf [o17x4846,o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0071 : Tree := (.leaf [o17x4731,o17x1285,o17x4975])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0072 : Tree := (.split [o17x777, o17x4686, o17x1137]
    q17x7f2Part0068 q17x7f2Part0069 q17x7f2Part0070 q17x7f2Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0077 : Tree := (.split
    [o17x777,o17x4846,o17x4731,o17x882,o17x4970,o17x1343] q17x7f2Part0073 q17x7f2Part0074
    q17x7f2Part0075 q17x7f2Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0078 : Tree := (.leaf [o17x777,o17x4731,o17x4901])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0079 : Tree := (.leaf [o17x777,o17x4731,o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0080 : Tree := (.leaf [o17x4731,o17x4900,o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0081 : Tree := (.leaf [o17x777,o17x1041,o17x4900])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0082 : Tree := (.split [o17x4846,o17x1137,o17x4861,o17x4889]
    q17x7f2Part0078 q17x7f2Part0079 q17x7f2Part0080 q17x7f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0083 : Tree := (.leaf [o17x4975])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0084 : Tree := (.leaf [o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0085 : Tree := (.leaf [o17x1041,o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0086 : Tree := (.leaf [o17x1041])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0087 : Tree := (.split [o17x777,o17x4686,o17x1137,o17x1285]
    q17x7f2Part0083 q17x7f2Part0084 q17x7f2Part0085 q17x7f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0088 : Tree := (.split [o17x4821, o17x1133, o17x4788,
    o17x4789, o17x1045, o17x4790, o17x4956, o17x4868,
   o17x4881, o17x1046, o17x955, o17x1352, o17x4843, o17x1141, o17x4914, o17x1217, o17x1212,
   o17x4823, o17x4907, o17x1241, o17x4892, o17x4716, o17x1286, o17x1364, o17x1293, o17x4844,
   o17x1383, o17x4944, o17x1385, o17x957, o17x4967, o17x4858, o17x1067, o17x4904] q17x7f2Part0072
    q17x7f2Part0077 q17x7f2Part0082 q17x7f2Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0091 : Tree := (.leaf [o17x1050])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0092 : Tree := (.leaf [o17x1050])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0093 : Tree := (.split [o17x781, o17x4956, o17x4710,
    o17x4977, o17x1530, o17x1225, o17x4978] q17x7f2Part0089 q17x7f2Part0090 q17x7f2Part0091
    q17x7f2Part0092)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0095 : Tree := (.leaf [o17x4731,o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0096 : Tree := (.leaf [o17x4823])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0097 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0098 : Tree := (.split
    [o17x4956,o17x4914,o17x1241,o17x4957,o17x4965,o17x1530,o17x4979] q17x7f2Part0094
    q17x7f2Part0095 q17x7f2Part0096 q17x7f2Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0099 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0102 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0103 : Tree := (.split
    [o17x4956,o17x955,o17x1050,o17x1212,o17x944,o17x1241,o17x4978] q17x7f2Part0099
    q17x7f2Part0100 q17x7f2Part0101 q17x7f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0104 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0108 : Tree := (.split [o17x1041,o17x781,o17x1378,o17x4852]
    q17x7f2Part0104 q17x7f2Part0105 q17x7f2Part0106 q17x7f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0109 : Tree := (.split [o17x777, o17x4821, o17x4686,
    o17x1137, o17x4804, o17x4788, o17x4789, o17x4790,
   o17x4976, o17x1046, o17x1217, o17x4907, o17x1285, o17x4892, o17x1230, o17x1286, o17x4844,
   o17x1383, o17x4824, o17x4826, o17x1261, o17x4894, o17x4967, o17x4975, o17x4858, o17x1164]
    q17x7f2Part0093 q17x7f2Part0098 q17x7f2Part0103 q17x7f2Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0110 : Tree := (.split [o17x1187, o17x4895, o17x4787,
    o17x1043, o17x4896, o17x895, o17x4906, o17x1210,
   o17x4891, o17x1354, o17x1253, o17x945, o17x4951, o17x4897, o17x4893, o17x4952, o17x1371,
   o17x1324, o17x4953, o17x4954, o17x4899, o17x4955, o17x1374, o17x1376, o17x1236, o17x1274,
   o17x4801, o17x1361] q17x7f2Part0046 q17x7f2Part0067 q17x7f2Part0088 q17x7f2Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0111 : Tree := (.leaf [o17x4818, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0112 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0113 : Tree := (.leaf [o17x938])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0114 : Tree := (.leaf [o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0115 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0116 : Tree := (.split [o17x780] q17x7f2Part0112
    q17x7f2Part0113 q17x7f2Part0114 q17x7f2Part0115)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0117 : Tree := (.leaf [o17x4787,o17x4986])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0118 : Tree := (.leaf [o17x4818,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0119 : Tree := (.split [o17x810, o17x814,
   o17x1080, o17x785, o17x4804, o17x1086, o17x4705, o17x1090, o17x4811, o17x1100, o17x1101,
   o17x4812, o17x1336, o17x4675, o17x1453] q17x7f2Part0111 q17x7f2Part0116 q17x7f2Part0117
    q17x7f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0120 : Tree := (.leaf [o17x810, o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0121 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0122 : Tree := (.leaf [o17x810,o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0123 : Tree := (.leaf [o17x810,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0124 : Tree := (.split [o17x814, o17x4687,
   o17x1086, o17x4811, o17x959, o17x4689, o17x4987, o17x1036] q17x7f2Part0120 q17x7f2Part0121
    q17x7f2Part0122 q17x7f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0125 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0126 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0127 : Tree := (.leaf [o17x4807])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0128 : Tree := (.leaf [o17x4807])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0129 : Tree := (.split [o17x814, o17x4687, o17x4805,
    o17x4787, o17x4811, o17x4987, o17x934, o17x1036] q17x7f2Part0125 q17x7f2Part0126
    q17x7f2Part0127 q17x7f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0130 : Tree := (.leaf [o17x1187,
   o17x833, o17x1225, o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0131 : Tree := (.leaf [o17x4895,o17x833,o17x4987,o17x1036])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0132 : Tree := (.leaf [o17x4895,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0133 : Tree := (.leaf [o17x1187,o17x810,o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0134 : Tree := (.split [o17x4805, o17x1143, o17x4807,
    o17x4811, o17x4716, o17x1278, o17x4826] q17x7f2Part0130 q17x7f2Part0131 q17x7f2Part0132
    q17x7f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0135 : Tree := (.leaf [o17x814,o17x959])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0136 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0137 : Tree := (.leaf [o17x4716,o17x4824])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0138 : Tree := (.leaf [o17x4808,o17x4986,o17x1453])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0139 : Tree := (.split
    [o17x810,o17x4805,o17x4787,o17x4811,o17x4812,o17x4987] q17x7f2Part0135 q17x7f2Part0136
    q17x7f2Part0137 q17x7f2Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0140 : Tree := (.split [o17x1080, o17x785, o17x4804,
    o17x4705, o17x4896, o17x1090, o17x4929, o17x1100, o17x938,
   o17x4893, o17x4710, o17x4977, o17x4781, o17x1252, o17x1310] q17x7f2Part0124 q17x7f2Part0129
    q17x7f2Part0134 q17x7f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0145 : Tree := (.split [o17x810, o17x1080, o17x785, o17x4808,
   o17x1101, o17x4812, o17x4893] q17x7f2Part0141 q17x7f2Part0142 q17x7f2Part0143
    q17x7f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0146 : Tree := (.leaf [o17x810, o17x1080, o17x785, o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0147 : Tree := (.leaf [o17x4821,o17x4895,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0148 : Tree := (.leaf [o17x810,o17x4821])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0149 : Tree := (.leaf [o17x810,o17x4821,o17x785,o17x4987])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0150 : Tree := (.split [o17x1187, o17x4896, o17x1100,
    o17x4670, o17x4893, o17x4977, o17x4781, o17x4952,
   o17x4700, o17x4967] q17x7f2Part0146 q17x7f2Part0147 q17x7f2Part0148 q17x7f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0151 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0154 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0155 : Tree := (.split [o17x1187,o17x810,o17x4821,o17x4785]
    q17x7f2Part0151 q17x7f2Part0152 q17x7f2Part0153 q17x7f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0156 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0157 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0160 : Tree := (.split
    [o17x810,o17x4785,o17x1080,o17x1101,o17x4812] q17x7f2Part0156 q17x7f2Part0157
    q17x7f2Part0158 q17x7f2Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0161 : Tree := (.split [o17x1137, o17x4804, o17x4805,
    o17x4787, o17x4788, o17x1043, o17x4790, o17x4807,
   o17x1090, o17x4811, o17x1050, o17x4824, o17x945, o17x1056, o17x938, o17x4826, o17x4710,
   o17x1225, o17x1160, o17x4953, o17x4955] q17x7f2Part0145 q17x7f2Part0150 q17x7f2Part0155
    q17x7f2Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0162 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0163 : Tree := (.leaf [o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0164 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0165 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0166 : Tree := (.split [o17x4818, o17x4675] q17x7f2Part0162
    q17x7f2Part0163 q17x7f2Part0164 q17x7f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0167 : Tree := (.leaf [o17x1486])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0168 : Tree := (.leaf [o17x4893,o17x1453])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0169 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0170 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0171 : Tree := (.split [o17x4675] q17x7f2Part0167
    q17x7f2Part0168 q17x7f2Part0169 q17x7f2Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0176 : Tree := (.split [o17x4785] q17x7f2Part0172
    q17x7f2Part0173 q17x7f2Part0174 q17x7f2Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0177 : Tree := (.leaf [o17x4785,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0178 : Tree := (.split [o17x810, o17x1080, o17x785, o17x4804,
    o17x4805, o17x4787, o17x1043, o17x4808, o17x1090,
   o17x4811, o17x4689, o17x1100, o17x1101, o17x1056, o17x4812, o17x1336, o17x4816, o17x4988]
    q17x7f2Part0166 q17x7f2Part0171 q17x7f2Part0176 q17x7f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0179 : Tree := (.split [o17x4803, o17x777, o17x1110,
    o17x4786, o17x4806, o17x954, o17x4688, o17x1091, o17x4810,
   o17x1092, o17x4822, o17x1444, o17x4950, o17x1286, o17x1378, o17x811, o17x1383, o17x4980,
   o17x4981, o17x1247, o17x1265, o17x849, o17x4982, o17x4983, o17x1314, o17x1308, o17x1391,
   o17x1309, o17x4984, o17x4931, o17x4985, o17x824, o17x4949, o17x825] q17x7f2Part0119
    q17x7f2Part0140 q17x7f2Part0161 q17x7f2Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x7f2Part0180 : Tree := (.split [] q17x7f2Part0024 q17x7f2Part0025
    q17x7f2Part0110 q17x7f2Part0179)

/-- Generated certificate tree. -/
noncomputable def q17x7f2 : Tree := q17x7f2Part0180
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
