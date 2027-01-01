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


/-- Subdivision tree `q17x7f1` for the tripleq17x7face1 case. -/
noncomputable def q17x7f1Part0000 : Tree := (.leaf [o17x777, o17x1110, o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0001 : Tree := (.leaf [o17x777,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0002 : Tree := (.leaf [o17x4819])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0003 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0004 : Tree := (.leaf [o17x4819,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0005 : Tree := (.split [o17x1110] q17x7f1Part0001
    q17x7f1Part0002 q17x7f1Part0003 q17x7f1Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0006 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0010 : Tree := (.split [o17x777,o17x1110] q17x7f1Part0006
    q17x7f1Part0007 q17x7f1Part0008 q17x7f1Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0011 : Tree := (.leaf [o17x1110,o17x4818,o17x4820])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0012 : Tree := (.split [o17x4803, o17x810, o17x4756,
    o17x1080, o17x1137,
    o17x4758, o17x4804, o17x4805, o17x4806, o17x954, o17x4807, o17x4808, o17x1090, o17x4809,
    o17x4810, o17x4811, o17x4689, o17x1383, o17x4812, o17x4813, o17x4814, o17x4815, o17x4816,
    o17x4817] q17x7f1Part0000 q17x7f1Part0005 q17x7f1Part0010 q17x7f1Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0013 : Tree := (.leaf [o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0015 : Tree := (.leaf [o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0017 : Tree := (.split [o17x4803,
   o17x810, o17x4756, o17x954, o17x4809, o17x1198, o17x1101, o17x4812] q17x7f1Part0013
    q17x7f1Part0014 q17x7f1Part0015 q17x7f1Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0018 : Tree := (.leaf [o17x810, o17x4689])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0019 : Tree := (.leaf [o17x1212,o17x4838,o17x1178,o17x4839])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0020 : Tree := (.leaf [o17x810,o17x4689,o17x1178])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0021 : Tree := (.leaf [o17x810,o17x4689])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0022 : Tree := (.split [o17x4832, o17x1124, o17x1210,
    o17x1094, o17x4833, o17x1152, o17x4834, o17x4835,
   o17x1160, o17x4836, o17x4837] q17x7f1Part0018 q17x7f1Part0019 q17x7f1Part0020
    q17x7f1Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0023 : Tree := (.leaf [o17x4809, o17x1198, o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0024 : Tree := (.leaf [o17x1198,o17x1160,o17x1164])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0025 : Tree := (.leaf [o17x1160,o17x1164])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0026 : Tree := (.leaf [o17x1124,o17x1198,o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0027 : Tree := (.split [o17x810, o17x1137, o17x1210,
    o17x1094, o17x4831, o17x4689, o17x1383, o17x4840,
   o17x4836, o17x4837] q17x7f1Part0023 q17x7f1Part0024 q17x7f1Part0025 q17x7f1Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0028 : Tree := (.leaf [o17x4803, o17x4809, o17x4812])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0029 : Tree := (.leaf [o17x1210,o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0030 : Tree := (.leaf [o17x1210,o17x1094,o17x4812,o17x4836])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0031 : Tree := (.leaf [o17x4803,o17x991])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0032 : Tree := (.split [o17x810, o17x1137, o17x4832,
    o17x1124, o17x4808, o17x4689, o17x4840, o17x1160,
   o17x4837] q17x7f1Part0028 q17x7f1Part0029 q17x7f1Part0030 q17x7f1Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0033 : Tree := (.split [o17x4821, o17x4819, o17x4686,
    o17x4804, o17x4805, o17x4810, o17x1096, o17x4822,
   o17x1099, o17x4823, o17x4824, o17x4813, o17x4825, o17x4826, o17x1156, o17x4827, o17x4828,
   o17x4817, o17x1119, o17x1289, o17x4829, o17x1120, o17x1121, o17x4830] q17x7f1Part0017
    q17x7f1Part0022 q17x7f1Part0027 q17x7f1Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0038 : Tree := (.split [o17x4803, o17x777, o17x1110,
    o17x4806,
   o17x4809, o17x1101] q17x7f1Part0034 q17x7f1Part0035 q17x7f1Part0036 q17x7f1Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0039 : Tree := (.leaf [o17x4803, o17x1110,
   o17x4809])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0040 : Tree := (.leaf [o17x1210,o17x4813,o17x4837])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0041 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0042 : Tree := (.leaf [o17x4809,o17x1210])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0043 : Tree := (.split [o17x777, o17x4822, o17x1099,
    o17x4689, o17x1101, o17x1160] q17x7f1Part0039 q17x7f1Part0040 q17x7f1Part0041
    q17x7f1Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0044 : Tree := (.leaf [o17x4806,o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0045 : Tree := (.leaf [o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0046 : Tree := (.leaf [o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0047 : Tree := (.leaf [o17x4806,o17x1101])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0048 : Tree := (.split [o17x777,o17x1110,o17x4809,o17x1210]
    q17x7f1Part0044 q17x7f1Part0045 q17x7f1Part0046 q17x7f1Part0047)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0049 : Tree := (.leaf [o17x1110,o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0051 : Tree := (.leaf [o17x1110,o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0052 : Tree := (.leaf [o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0053 : Tree := (.split
    [o17x4803,o17x4756,o17x4809,o17x1101,o17x4812,o17x4813] q17x7f1Part0049 q17x7f1Part0050
    q17x7f1Part0051 q17x7f1Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0054 : Tree := (.split [o17x810, o17x4821, o17x4819,
    o17x4686, o17x1137, o17x4804, o17x4805, o17x954, o17x4810,
   o17x4811, o17x1094, o17x4842, o17x4831, o17x1383, o17x4824, o17x4814, o17x938, o17x4827,
   o17x4817, o17x1119, o17x1120, o17x4830] q17x7f1Part0038 q17x7f1Part0043 q17x7f1Part0048
    q17x7f1Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0055 : Tree := (.leaf [o17x4818, o17x4805, o17x4806,
    o17x1288])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0056 : Tree := (.leaf [o17x4818,o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0057 : Tree := (.leaf [o17x4819,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0058 : Tree := (.leaf [o17x4819,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0059 : Tree := (.leaf [o17x4818,o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0060 : Tree := (.split [o17x4805,o17x1288,o17x1285]
    q17x7f1Part0056 q17x7f1Part0057 q17x7f1Part0058 q17x7f1Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0061 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0062 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0063 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0064 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0065 : Tree := (.split [o17x4805,o17x4806,o17x954,o17x4817]
    q17x7f1Part0061 q17x7f1Part0062 q17x7f1Part0063 q17x7f1Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0066 : Tree := (.leaf [o17x4818,o17x4806,o17x1288,o17x4844])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0067 : Tree := (.split [o17x4803, o17x810, o17x1109,
    o17x4756, o17x1110, o17x4758, o17x1085, o17x1124,
   o17x4808, o17x1090, o17x4809, o17x4811, o17x4843, o17x4689, o17x4812, o17x4829] q17x7f1Part0055
    q17x7f1Part0060 q17x7f1Part0065 q17x7f1Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0068 : Tree := (.split [o17x4785, o17x1041, o17x4786,
    o17x4787, o17x4788, o17x4789, o17x1043,
    o17x1045, o17x4790, o17x4791, o17x4707, o17x1046, o17x1049, o17x1050, o17x1051, o17x4792,
    o17x811, o17x1056, o17x4793, o17x4794, o17x4795, o17x4796, o17x4797, o17x1065, o17x4798,
    o17x4799, o17x1066, o17x4800, o17x1067, o17x1068, o17x1069, o17x1070, o17x1071, o17x1074,
    o17x1075, o17x4801, o17x4802] q17x7f1Part0012 q17x7f1Part0033 q17x7f1Part0054
    q17x7f1Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0069 : Tree := (.leaf [o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0070 : Tree := (.leaf [o17x1241,o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0071 : Tree := (.leaf [o17x1241])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0072 : Tree := (.leaf [o17x1241,o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0073 : Tree := (.split [o17x4832, o17x4788, o17x1099,
    o17x1051, o17x1260, o17x4800] q17x7f1Part0069 q17x7f1Part0070 q17x7f1Part0071
    q17x7f1Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0074 : Tree := (.leaf [o17x4869, o17x1099,
   o17x4800])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0075 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0076 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0077 : Tree := (.leaf [o17x4869,o17x1099,o17x4800])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0078 : Tree := (.split [o17x4832, o17x4788, o17x4790,
    o17x4868, o17x1241, o17x1436] q17x7f1Part0074 q17x7f1Part0075 q17x7f1Part0076
    q17x7f1Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0079 : Tree := (.leaf [o17x4788,o17x4798])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0080 : Tree := (.leaf [o17x1225,o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0081 : Tree := (.leaf [o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0082 : Tree := (.leaf [o17x4788,o17x1436])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0083 : Tree := (.split
    [o17x4790,o17x4868,o17x1241,o17x4870,o17x1191,o17x4800] q17x7f1Part0079 q17x7f1Part0080
    q17x7f1Part0081 q17x7f1Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0085 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0087 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0088 : Tree := (.split
    [o17x4832,o17x4788,o17x1099,o17x1051,o17x1241,o17x1260,o17x1436,o17x4800] q17x7f1Part0084
    q17x7f1Part0085 q17x7f1Part0086 q17x7f1Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0089 : Tree := (.split [o17x900, o17x4785, o17x4819,
    o17x1168,
   o17x1041, o17x4804, o17x4805, o17x1045, o17x4822, o17x1212, o17x4865, o17x4866, o17x4813,
   o17x4825, o17x4840, o17x4867, o17x4827, o17x1508, o17x1178, o17x1204, o17x4817, o17x4829]
    q17x7f1Part0073 q17x7f1Part0078 q17x7f1Part0083 q17x7f1Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0094 : Tree := (.split [o17x1187, o17x4878, o17x4842,
    o17x4840] q17x7f1Part0090 q17x7f1Part0091 q17x7f1Part0092 q17x7f1Part0093)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0096 : Tree := (.leaf [o17x4879])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0098 : Tree := (.leaf [o17x4879])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0099 : Tree := (.split [o17x962,o17x1187] q17x7f1Part0095
    q17x7f1Part0096 q17x7f1Part0097 q17x7f1Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0104 : Tree := (.split [o17x962,o17x1187] q17x7f1Part0100
    q17x7f1Part0101 q17x7f1Part0102 q17x7f1Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0105 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0106 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0107 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0108 : Tree := (.leaf [o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0109 : Tree := (.split [o17x4748,o17x4869,o17x4878]
    q17x7f1Part0105 q17x7f1Part0106 q17x7f1Part0107 q17x7f1Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0110 : Tree := (.split [o17x900, o17x4821, o17x4785,
    o17x1133, o17x1041, o17x4832, o17x4789, o17x4790,
   o17x4868, o17x4791, o17x1173, o17x4871, o17x4872, o17x4865, o17x1241, o17x1426, o17x4827,
   o17x4873, o17x1225, o17x1436, o17x4874, o17x1204, o17x1532, o17x4875, o17x4876, o17x4877]
    q17x7f1Part0094 q17x7f1Part0099 q17x7f1Part0104 q17x7f1Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0112 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0113 : Tree := (.leaf [o17x962,o17x963])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0115 : Tree := (.split [o17x4785, o17x1508] q17x7f1Part0111
    q17x7f1Part0112 q17x7f1Part0113 q17x7f1Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0120 : Tree := (.split [o17x962,o17x1187] q17x7f1Part0116
    q17x7f1Part0117 q17x7f1Part0118 q17x7f1Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0121 : Tree := (.leaf [o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0122 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0123 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0124 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0125 : Tree := (.split [o17x962,o17x963] q17x7f1Part0121
    q17x7f1Part0122 q17x7f1Part0123 q17x7f1Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0127 : Tree := (.leaf [o17x1187])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0128 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0129 : Tree := (.leaf [o17x4869,o17x1426])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0130 : Tree := (.split [o17x4785,o17x4832,o17x1225]
    q17x7f1Part0126 q17x7f1Part0127 q17x7f1Part0128 q17x7f1Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0131 : Tree := (.split [o17x900, o17x4821, o17x4819,
    o17x1041, o17x4805, o17x1045, o17x4790, o17x4868,
   o17x4791, o17x4842, o17x4872, o17x4865, o17x1241, o17x4870, o17x4866, o17x1182, o17x4813,
   o17x4814, o17x4825, o17x4840, o17x4880, o17x4827, o17x1178, o17x1436, o17x1385, o17x1204,
   o17x4817, o17x1191, o17x4877] q17x7f1Part0115 q17x7f1Part0120 q17x7f1Part0125
    q17x7f1Part0130)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0132 : Tree := (.leaf [o17x4819, o17x4827])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0133 : Tree := (.leaf
    [o17x4789,o17x4871,o17x1413,o17x1426,o17x4827])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0134 : Tree := (.leaf [o17x4819,o17x1426,o17x4827])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0135 : Tree := (.leaf [o17x1440,o17x1413])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0136 : Tree := (.split [o17x4884, o17x1124, o17x4822,
    o17x1099, o17x4828, o17x4829] q17x7f1Part0132 q17x7f1Part0133 q17x7f1Part0134
    q17x7f1Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0137 : Tree := (.leaf [o17x1124,o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0138 : Tree := (.leaf [o17x919,o17x1124,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0139 : Tree := (.leaf [o17x1133,o17x919,o17x4791,o17x4813])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0140 : Tree := (.leaf [o17x919,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0141 : Tree := (.split
    [o17x4748,o17x4871,o17x1413,o17x1426,o17x4885] q17x7f1Part0137 q17x7f1Part0138
    q17x7f1Part0139 q17x7f1Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0142 : Tree := (.leaf [o17x4884,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0143 : Tree := (.leaf [o17x4884])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0145 : Tree := (.leaf [o17x4884,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0146 : Tree := (.split
    [o17x4819,o17x4822,o17x4813,o17x1426,o17x4827] q17x7f1Part0142 q17x7f1Part0143
    q17x7f1Part0144 q17x7f1Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0147 : Tree := (.leaf [o17x4829])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0148 : Tree := (.leaf [o17x4748])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0149 : Tree := (.leaf [o17x4748,o17x4829])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0150 : Tree := (.leaf [o17x4748,o17x4829])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0151 : Tree := (.split [o17x4884, o17x1124, o17x4871,
    o17x1099, o17x1440, o17x1413, o17x4885, o17x4815] q17x7f1Part0147 q17x7f1Part0148
    q17x7f1Part0149 q17x7f1Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0152 : Tree := (.split [o17x900, o17x4821, o17x4785,
    o17x1041, o17x4869, o17x4832, o17x4878, o17x4881,
   o17x1172, o17x1173, o17x4841, o17x4882, o17x1051, o17x4865, o17x1199, o17x1241, o17x4844,
   o17x1260, o17x4825, o17x4883, o17x4867, o17x4873, o17x1436, o17x1266, o17x1203, o17x1204,
   o17x4875] q17x7f1Part0136 q17x7f1Part0141 q17x7f1Part0146 q17x7f1Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0153 : Tree := (.split [o17x4845, o17x4846, o17x1082,
    o17x4847, o17x1143, o17x1149, o17x1150, o17x1096,
   o17x1152, o17x1127, o17x4848, o17x4834, o17x1050, o17x4823, o17x1146, o17x4849, o17x1154,
   o17x4850, o17x4851, o17x4852, o17x4838, o17x1156, o17x1442, o17x4853, o17x1160, o17x1162,
   o17x4854, o17x4855, o17x4856, o17x4857, o17x4858, o17x1164, o17x4859, o17x4860, o17x4861,
   o17x4837, o17x4862, o17x4863, o17x4864] q17x7f1Part0089 q17x7f1Part0110 q17x7f1Part0131
    q17x7f1Part0152)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0154 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0155 : Tree := (.leaf [o17x944])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0156 : Tree := (.leaf [o17x781,o17x4899])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0157 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0158 : Tree := (.split [o17x777, o17x1187, o17x4895,
    o17x4686, o17x4896, o17x1230, o17x4897,
   o17x1225, o17x4898] q17x7f1Part0154 q17x7f1Part0155 q17x7f1Part0156 q17x7f1Part0157)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0159 : Tree := (.leaf [o17x1187,
   o17x4895])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0160 : Tree := (.leaf
    [o17x4895,o17x4846,o17x963,o17x4848,o17x4831])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0161 : Tree := (.leaf [o17x1187,o17x4895])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0162 : Tree := (.leaf [o17x4785,o17x4895,o17x4831,o17x1243])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0163 : Tree := (.split [o17x4896, o17x4868, o17x4900,
    o17x4901, o17x1127, o17x4823, o17x1230, o17x1154,
   o17x4813, o17x1246, o17x1233, o17x1067, o17x1235, o17x1136, o17x1236] q17x7f1Part0159
    q17x7f1Part0160 q17x7f1Part0161 q17x7f1Part0162)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0164 : Tree := (.leaf [o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0165 : Tree := (.leaf [o17x4901])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0166 : Tree := (.leaf [o17x4901])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0167 : Tree := (.leaf [o17x4901])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0168 : Tree := (.split [o17x777, o17x1187, o17x4895,
    o17x4686, o17x4896, o17x944, o17x1230, o17x1246, o17x4899] q17x7f1Part0164 q17x7f1Part0165
    q17x7f1Part0166 q17x7f1Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0169 : Tree := (.leaf [o17x777, o17x1187,
   o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0170 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0171 : Tree := (.leaf [o17x777,o17x1187,o17x4896])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0172 : Tree := (.leaf [o17x810,o17x4707,o17x4689])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0173 : Tree := (.split [o17x4785, o17x4686, o17x4901,
    o17x1096, o17x1127, o17x4831, o17x4823, o17x4813,
   o17x938, o17x1120, o17x1067, o17x1235, o17x1243, o17x4898] q17x7f1Part0169 q17x7f1Part0170
    q17x7f1Part0171 q17x7f1Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0174 : Tree := (.split [o17x1137, o17x4804, o17x4805,
    o17x1143, o17x4788, o17x1043, o17x4807, o17x4810,
   o17x4881, o17x1046, o17x1094, o17x1352, o17x4843, o17x4891, o17x1217, o17x1285, o17x4892,
   o17x4792, o17x4824, o17x4893, o17x4894, o17x1160, o17x1065, o17x4798, o17x4799, o17x4830,
   o17x1361] q17x7f1Part0158 q17x7f1Part0163 q17x7f1Part0168 q17x7f1Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0175 : Tree := (.leaf [o17x4895, o17x1197, o17x4804,
    o17x4893])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0176 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0177 : Tree := (.leaf [o17x4895,o17x1197,o17x4891,o17x4893])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0178 : Tree := (.leaf
    [o17x4804,o17x1046,o17x4905,o17x4838,o17x1156,o17x1508,o17x4799,o17x1243])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0179 : Tree := (.split [o17x1251, o17x1043, o17x963,
    o17x4810, o17x1096,
   o17x4798, o17x4904, o17x4830] q17x7f1Part0175 q17x7f1Part0176 q17x7f1Part0177
    q17x7f1Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0180 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0181 : Tree := (.leaf [o17x4856])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0182 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0183 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0184 : Tree := (.split [o17x962,o17x1197,o17x902,o17x1241]
    q17x7f1Part0180 q17x7f1Part0181 q17x7f1Part0182 q17x7f1Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0185 : Tree := (.leaf [o17x4830])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0189 : Tree := (.split
    [o17x962,o17x1197,o17x4810,o17x4891,o17x1241] q17x7f1Part0185 q17x7f1Part0186
    q17x7f1Part0187 q17x7f1Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0190 : Tree := (.leaf [o17x4785, o17x963, o17x4905,
   o17x1508, o17x4798, o17x4904, o17x1243])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0191 : Tree := (.leaf
    [o17x962,o17x963,o17x902,o17x1508,o17x1121])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0192 : Tree := (.leaf [o17x962,o17x1197])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0193 : Tree := (.leaf
    [o17x4785,o17x4905,o17x1508,o17x4798,o17x1243])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0194 : Tree := (.split [o17x4810, o17x1241, o17x4825,
    o17x4838, o17x1156] q17x7f1Part0190 q17x7f1Part0191 q17x7f1Part0192 q17x7f1Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0195 : Tree := (.split [o17x4846, o17x1082, o17x4847,
    o17x4805, o17x1143, o17x1149, o17x4868, o17x4881,
   o17x4900, o17x1150, o17x4901, o17x1094, o17x4841, o17x1127, o17x4848, o17x4902, o17x4823,
   o17x1230, o17x4824, o17x4903, o17x1154, o17x1182, o17x4813, o17x4850, o17x1246, o17x1116,
   o17x1247, o17x1237, o17x1160, o17x1385, o17x1204, o17x4817, o17x1532, o17x1191, o17x1067,
   o17x1236, o17x1384, o17x1361] q17x7f1Part0179 q17x7f1Part0184 q17x7f1Part0189
    q17x7f1Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0197 : Tree := (.leaf [o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0198 : Tree := (.leaf [o17x4846])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0200 : Tree := (.split [o17x4804, o17x955,
   o17x1241, o17x4899] q17x7f1Part0196 q17x7f1Part0197 q17x7f1Part0198 q17x7f1Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0202 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0205 : Tree := (.split
    [o17x962,o17x4846,o17x4841,o17x1241,o17x1191,o17x4899] q17x7f1Part0201 q17x7f1Part0202
    q17x7f1Part0203 q17x7f1Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0207 : Tree := (.leaf [o17x1191])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0208 : Tree := (.leaf [o17x4731])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0209 : Tree := (.leaf [o17x1191])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0210 : Tree := (.split
    [o17x4846,o17x955,o17x4841,o17x1241,o17x4899] q17x7f1Part0206 q17x7f1Part0207
    q17x7f1Part0208 q17x7f1Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0211 : Tree := (.leaf [o17x1241,o17x4899])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0212 : Tree := (.leaf [o17x4841,o17x1204,o17x1191])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0213 : Tree := (.leaf [o17x4841,o17x1191,o17x4899])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0214 : Tree := (.leaf [o17x1204,o17x1191])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0215 : Tree := (.split [o17x4846,o17x4847,o17x4804,o17x4848]
    q17x7f1Part0211 q17x7f1Part0212 q17x7f1Part0213 q17x7f1Part0214)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0216 : Tree := (.split [o17x1187, o17x4895, o17x4788,
    o17x1251, o17x1043, o17x4896, o17x895, o17x963, o17x4868,
   o17x4810, o17x4906, o17x4881, o17x4900, o17x4901, o17x1094, o17x1352, o17x1127, o17x4891,
   o17x1217, o17x4823, o17x4907, o17x4892, o17x1230, o17x1364, o17x1246, o17x1385, o17x1067,
   o17x4904, o17x1136, o17x1236, o17x4861, o17x1384, o17x1361] q17x7f1Part0200 q17x7f1Part0205
    q17x7f1Part0210 q17x7f1Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0217 : Tree := (.leaf [o17x4707, o17x4831,
   o17x4689, o17x1120])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0218 : Tree := (.leaf [o17x4868,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0219 : Tree := (.leaf [o17x4831,o17x4894,o17x1120])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0220 : Tree := (.leaf [o17x4707,o17x1120])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0221 : Tree := (.split [o17x4686, o17x1137, o17x1043,
    o17x4807, o17x4881,
   o17x4900, o17x1099, o17x4825, o17x1256, o17x4836, o17x1121] q17x7f1Part0217 q17x7f1Part0218
    q17x7f1Part0219 q17x7f1Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0222 : Tree := (.leaf [o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0223 : Tree := (.leaf [o17x1241])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0224 : Tree := (.leaf [o17x1043])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0225 : Tree := (.leaf [o17x1051,o17x1241])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0226 : Tree := (.split [o17x4846, o17x4847, o17x1149,
    o17x4868, o17x4900, o17x1150, o17x4901, o17x4905,
   o17x4848, o17x1146, o17x1154, o17x1182, o17x4838, o17x1156, o17x1508, o17x1237, o17x1204,
   o17x1191, o17x1121, o17x1384, o17x1361] q17x7f1Part0222 q17x7f1Part0223 q17x7f1Part0224
    q17x7f1Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0227 : Tree := (.leaf [o17x4807,
   o17x1246])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0228 : Tree := (.leaf
    [o17x4846,o17x1149,o17x4905,o17x1508,o17x1237,o17x1204,o17x1191])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0229 : Tree := (.leaf
    [o17x4846,o17x4807,o17x963,o17x1237,o17x1204,o17x1191,o17x4904])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0230 : Tree := (.leaf
    [o17x4807,o17x4905,o17x1237,o17x1204,o17x1191,o17x1121])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0231 : Tree := (.split [o17x4847, o17x1043, o17x4868,
    o17x4881, o17x1046, o17x4900, o17x4901, o17x4848,
   o17x1217, o17x1230, o17x4792, o17x1154, o17x4911, o17x1256, o17x1361] q17x7f1Part0227
    q17x7f1Part0228 q17x7f1Part0229 q17x7f1Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0232 : Tree := (.leaf [o17x4686, o17x1137, o17x1120])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0233 : Tree := (.leaf
    [o17x4846,o17x4847,o17x4868,o17x4838,o17x1204,o17x1191,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0234 : Tree := (.leaf
    [o17x4846,o17x4847,o17x4868,o17x1204,o17x1191,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0235 : Tree := (.leaf
    [o17x4847,o17x4838,o17x1442,o17x1204,o17x1361])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0236 : Tree := (.split [o17x1043, o17x1046, o17x1135,
    o17x4905, o17x4848, o17x4834, o17x1099, o17x1051,
   o17x4792, o17x1146, o17x4825, o17x1508, o17x1256, o17x1121, o17x4830, o17x4912, o17x4862]
    q17x7f1Part0232 q17x7f1Part0233 q17x7f1Part0234 q17x7f1Part0235)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0237 : Tree := (.split [o17x4785, o17x1082, o17x4804,
    o17x4805, o17x4908, o17x4909, o17x4810, o17x1094,
   o17x1096, o17x1152, o17x1127, o17x4823, o17x4824, o17x4813, o17x4850, o17x4796, o17x1160,
   o17x4817, o17x4798, o17x1066, o17x4857, o17x4800, o17x1067, o17x4910, o17x1235, o17x1243,
   o17x1433, o17x1136, o17x4837] q17x7f1Part0221 q17x7f1Part0226 q17x7f1Part0231
    q17x7f1Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0238 : Tree := (.split [o17x4821, o17x4819, o17x1041,
    o17x1209, o17x4789, o17x1045, o17x4790, o17x4791,
   o17x1210, o17x1211, o17x1141, o17x4886, o17x4842, o17x4887, o17x4822, o17x4888, o17x1050,
   o17x1212, o17x1112, o17x1114, o17x1293, o17x4844, o17x1383, o17x4866, o17x4826, o17x4852,
   o17x4840, o17x4827, o17x1178, o17x4828, o17x1164, o17x1215, o17x1075, o17x4889, o17x4890]
    q17x7f1Part0174 q17x7f1Part0195 q17x7f1Part0216 q17x7f1Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0239 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0241 : Tree := (.leaf [o17x4806])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0242 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0243 : Tree := (.split [o17x4803,
   o17x810, o17x4756, o17x1043, o17x1288, o17x1003, o17x1025] q17x7f1Part0239 q17x7f1Part0240
    q17x7f1Part0241 q17x7f1Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0244 : Tree := (.leaf [o17x4803, o17x810, o17x1288, o17x1285,
    o17x4928])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0245 : Tree := (.leaf
    [o17x1029,o17x1210,o17x1127,o17x4823,o17x1199,o17x1285,o17x4928])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0246 : Tree := (.leaf [o17x810,o17x1127,o17x1285])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0247 : Tree := (.leaf
    [o17x4803,o17x1288,o17x1029,o17x1199,o17x4928])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0248 : Tree := (.split [o17x1275, o17x1276, o17x4884,
    o17x4833, o17x1003, o17x4927, o17x4838, o17x1025,
   o17x1280, o17x1071] q17x7f1Part0244 q17x7f1Part0245 q17x7f1Part0246 q17x7f1Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0249 : Tree := (.leaf [o17x1288,o17x1025])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0250 : Tree := (.leaf [o17x1025,o17x1280])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0251 : Tree := (.leaf [o17x4819,o17x1288])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0252 : Tree := (.leaf [o17x1288,o17x1025])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0253 : Tree := (.split
    [o17x4803,o17x810,o17x4756,o17x1043,o17x1285,o17x1248] q17x7f1Part0249 q17x7f1Part0250
    q17x7f1Part0251 q17x7f1Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0254 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0255 : Tree := (.leaf [o17x1029])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0256 : Tree := (.leaf [o17x810])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0257 : Tree := (.leaf [o17x4930])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0258 : Tree := (.split [o17x4803, o17x4756, o17x1043,
    o17x1288, o17x4809, o17x1003, o17x4929, o17x1025,
   o17x4928] q17x7f1Part0254 q17x7f1Part0255 q17x7f1Part0256 q17x7f1Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0259 : Tree := (.split [o17x4785, o17x1110, o17x1082,
    o17x4758,
   o17x4787, o17x1045, o17x4807, o17x1030, o17x4808, o17x4791, o17x4811, o17x1046, o17x4920,
   o17x4921, o17x4843, o17x4749, o17x4922, o17x4907, o17x811, o17x4844, o17x1057, o17x4923,
   o17x4924, o17x1067, o17x4925, o17x1270, o17x4926, o17x1316, o17x1271] q17x7f1Part0243
    q17x7f1Part0248 q17x7f1Part0253 q17x7f1Part0258)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0260 : Tree := (.leaf [o17x4927,
   o17x4931, o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0261 : Tree := (.leaf
    [o17x1297,o17x4927,o17x1442,o17x4932,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0262 : Tree := (.leaf [o17x4796,o17x4875,o17x1067,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0263 : Tree := (.leaf [o17x1297,o17x4927,o17x4932,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0264 : Tree := (.split [o17x1082, o17x4727, o17x1096,
    o17x1003, o17x1413, o17x4770] q17x7f1Part0260 q17x7f1Part0261 q17x7f1Part0262
    q17x7f1Part0263)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0265 : Tree := (.leaf [o17x1003])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0266 : Tree := (.leaf [o17x4748,o17x4871])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0267 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0268 : Tree := (.leaf [o17x1003])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0269 : Tree := (.split [o17x1082, o17x4847, o17x4727,
    o17x4760, o17x4885, o17x1442, o17x1204, o17x4770,
   o17x4875, o17x4854] q17x7f1Part0265 q17x7f1Part0266 q17x7f1Part0267 q17x7f1Part0268)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0270 : Tree := (.leaf [o17x4727, o17x4770, o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0271 : Tree := (.leaf [o17x1440,o17x1241,o17x4885])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0272 : Tree := (.leaf [o17x1241,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0273 : Tree := (.leaf [o17x4727,o17x4885,o17x4770])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0274 : Tree := (.split [o17x1082, o17x4847, o17x1096,
    o17x1413, o17x1442, o17x1204, o17x4875, o17x4854] q17x7f1Part0270 q17x7f1Part0271
    q17x7f1Part0272 q17x7f1Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0275 : Tree := (.leaf [o17x1082])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0276 : Tree := (.leaf [o17x1013,o17x1442])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0277 : Tree := (.leaf [o17x1082,o17x1442])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0278 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0279 : Tree := (.split [o17x4727, o17x1003, o17x1297,
    o17x4927, o17x4760, o17x4873, o17x4770, o17x4932,
   o17x4933] q17x7f1Part0275 q17x7f1Part0276 q17x7f1Part0277 q17x7f1Part0278)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0280 : Tree := (.split [o17x900, o17x4785, o17x4869,
    o17x4884, o17x1143, o17x1149, o17x4807, o17x1030,
   o17x1173, o17x4833, o17x1127, o17x4848, o17x4834, o17x4835, o17x4907, o17x1199, o17x1293,
   o17x4844, o17x4838, o17x4840, o17x1220, o17x4853, o17x1436, o17x1160, o17x1266, o17x4856]
    q17x7f1Part0264 q17x7f1Part0269 q17x7f1Part0274 q17x7f1Part0279)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0281 : Tree := (.leaf [o17x4756, o17x1110, o17x4921,
    o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0282 : Tree := (.leaf [o17x4884,o17x4834,o17x1270])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0283 : Tree := (.leaf [o17x4834,o17x4689,o17x991,o17x4827])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0284 : Tree := (.leaf [o17x1110,o17x4884,o17x1029,o17x4921])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0285 : Tree := (.split [o17x810, o17x4819, o17x4758,
    o17x1043, o17x4807, o17x1030,
   o17x4808, o17x4811, o17x4925, o17x4889] q17x7f1Part0281 q17x7f1Part0282 q17x7f1Part0283
    q17x7f1Part0284)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0286 : Tree := (.leaf [o17x1029,o17x4827])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0287 : Tree := (.leaf [o17x4869,o17x1241,o17x4827,o17x1178])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0288 : Tree := (.leaf [o17x1241,o17x4827,o17x1178])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0289 : Tree := (.leaf [o17x4869,o17x4727,o17x4873,o17x4770])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0290 : Tree := (.split
    [o17x900,o17x4819,o17x4884,o17x4838,o17x1436,o17x1204] q17x7f1Part0286 q17x7f1Part0287
    q17x7f1Part0288 q17x7f1Part0289)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0291 : Tree := (.leaf [o17x810, o17x4884, o17x4920, o17x1286,
    o17x1100,
   o17x1120, o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0292 : Tree := (.leaf
    [o17x900,o17x1241,o17x1178,o17x1436,o17x1204])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0293 : Tree := (.leaf
    [o17x1094,o17x1212,o17x4792,o17x1178,o17x1204,o17x1120,o17x4912])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0294 : Tree := (.leaf
    [o17x4884,o17x1043,o17x4807,o17x1030,o17x1436,o17x1316])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0295 : Tree := (.split [o17x4819, o17x4790, o17x4834,
    o17x4865, o17x811, o17x4838, o17x4827, o17x4817,
   o17x4799, o17x4936, o17x4889] q17x7f1Part0291 q17x7f1Part0292 q17x7f1Part0293
    q17x7f1Part0294)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0296 : Tree := (.leaf [o17x810, o17x4819, o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0297 : Tree := (.leaf [o17x900,o17x4727])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0298 : Tree := (.leaf [o17x810,o17x4819])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0299 : Tree := (.leaf [o17x810,o17x1110,o17x4727,o17x4843])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0300 : Tree := (.split [o17x4758, o17x4884, o17x4807,
    o17x1029, o17x1030, o17x4808, o17x4921, o17x4749,
   o17x4834, o17x1057, o17x4838, o17x4770, o17x4925] q17x7f1Part0296 q17x7f1Part0297
    q17x7f1Part0298 q17x7f1Part0299)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0301 : Tree := (.split [o17x4785, o17x1041, o17x1082,
    o17x4787, o17x1045, o17x4791, o17x1046, o17x1210,
   o17x4833, o17x1096, o17x1152, o17x1127, o17x4835, o17x4822, o17x4922, o17x4907, o17x1285,
   o17x4844, o17x4923, o17x4826, o17x4840, o17x4795, o17x4796, o17x4853, o17x1248, o17x1160,
   o17x4836, o17x1066, o17x4857, o17x4800, o17x1067, o17x1164, o17x4934, o17x4935, o17x4839,
   o17x4837, o17x4862] q17x7f1Part0285 q17x7f1Part0290 q17x7f1Part0295 q17x7f1Part0300)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0302 : Tree := (.leaf [o17x4764, o17x4803, o17x4756,
    o17x4791, o17x4929])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0303 : Tree := (.leaf [o17x4764,o17x4785,o17x4869,o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0304 : Tree := (.leaf [o17x4764,o17x4803,o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0305 : Tree := (.leaf
    [o17x4764,o17x4803,o17x4737,o17x4881,o17x4941])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0306 : Tree := (.split [o17x1110, o17x4758, o17x4787,
    o17x1288, o17x793, o17x4843, o17x4833, o17x4835, o17x4907,
   o17x811] q17x7f1Part0302 q17x7f1Part0303 q17x7f1Part0304 q17x7f1Part0305)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0307 : Tree := (.leaf
    [o17x4764,o17x900,o17x4737,o17x4785,o17x4835,o17x4932])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0308 : Tree := (.leaf [o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0309 : Tree := (.leaf [o17x900,o17x1285])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0310 : Tree := (.leaf [o17x1285,o17x1067])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0311 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0312 : Tree := (.split [o17x4785, o17x1082, o17x4869,
    o17x4787, o17x4881, o17x4843, o17x4833, o17x1096,
   o17x1127, o17x4835, o17x4931] q17x7f1Part0308 q17x7f1Part0309 q17x7f1Part0310
    q17x7f1Part0311)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0313 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0314 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0315 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0316 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0317 : Tree := (.split [o17x4764, o17x4737, o17x4785,
    o17x4869, o17x4942, o17x4881, o17x4843, o17x4835,
   o17x4931, o17x1431] q17x7f1Part0313 q17x7f1Part0314 q17x7f1Part0315 q17x7f1Part0316)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0318 : Tree := (.split [o17x1275, o17x1276, o17x4727,
    o17x4884, o17x1291, o17x4807, o17x1029, o17x1030,
   o17x4808, o17x1173, o17x4937, o17x4920, o17x4921, o17x1003, o17x4938, o17x4750, o17x4939,
   o17x4922, o17x4927, o17x1174, o17x1200, o17x4923, o17x1205, o17x4838, o17x4840, o17x4940,
   o17x1280, o17x1498, o17x4930, o17x1220, o17x1266, o17x4770, o17x1304, o17x4925] q17x7f1Part0306
    q17x7f1Part0307 q17x7f1Part0312 q17x7f1Part0317)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0319 : Tree := (.split [o17x1109, o17x4804, o17x4832,
    o17x1124, o17x4913, o17x4788, o17x4841, o17x1099,
   o17x4914, o17x1051, o17x1146, o17x1260, o17x4825, o17x1261, o17x4815, o17x1156, o17x4915,
   o17x4867, o17x4828, o17x4916, o17x1185, o17x4917, o17x1065, o17x4918, o17x4829, o17x1397,
   o17x1411, o17x4919, o17x1263, o17x4860] q17x7f1Part0259 q17x7f1Part0280 q17x7f1Part0301
    q17x7f1Part0318)
/-- Generated certificate helper. -/
noncomputable def q17x7f1Part0320 : Tree := (.split [] q17x7f1Part0068 q17x7f1Part0153
    q17x7f1Part0238 q17x7f1Part0319)

/-- Generated certificate tree. -/
noncomputable def q17x7f1 : Tree := q17x7f1Part0320
theorem okq17x7f1 : (covered 17 dirs17 (3, 3, 5) (-1, 0, 0) (0, 1, 1) q17x7f1 |||
  (sunMask% [
      "cz29/2z198/8z27/400000000044z26/4z109/2z215/8z182/8z35/80008z13/44z369/4z174/1",
      "4000002z386/88z33/1004z80/1z30/414f010b8z16/160000000040100a48z20/41000000002z",
      "45/1z110/852400000048z12/24800240001z278/az28/100000000fz14/420000004000008az8",
      "1/200ez28/34z199/8z42/1z26/1000004000008z17/1z125/100cz12/1000000000c000002000",
      "000002z13/8z59/c200000010008z103/21z13/4z93/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
