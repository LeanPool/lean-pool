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


/-- Subdivision tree `q17x7f4` for the tripleq17x7face4 case. -/
noncomputable def q17x7f4_part_0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0005 : Tree := (.split [o17x784,o17x741,o17x4667,o17x801]
    q17x7f4_part_0001 q17x7f4_part_0002 q17x7f4_part_0003 q17x7f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0007 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0008 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0009 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0010 : Tree := (.split [o17x4803,o17x4983,o17x770]
    q17x7f4_part_0006 q17x7f4_part_0007 q17x7f4_part_0008 q17x7f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0011 : Tree := (.leaf [o17x4667,o17x801,o17x5028])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0012 : Tree := (.leaf [o17x4818,o17x4667])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0013 : Tree := (.leaf [o17x4818,o17x5028])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0014 : Tree := (.leaf [o17x4818,o17x4758])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0015 : Tree := (.split [o17x741] q17x7f4_part_0011
    q17x7f4_part_0012 q17x7f4_part_0013 q17x7f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0016 : Tree := (.split [o17x777, o17x780, o17x1137,
    o17x1085, o17x792, o17x4707, o17x796, o17x4689, o17x4792, o17x752, o17x1101, o17x4690,
    o17x4691, o17x805, o17x4816, o17x1452, o17x4692, o17x4948, o17x1332, o17x1273] q17x7f4_part_0000
    q17x7f4_part_0005 q17x7f4_part_0010 q17x7f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0017 : Tree := (.leaf [o17x1085])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0018 : Tree := (.leaf [o17x1467])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0019 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0020 : Tree := (.leaf [o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0021 : Tree := (.split [o17x4665, o17x780, o17x4729,
    o17x4707, o17x4689, o17x1101, o17x805,
   o17x5030, o17x770, o17x1332] q17x7f4_part_0017 q17x7f4_part_0018 q17x7f4_part_0019
    q17x7f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0022 : Tree := (.leaf [o17x780,
   o17x805, o17x4988])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0023 : Tree := (.leaf [o17x780,o17x4730,o17x770])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0024 : Tree := (.leaf [o17x780,o17x4707,o17x805])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0025 : Tree := (.leaf [o17x4707,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0026 : Tree := (.split [o17x777, o17x899, o17x4729, o17x853,
    o17x4667, o17x1467, o17x772] q17x7f4_part_0022 q17x7f4_part_0023 q17x7f4_part_0024
    q17x7f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0027 : Tree := (.leaf
    [o17x4818,o17x780,o17x4729,o17x4758,o17x1085,o17x4707,o17x805])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0028 : Tree := (.leaf [o17x777,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0029 : Tree := (.leaf [o17x777,o17x1291])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0030 : Tree := (.leaf [o17x777,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0031 : Tree := (.leaf [o17x780,o17x1291,o17x5031])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0032 : Tree := (.split
    [o17x899,o17x4729,o17x853,o17x4707,o17x1467,o17x4915] q17x7f4_part_0028 q17x7f4_part_0029
    q17x7f4_part_0030 q17x7f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0033 : Tree := (.split [o17x785, o17x787, o17x741, o17x983,
    o17x792, o17x4809, o17x796, o17x4668, o17x747,
   o17x4999, o17x752, o17x754, o17x991, o17x4669, o17x4690, o17x4676, o17x4816, o17x1000,
   o17x4692, o17x4678, o17x5029, o17x868, o17x4917, o17x825, o17x4681, o17x4754, o17x1273,
   o17x4696] q17x7f4_part_0021 q17x7f4_part_0026 q17x7f4_part_0027 q17x7f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0034 : Tree := (.leaf [o17x777, o17x1110, o17x4818, o17x780,
    o17x1137, o17x1086, o17x4808, o17x792, o17x4707,
   o17x4689, o17x5032, o17x5033, o17x4816, o17x4988, o17x5028])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0035 : Tree := (.leaf [o17x1085, o17x4678])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0036 : Tree := (.leaf [o17x4739,o17x4678,o17x4681])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0037 : Tree := (.leaf [o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0038 : Tree := (.leaf [o17x1110])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0039 : Tree := (.split [o17x777, o17x1086, o17x1101,
    o17x4816, o17x4692] q17x7f4_part_0035 q17x7f4_part_0036 q17x7f4_part_0037 q17x7f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0040 : Tree := (.leaf [o17x777, o17x4729, o17x4667, o17x1101,
    o17x4681])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0041 : Tree := (.leaf [o17x4729,o17x4667,o17x1467])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0042 : Tree := (.leaf [o17x1198,o17x1101,o17x4692])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0043 : Tree := (.leaf [o17x1198,o17x1101,o17x5035])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0044 : Tree := (.split [o17x1291, o17x796, o17x5010,
    o17x4816, o17x4915, o17x4678, o17x951, o17x928] q17x7f4_part_0040 q17x7f4_part_0041
    q17x7f4_part_0042 q17x7f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0045 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0046 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0047 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0048 : Tree := (.leaf [o17x1080])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0049 : Tree := (.split [o17x1110, o17x1086, o17x4808,
    o17x796, o17x1365, o17x4816, o17x1397, o17x4754] q17x7f4_part_0045 q17x7f4_part_0046
    q17x7f4_part_0047 q17x7f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0052 : Tree := (.leaf [o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0054 : Tree := (.split
    [o17x4803,o17x1110,o17x1086,o17x1101,o17x4915,o17x1441] q17x7f4_part_0050 q17x7f4_part_0051
    q17x7f4_part_0052 q17x7f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0055 : Tree := (.split [o17x4818, o17x780, o17x1137,
    o17x4758, o17x787, o17x741, o17x792, o17x4809, o17x4707,
   o17x4820, o17x4999, o17x4689, o17x5033, o17x1452, o17x4988, o17x5034, o17x1273] q17x7f4_part_0039
    q17x7f4_part_0044 q17x7f4_part_0049 q17x7f4_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0056 : Tree := (.split [o17x810, o17x4756, o17x814, o17x4686,
    o17x4704, o17x4687, o17x4727,
    o17x1034, o17x788, o17x4688, o17x793, o17x4938, o17x959, o17x4702, o17x4831, o17x1378,
    o17x5025, o17x4726, o17x755, o17x4943, o17x4671, o17x987, o17x4706, o17x4675, o17x1446,
    o17x5026, o17x4700, o17x1447, o17x1476, o17x1485, o17x4701, o17x1448, o17x1119, o17x1120,
    o17x769, o17x4925, o17x5027, o17x980, o17x4777] q17x7f4_part_0016 q17x7f4_part_0033
    q17x7f4_part_0034 q17x7f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0057 : Tree := (.leaf [o17x4686, o17x774])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0058 : Tree := (.leaf [o17x774])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0059 : Tree := (.leaf [o17x4686,o17x4988,o17x774])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0060 : Tree := (.leaf [o17x4988])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0061 : Tree := (.split [o17x4748, o17x4757,
   o17x740, o17x1291, o17x793, o17x4699, o17x4668, o17x747, o17x4690, o17x4681, o17x4755]
    q17x7f4_part_0057 q17x7f4_part_0058 q17x7f4_part_0059 q17x7f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0063 : Tree := (.leaf [o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0065 : Tree := (.leaf [o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0066 : Tree := (.split [o17x4748, o17x4757, o17x1291,
    o17x4759, o17x4699, o17x747, o17x1021, o17x4760,
   o17x4738, o17x770] q17x7f4_part_0062 q17x7f4_part_0063 q17x7f4_part_0064 q17x7f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0067 : Tree := (.leaf [o17x4686, o17x4667, o17x792, o17x747,
    o17x4943])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0068 : Tree := (.leaf [o17x4748,o17x4759,o17x1021,o17x5038])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0069 : Tree := (.leaf [o17x780,o17x792,o17x1021,o17x4943])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0070 : Tree := (.leaf [o17x1021,o17x4943])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0071 : Tree := (.split [o17x4757, o17x4704, o17x1291,
    o17x793, o17x4668, o17x4988, o17x1447, o17x951, o17x1271] q17x7f4_part_0067 q17x7f4_part_0068
    q17x7f4_part_0069 q17x7f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0072 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0073 : Tree := (.leaf [o17x4760])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0074 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0075 : Tree := (.leaf [o17x4760])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0076 : Tree := (.split [o17x4748, o17x4757, o17x4759,
    o17x4699, o17x1021, o17x5038, o17x4988, o17x1447,
   o17x770, o17x1028] q17x7f4_part_0072 q17x7f4_part_0073 q17x7f4_part_0074 q17x7f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0077 : Tree := (.split [o17x810, o17x4756, o17x4729, o17x785,
    o17x787, o17x853,
   o17x741, o17x788, o17x1288, o17x796, o17x990, o17x958, o17x959, o17x4702, o17x754, o17x4669,
   o17x4671, o17x4676, o17x4743, o17x4678, o17x4947, o17x1485, o17x4701, o17x4917, o17x5031,
   o17x872, o17x928, o17x4754, o17x5037, o17x4724, o17x4722] q17x7f4_part_0061 q17x7f4_part_0066
    q17x7f4_part_0071 q17x7f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0078 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0079 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0080 : Tree := (.leaf [o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0081 : Tree := (.leaf [o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0082 : Tree := (.split [o17x785, o17x787, o17x796, o17x4762]
    q17x7f4_part_0078 q17x7f4_part_0079 q17x7f4_part_0080 q17x7f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0083 : Tree := (.leaf [o17x740,o17x4763])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0084 : Tree := (.leaf [o17x4763,o17x4682])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0086 : Tree := (.leaf [o17x4763])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0087 : Tree := (.split
    [o17x785,o17x4765,o17x4738,o17x5039,o17x4762] q17x7f4_part_0083 q17x7f4_part_0084
    q17x7f4_part_0085 q17x7f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0088 : Tree := (.leaf [o17x787,o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0089 : Tree := (.leaf [o17x4738,o17x4724])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0090 : Tree := (.leaf [o17x787,o17x1173,o17x5035])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0091 : Tree := (.leaf [o17x4764,o17x4989,o17x1173])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0092 : Tree := (.split [o17x810,o17x785,o17x1460,o17x5039]
    q17x7f4_part_0088 q17x7f4_part_0089 q17x7f4_part_0090 q17x7f4_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0093 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0094 : Tree := (.leaf [o17x4764,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0095 : Tree := (.leaf [o17x4764,o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0096 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0097 : Tree := (.split
    [o17x4989,o17x1173,o17x4921,o17x4783,o17x1460,o17x5013] q17x7f4_part_0093 q17x7f4_part_0094
    q17x7f4_part_0095 q17x7f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0098 : Tree := (.split [o17x4737, o17x4748, o17x838,
    o17x4757, o17x4729, o17x853, o17x741, o17x788, o17x1291,
   o17x4759, o17x4699, o17x744, o17x990, o17x985, o17x1021, o17x959, o17x1473, o17x4702,
   o17x4750, o17x4751, o17x4760, o17x754, o17x4767, o17x4669, o17x4676, o17x4741, o17x4742,
   o17x5038, o17x4743, o17x4917, o17x770, o17x1027, o17x872, o17x1028, o17x4754, o17x4746,
   o17x4722] q17x7f4_part_0082 q17x7f4_part_0087 q17x7f4_part_0092 q17x7f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0099 : Tree := (.leaf [o17x4757, o17x4686, o17x1137, o17x792,
    o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0100 : Tree := (.leaf [o17x4757,o17x796,o17x1021])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0101 : Tree := (.leaf
    [o17x4686,o17x1137,o17x792,o17x796,o17x5034])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0102 : Tree := (.leaf [o17x4757,o17x1021,o17x4940,o17x1497])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0103 : Tree := (.split [o17x4704, o17x4729,
   o17x853, o17x1198, o17x4943, o17x4671, o17x4678, o17x1485, o17x4701, o17x5040, o17x1271,
   o17x5037] q17x7f4_part_0099 q17x7f4_part_0100 q17x7f4_part_0101 q17x7f4_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0104 : Tree := (.leaf [o17x4704, o17x4767, o17x5038,
    o17x1271])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0105 : Tree := (.leaf [o17x4748,o17x4759,o17x1099,o17x5031])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0106 : Tree := (.leaf [o17x4704,o17x1173,o17x1497,o17x1271])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0107 : Tree := (.leaf [o17x4764,o17x4989])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0108 : Tree := (.split [o17x4757, o17x4729, o17x853,
    o17x1021, o17x1198, o17x754, o17x4671, o17x4940, o17x872,
   o17x4754, o17x5037] q17x7f4_part_0104 q17x7f4_part_0105 q17x7f4_part_0106 q17x7f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0109 : Tree := (.leaf [o17x1086, o17x4678, o17x5034])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0110 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0111 : Tree := (.leaf [o17x1110,o17x1086])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0112 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0113 : Tree := (.split [o17x4803, o17x1137, o17x1092,
    o17x1198, o17x4943, o17x4671, o17x4700, o17x4940,
   o17x1497, o17x4797] q17x7f4_part_0109 q17x7f4_part_0110 q17x7f4_part_0111 q17x7f4_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0114 : Tree := (.leaf [o17x4764,o17x4803,o17x853,o17x1173])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0115 : Tree := (.split [o17x810, o17x4756, o17x780, o17x785,
    o17x787, o17x741, o17x1291, o17x1288, o17x793,
   o17x990, o17x959, o17x4702, o17x4669, o17x4986, o17x4988, o17x1447, o17x4947, o17x5035,
   o17x1203, o17x4917, o17x928, o17x1332, o17x4722, o17x936] q17x7f4_part_0103 q17x7f4_part_0108
    q17x7f4_part_0113 q17x7f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0116 : Tree := (.leaf [o17x780, o17x787, o17x4699,
   o17x985])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0117 : Tree := (.leaf [o17x4699,o17x4921,o17x985])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0118 : Tree := (.leaf [o17x4756,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0119 : Tree := (.leaf [o17x780,o17x4699,o17x985])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0120 : Tree := (.split [o17x4729, o17x785, o17x4989,
   o17x744, o17x4702, o17x754, o17x4917, o17x4754, o17x4722] q17x7f4_part_0116 q17x7f4_part_0117
    q17x7f4_part_0118 q17x7f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0123 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0124 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0125 : Tree := (.split [o17x4729, o17x4989, o17x4759,
    o17x4937, o17x4699, o17x744, o17x4921, o17x985, o17x754,
   o17x1439, o17x4722] q17x7f4_part_0121 q17x7f4_part_0122 q17x7f4_part_0123 q17x7f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0126 : Tree := (.leaf [o17x4756, o17x4729, o17x4702,
   o17x4754])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0127 : Tree := (.leaf
    [o17x4729,o17x1172,o17x4937,o17x985,o17x4702])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0128 : Tree := (.leaf [o17x4756,o17x1275,o17x4937])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0129 : Tree := (.leaf [o17x1275,o17x1092,o17x4937,o17x1439])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0130 : Tree := (.split [o17x810, o17x780, o17x1276, o17x4989,
    o17x4917] q17x7f4_part_0126 q17x7f4_part_0127 q17x7f4_part_0128 q17x7f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0135 : Tree := (.split
    [o17x780,o17x1275,o17x1276,o17x4989,o17x4937,o17x985,o17x5020] q17x7f4_part_0131
    q17x7f4_part_0132 q17x7f4_part_0133 q17x7f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0136 : Tree := (.split [o17x4764, o17x4737, o17x853,
    o17x1291, o17x1173, o17x990, o17x1021, o17x1473, o17x1099,
   o17x4750, o17x4751, o17x4760, o17x4669, o17x4783, o17x1176, o17x4994, o17x4923, o17x4676,
   o17x4741, o17x4769, o17x4988, o17x5039, o17x5005, o17x1410, o17x770, o17x5011, o17x1027,
   o17x1028, o17x928, o17x5013, o17x5041, o17x5037] q17x7f4_part_0120 q17x7f4_part_0125
    q17x7f4_part_0130 q17x7f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0137 : Tree := (.split [o17x899, o17x4758, o17x4727, o17x983,
    o17x1029, o17x1090, o17x4942, o17x4809, o17x746,
   o17x4999, o17x5010, o17x1326, o17x4929, o17x4922, o17x1037, o17x991, o17x937, o17x4672,
   o17x1466, o17x1467, o17x1468, o17x4915, o17x1441, o17x868, o17x4924, o17x5036, o17x5027,
   o17x4934, o17x4839, o17x4725] q17x7f4_part_0077 q17x7f4_part_0098 q17x7f4_part_0115
    q17x7f4_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0138 : Tree := (.leaf [o17x810, o17x814, o17x1080, o17x4804,
    o17x954, o17x5025, o17x1383, o17x4675, o17x4816])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0139 : Tree := (.leaf [o17x810, o17x814, o17x1080,
   o17x792])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0140 : Tree := (.leaf [o17x810,o17x814,o17x1291,o17x4999])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0141 : Tree := (.leaf [o17x810,o17x814,o17x1080,o17x4909])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0142 : Tree := (.leaf
    [o17x810,o17x1080,o17x1124,o17x4909,o17x1379])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0143 : Tree := (.split [o17x4727, o17x741, o17x1288, o17x793,
    o17x959, o17x4888, o17x4922, o17x5025, o17x5032,
   o17x755, o17x1489, o17x1460, o17x4946, o17x1441, o17x5044] q17x7f4_part_0139 q17x7f4_part_0140
    q17x7f4_part_0141 q17x7f4_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0144 : Tree := (.leaf [o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0145 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0146 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0147 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0148 : Tree := (.split [o17x810, o17x1080, o17x4804,
    o17x4787, o17x954, o17x1383, o17x755, o17x1056, o17x1205,
   o17x4674, o17x4816] q17x7f4_part_0144 q17x7f4_part_0145 q17x7f4_part_0146 q17x7f4_part_0147)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0149 : Tree := (.leaf
    [o17x810,o17x4785,o17x1080,o17x4787,o17x1124,o17x954,o17x4878,o17x1056,o17x1460])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0150 : Tree := (.split [o17x4803, o17x4756, o17x1110,
    o17x4818, o17x780, o17x1137, o17x4758, o17x4806, o17x788,
   o17x1086, o17x4807, o17x4808, o17x1090, o17x4809, o17x4811, o17x4843, o17x4820, o17x1198,
   o17x4689, o17x4892, o17x1037, o17x805, o17x4996, o17x4812, o17x4943, o17x5033, o17x5042,
   o17x5035, o17x1486, o17x1256, o17x1397, o17x1499, o17x4975, o17x809, o17x5043] q17x7f4_part_0138
    q17x7f4_part_0143 q17x7f4_part_0148 q17x7f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0151 : Tree := (.leaf [o17x810, o17x899, o17x1137, o17x4806,
    o17x788, o17x1086,
   o17x4811, o17x4820, o17x5025, o17x5049, o17x5005])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0152 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0153 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0154 : Tree := (.leaf [o17x5049])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0156 : Tree := (.split
    [o17x4764,o17x4737,o17x787,o17x983,o17x937] q17x7f4_part_0152 q17x7f4_part_0153
    q17x7f4_part_0154 q17x7f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0157 : Tree := (.leaf [o17x814, o17x5025, o17x5049])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0158 : Tree := (.leaf [o17x899,o17x851,o17x5025,o17x5049])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0159 : Tree := (.leaf
    [o17x1109,o17x4892,o17x5025,o17x1489,o17x1379])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0160 : Tree := (.leaf [o17x1109,o17x1116,o17x4693])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0161 : Tree := (.split [o17x1168, o17x1137, o17x4806,
    o17x1124, o17x788, o17x1086, o17x4909, o17x4820,
   o17x4888, o17x4689, o17x4850] q17x7f4_part_0157 q17x7f4_part_0158 q17x7f4_part_0159
    q17x7f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0162 : Tree := (.leaf [o17x4737,
   o17x1137, o17x787])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0163 : Tree := (.leaf [o17x4737,o17x1326])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0164 : Tree := (.leaf [o17x1109,o17x787,o17x1124,o17x4689])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0165 : Tree := (.leaf [o17x1109,o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0166 : Tree := (.split [o17x899, o17x1168, o17x788, o17x4937,
    o17x4850, o17x4943, o17x1025] q17x7f4_part_0162 q17x7f4_part_0163 q17x7f4_part_0164
    q17x7f4_part_0165)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0167 : Tree := (.split [o17x4803, o17x4756, o17x1110,
    o17x4818, o17x780, o17x4758, o17x741, o17x1291,
   o17x4719, o17x1090, o17x4942, o17x4809, o17x793, o17x1173, o17x1092, o17x959, o17x4929,
   o17x4922, o17x1378, o17x1504, o17x1492, o17x5047, o17x4915, o17x1402, o17x1441, o17x4917,
   o17x5048, o17x4752, o17x1027] q17x7f4_part_0151 q17x7f4_part_0156 q17x7f4_part_0161
    q17x7f4_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0168 : Tree := (.leaf [o17x4803, o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0169 : Tree := (.leaf [o17x4989,o17x983,o17x1028])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0170 : Tree := (.leaf [o17x4803,o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0171 : Tree := (.leaf
    [o17x4989,o17x793,o17x5051,o17x758,o17x1028])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0172 : Tree := (.split [o17x780, o17x741, o17x1092, o17x990,
   o17x4751, o17x4783, o17x937, o17x1007, o17x4782] q17x7f4_part_0168 q17x7f4_part_0169
    q17x7f4_part_0170 q17x7f4_part_0171)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0173 : Tree := (.leaf [o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0174 : Tree := (.leaf [o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0176 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0177 : Tree := (.split [o17x780, o17x4989, o17x5001,
    o17x5051, o17x990, o17x1473, o17x4751, o17x4783, o17x5017,
   o17x758, o17x1007, o17x4742, o17x1028] q17x7f4_part_0173 q17x7f4_part_0174 q17x7f4_part_0175
    q17x7f4_part_0176)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0178 : Tree := (.leaf [o17x4803, o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0179 : Tree := (.leaf [o17x5051,o17x990,o17x4742])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0180 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0181 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0182 : Tree := (.split [o17x780, o17x793, o17x5001, o17x4811,
    o17x1092, o17x1135, o17x1421, o17x4782] q17x7f4_part_0178 q17x7f4_part_0179 q17x7f4_part_0180
    q17x7f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0183 : Tree := (.leaf [o17x780, o17x4989, o17x4783])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0184 : Tree := (.leaf [o17x4989,o17x4783])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0185 : Tree := (.leaf [o17x1109,o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0186 : Tree := (.leaf [o17x1109,o17x4989])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0187 : Tree := (.split [o17x4884, o17x5001, o17x1092,
    o17x4751, o17x4760, o17x758, o17x5000, o17x4741,
   o17x4742, o17x4931, o17x1421, o17x5052] q17x7f4_part_0183 q17x7f4_part_0184 q17x7f4_part_0185
    q17x7f4_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0188 : Tree := (.split [o17x4764, o17x899, o17x4737,
    o17x1275, o17x1276, o17x4727, o17x1291, o17x4942,
   o17x4809, o17x1173, o17x4937, o17x4920, o17x4999, o17x1099, o17x1326, o17x4929, o17x991,
   o17x4994, o17x4986, o17x5047, o17x5020, o17x5022, o17x5005, o17x1410, o17x5011, o17x1027,
   o17x4877, o17x1439, o17x4993, o17x5050] q17x7f4_part_0172 q17x7f4_part_0177 q17x7f4_part_0182
    q17x7f4_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0189 : Tree := (.leaf [o17x810, o17x741, o17x1489])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0190 : Tree := (.leaf [o17x4832,o17x741,o17x1489])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0191 : Tree := (.leaf [o17x810,o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0192 : Tree := (.leaf [o17x4832,o17x4788,o17x4878])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0193 : Tree := (.split [o17x4818, o17x787, o17x4787,
    o17x1086, o17x1043, o17x1099, o17x4888] q17x7f4_part_0189 q17x7f4_part_0190 q17x7f4_part_0191
    q17x7f4_part_0192)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0194 : Tree := (.leaf [o17x787, o17x4888,
   o17x4689, o17x4693])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0195 : Tree := (.leaf [o17x4764,o17x4804,o17x1099,o17x4927])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0196 : Tree := (.leaf [o17x4804,o17x787,o17x1099])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0197 : Tree := (.leaf [o17x4764,o17x4804,o17x1099,o17x4927])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0198 : Tree := (.split [o17x919, o17x4832, o17x4787,
    o17x1043, o17x991, o17x4992] q17x7f4_part_0194 q17x7f4_part_0195 q17x7f4_part_0196
    q17x7f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0199 : Tree := (.leaf [o17x810,o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0200 : Tree := (.leaf [o17x1045])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0202 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0204 : Tree := (.split [o17x919, o17x4804, o17x4832,
    o17x4787, o17x4913, o17x4788, o17x1043, o17x1099,
   o17x4689, o17x991, o17x1265] q17x7f4_part_0200 q17x7f4_part_0201 q17x7f4_part_0202
    q17x7f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0205 : Tree := (.split [o17x4803, o17x1109, o17x4756,
    o17x1110, o17x780, o17x4758, o17x1124, o17x788, o17x4808,
   o17x1090, o17x4809, o17x793, o17x4811, o17x4707, o17x4937, o17x4929, o17x4922, o17x1286,
   o17x811, o17x4812, o17x4850, o17x1116, o17x1025, o17x1225, o17x1486, o17x4917, o17x1397,
   o17x1411] q17x7f4_part_0193 q17x7f4_part_0198 q17x7f4_part_0199 q17x7f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0206 : Tree := (.leaf [o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0207 : Tree := (.leaf [o17x780,o17x5001])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0208 : Tree := (.leaf [o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0209 : Tree := (.leaf [o17x4788])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0210 : Tree := (.split [o17x4764, o17x4803, o17x4737,
   o17x919, o17x4758, o17x793, o17x4843, o17x811, o17x1260] q17x7f4_part_0206 q17x7f4_part_0207
    q17x7f4_part_0208 q17x7f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0211 : Tree := (.leaf [o17x793, o17x4741])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0212 : Tree := (.leaf [o17x4751,o17x4741])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0213 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0214 : Tree := (.leaf [o17x4751,o17x4741])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0215 : Tree := (.split [o17x4764, o17x899, o17x4737,
    o17x5001, o17x4760, o17x1260, o17x5000, o17x5022,
   o17x4932] q17x7f4_part_0211 q17x7f4_part_0212 q17x7f4_part_0213 q17x7f4_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0216 : Tree := (.leaf [o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0217 : Tree := (.leaf [o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0218 : Tree := (.leaf [o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0219 : Tree := (.leaf [o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0220 : Tree := (.split [o17x4764, o17x4803, o17x919,
    o17x4758, o17x4913, o17x4788, o17x4843, o17x4929, o17x811,
   o17x1146, o17x1260, o17x1156] q17x7f4_part_0216 q17x7f4_part_0217 q17x7f4_part_0218
    q17x7f4_part_0219)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0221 : Tree := (.leaf [o17x899, o17x793, o17x1156, o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0222 : Tree := (.leaf [o17x899,o17x4751,o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0223 : Tree := (.leaf
    [o17x4758,o17x4809,o17x793,o17x4833,o17x4835,o17x4997,o17x1156])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0224 : Tree := (.leaf [o17x899,o17x793,o17x1156,o17x1068])
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0225 : Tree := (.split [o17x4764, o17x4737, o17x4869,
    o17x4832, o17x4913, o17x4843, o17x4760, o17x811,
   o17x1260, o17x1200, o17x4941, o17x1431] q17x7f4_part_0221 q17x7f4_part_0222 q17x7f4_part_0223
    q17x7f4_part_0224)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0226 : Tree := (.split [o17x1109, o17x1275, o17x1276,
    o17x4804, o17x4727, o17x1124, o17x1030, o17x4808,
   o17x4942, o17x1173, o17x4811, o17x1092, o17x4937, o17x4920, o17x4999, o17x1099, o17x4922,
   o17x4927, o17x991, o17x1139, o17x4923, o17x5018, o17x4852, o17x1205, o17x1116, o17x4815,
   o17x1025, o17x1506, o17x1508, o17x5053, o17x4930, o17x1220, o17x1185, o17x1266, o17x4992,
   o17x1315, o17x4917, o17x1397, o17x4931, o17x4925] q17x7f4_part_0210 q17x7f4_part_0215
    q17x7f4_part_0220 q17x7f4_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0227 : Tree := (.split [o17x1288, o17x4807, o17x4720,
    o17x4921, o17x1003, o17x4749, o17x4938, o17x4750,
   o17x4939, o17x4726, o17x4996, o17x1176, o17x1491, o17x1427, o17x5045, o17x4988, o17x1495,
   o17x4940, o17x4761, o17x1280, o17x1497, o17x4916, o17x1498, o17x5035, o17x5046, o17x1499,
   o17x4784, o17x1304, o17x1501, o17x1270, o17x5013, o17x1107, o17x1332, o17x4898, o17x1271]
    q17x7f4_part_0167 q17x7f4_part_0188 q17x7f4_part_0205 q17x7f4_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x7f4_part_0228 : Tree := (.split [] q17x7f4_part_0056 q17x7f4_part_0137
    q17x7f4_part_0150 q17x7f4_part_0227)

/-- Generated certificate tree. -/
noncomputable def q17x7f4 : Tree := q17x7f4_part_0228
theorem okq17x7f4 : (covered 17 dirs17 (3, 3, 5) (0, 0, 1) (1, 1, 0) q17x7f4 |||
  (sunMask% [
      "1z144/402z13/8z118/98000018001z50/21z94/2z34/4z72/8z27/1000000000410000002z15/",
      "24021018000000008z12/8z76/4z56/20000000100000012z193/8z13/42028000012z17/8z95/",
      "1z57/800004z72/2z46/2z15/4z285/102z20/2z91/200004z54/220004z86/8220000044z13/2",
      "z35/81z245/8z574/8z88/8z61/2088z73/4z39/4z35/10c0000008z235/2z14/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
