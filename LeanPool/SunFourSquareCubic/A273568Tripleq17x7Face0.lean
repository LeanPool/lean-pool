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


/-- Subdivision tree `q17x7f0` for the tripleq17x7face0 case. -/
noncomputable def q17x7f0Part0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0002 : Tree := (.leaf
    [o17x829,o17x4702,o17x925,o17x4703,o17x908])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0004 : Tree := (.leaf [o17x1085,o17x829,o17x4702,o17x1378])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0005 : Tree := (.split
    [o17x4698,o17x812,o17x814,o17x4699,o17x833,o17x4700,o17x4701] q17x7f0Part0001
    q17x7f0Part0002 q17x7f0Part0003 q17x7f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0007 : Tree := (.leaf [o17x1137])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0008 : Tree := (.leaf [o17x983,o17x4699])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0009 : Tree := (.leaf [o17x812,o17x4707,o17x827])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0010 : Tree := (.leaf [o17x983,o17x827])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0011 : Tree := (.split [o17x814, o17x4704, o17x1085,
    o17x4705, o17x4702, o17x1378, o17x4706, o17x1452,
   o17x4700] q17x7f0Part0007 q17x7f0Part0008 q17x7f0Part0009 q17x7f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0012 : Tree := (.split [o17x780, o17x781, o17x4686, o17x4687,
    o17x784, o17x785, o17x787, o17x788, o17x4688, o17x792,
    o17x793, o17x794, o17x796, o17x959, o17x4689, o17x798, o17x801, o17x1101, o17x4690, o17x804,
    o17x4691, o17x805, o17x1445, o17x938, o17x807, o17x4692, o17x4693, o17x4694, o17x1485,
    o17x1309, o17x825, o17x1332, o17x4695, o17x4696] q17x7f0Part0000 q17x7f0Part0005
    q17x7f0Part0006 q17x7f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0013 : Tree := (.leaf [o17x4715, o17x4716,
   o17x925, o17x4701])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0014 : Tree := (.leaf
    [o17x4715,o17x4717,o17x983,o17x4716,o17x925,o17x4706])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0015 : Tree := (.leaf [o17x4715,o17x4716,o17x925])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0016 : Tree := (.leaf [o17x793,o17x4706,o17x4701])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0017 : Tree := (.split [o17x785, o17x788, o17x792, o17x829,
    o17x833, o17x4690, o17x804,
   o17x4691, o17x805, o17x1445, o17x4714, o17x4703, o17x4692] q17x7f0Part0013 q17x7f0Part0014
    q17x7f0Part0015 q17x7f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0018 : Tree := (.leaf [o17x785, o17x4690])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0019 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0020 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0021 : Tree := (.leaf [o17x785,o17x4690])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0022 : Tree := (.split [o17x4715, o17x4717, o17x983, o17x788,
    o17x829, o17x4716, o17x4718, o17x1445, o17x4714,
   o17x925, o17x4706] q17x7f0Part0018 q17x7f0Part0019 q17x7f0Part0020 q17x7f0Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0023 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0024 : Tree := (.leaf [o17x983,o17x908])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0025 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0026 : Tree := (.leaf [o17x983,o17x4714])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0027 : Tree := (.split [o17x4715, o17x4717, o17x785, o17x829,
    o17x4716, o17x4718, o17x4690, o17x804, o17x4691,
   o17x925, o17x868] q17x7f0Part0023 q17x7f0Part0024 q17x7f0Part0025 q17x7f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0028 : Tree := (.leaf [o17x4719, o17x829, o17x4720, o17x804,
    o17x805, o17x4703])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0029 : Tree := (.leaf
    [o17x4717,o17x833,o17x835,o17x1467,o17x868,o17x872,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0030 : Tree := (.leaf
    [o17x4715,o17x4717,o17x829,o17x4718,o17x804])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0031 : Tree := (.leaf
    [o17x4719,o17x4720,o17x835,o17x1467,o17x994,o17x868,o17x872,o17x4722])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0032 : Tree := (.split [o17x785, o17x983, o17x788, o17x4690,
    o17x1445, o17x4714, o17x4706, o17x4692, o17x4701] q17x7f0Part0028 q17x7f0Part0029
    q17x7f0Part0030 q17x7f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0033 : Tree := (.split [o17x4698, o17x812, o17x784, o17x787,
    o17x4688, o17x4699, o17x796, o17x958, o17x4708,
   o17x4702, o17x818, o17x801, o17x846, o17x4709, o17x4710, o17x1026, o17x4711, o17x4712,
   o17x4713, o17x876] q17x7f0Part0017 q17x7f0Part0022 q17x7f0Part0027 q17x7f0Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0034 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0035 : Tree := (.leaf [o17x4704, o17x4727,
   o17x1378, o17x1452, o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0036 : Tree := (.leaf [o17x4727,o17x4720,o17x1467,o17x4728])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0037 : Tree := (.leaf [o17x812,o17x1378,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0038 : Tree := (.leaf
    [o17x4704,o17x4727,o17x4720,o17x1378,o17x1467])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0039 : Tree := (.split [o17x814, o17x4686, o17x784, o17x983,
    o17x4719, o17x792, o17x793, o17x801, o17x1101,
   o17x4726, o17x805, o17x4706, o17x807, o17x4695, o17x4722] q17x7f0Part0035 q17x7f0Part0036
    q17x7f0Part0037 q17x7f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0040 : Tree := (.leaf [o17x814, o17x983, o17x793, o17x846,
   o17x807])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0041 : Tree := (.leaf [o17x983,o17x846])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0042 : Tree := (.leaf
    [o17x983,o17x792,o17x793,o17x846,o17x807])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0043 : Tree := (.leaf [o17x899,o17x983,o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0044 : Tree := (.split [o17x812, o17x4729, o17x4719,
    o17x4720, o17x801, o17x805, o17x4709, o17x4706, o17x1467,
   o17x994, o17x4711, o17x868, o17x872, o17x4722] q17x7f0Part0040 q17x7f0Part0041
    q17x7f0Part0042 q17x7f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0045 : Tree := (.leaf [o17x814, o17x833, o17x4691, o17x4706,
    o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0046 : Tree := (.leaf
    [o17x829,o17x4720,o17x833,o17x4706,o17x4703,o17x994])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0047 : Tree := (.leaf
    [o17x829,o17x833,o17x4691,o17x4703,o17x1332])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0048 : Tree := (.leaf
    [o17x814,o17x983,o17x4720,o17x4706,o17x1467,o17x4722])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0049 : Tree := (.split [o17x812, o17x784, o17x792, o17x793,
    o17x801, o17x4726, o17x846, o17x805, o17x807,
   o17x4711] q17x7f0Part0045 q17x7f0Part0046 q17x7f0Part0047 q17x7f0Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0050 : Tree := (.leaf [o17x899,
   o17x4686])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0051 : Tree := (.leaf [o17x899,o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0052 : Tree := (.leaf [o17x812,o17x807])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0053 : Tree := (.leaf [o17x899,o17x4686])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0054 : Tree := (.split [o17x814, o17x4729, o17x4727, o17x853,
    o17x983, o17x792, o17x793, o17x4720, o17x991,
   o17x4726, o17x4706, o17x1467, o17x4730, o17x868, o17x4728, o17x4722] q17x7f0Part0050
    q17x7f0Part0051 q17x7f0Part0052 q17x7f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0055 : Tree := (.split [o17x4698, o17x780, o17x4687, o17x785,
    o17x787, o17x788, o17x4688, o17x794, o17x4699,
   o17x796, o17x4708, o17x4702, o17x818, o17x4723, o17x4690, o17x1445, o17x4714, o17x1395,
   o17x993, o17x4692, o17x1026, o17x1485, o17x4701, o17x825, o17x1273, o17x4724, o17x4725]
    q17x7f0Part0039 q17x7f0Part0044 q17x7f0Part0049 q17x7f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0056 : Tree := (.split [o17x4665, o17x4666, o17x741,
    o17x4667, o17x4668, o17x746, o17x752, o17x754,
    o17x4669, o17x4670, o17x755, o17x759, o17x4671, o17x4672, o17x761, o17x4673, o17x4674,
    o17x4675, o17x4676, o17x4677, o17x4678, o17x4679, o17x4680, o17x769, o17x770, o17x772,
    o17x773, o17x774, o17x4681, o17x4682, o17x4683, o17x775, o17x4684, o17x4685] q17x7f0Part0012
    q17x7f0Part0033 q17x7f0Part0034 q17x7f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0057 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0058 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0059 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0060 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0061 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0062 : Tree := (.split [o17x4715, o17x4665, o17x812,
    o17x4731, o17x4732, o17x923, o17x829, o17x4733, o17x4702,
   o17x4716, o17x801, o17x4718, o17x4734, o17x4691, o17x925, o17x4673, o17x927, o17x4703,
   o17x4710, o17x4735, o17x876, o17x4736] q17x7f0Part0058 q17x7f0Part0059 q17x7f0Part0060
    q17x7f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0063 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0065 : Tree := (.leaf [o17x793])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0067 : Tree := (.split [o17x810, o17x899, o17x4756,
   o17x4757, o17x4758, o17x4727, o17x4688, o17x4690, o17x774] q17x7f0Part0063 q17x7f0Part0064
    q17x7f0Part0065 q17x7f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0068 : Tree := (.leaf [o17x899, o17x1019])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0069 : Tree := (.leaf
    [o17x1473,o17x1019,o17x4734,o17x4763,o17x1501])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0070 : Tree := (.leaf
    [o17x1473,o17x1016,o17x4763,o17x1485,o17x1273])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0071 : Tree := (.leaf [o17x899,o17x4727,o17x4763])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0072 : Tree := (.split [o17x4698, o17x4757, o17x4758,
    o17x4759, o17x1003, o17x4760, o17x4761, o17x770, o17x773,
   o17x4762, o17x1028] q17x7f0Part0068 q17x7f0Part0069 q17x7f0Part0070 q17x7f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0073 : Tree := (.leaf [o17x899, o17x4758, o17x794, o17x4690])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0074 : Tree := (.leaf [o17x4757,o17x4758,o17x4760,o17x4690])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0075 : Tree := (.leaf [o17x4687,o17x4719,o17x4690,o17x846])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0076 : Tree := (.leaf [o17x899,o17x4757,o17x4758])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0077 : Tree := (.split [o17x4698, o17x4756, o17x4688,
    o17x835, o17x1016, o17x4711, o17x1485, o17x770, o17x825,
   o17x773, o17x774, o17x1273] q17x7f0Part0073 q17x7f0Part0074 q17x7f0Part0075
    q17x7f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0078 : Tree := (.leaf [o17x4756])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0079 : Tree := (.leaf [o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0080 : Tree := (.leaf [o17x4756,o17x774])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0081 : Tree := (.leaf [o17x4756,o17x1021,o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0082 : Tree := (.split
    [o17x810,o17x899,o17x4757,o17x4687,o17x4758,o17x4727,o17x1003,o17x770] q17x7f0Part0078
    q17x7f0Part0079 q17x7f0Part0080 q17x7f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0083 : Tree := (.split [o17x4748, o17x4729,
   o17x785, o17x787, o17x853, o17x741, o17x788, o17x4667, o17x4720, o17x796, o17x746, o17x990,
   o17x4749, o17x958, o17x4702, o17x4750, o17x4751, o17x752, o17x754, o17x991, o17x4669,
   o17x4670, o17x4671, o17x4676, o17x1467, o17x1468, o17x868, o17x4701, o17x4752, o17x4753,
   o17x4754, o17x4755, o17x4724, o17x4722, o17x4725] q17x7f0Part0067 q17x7f0Part0072
    q17x7f0Part0077 q17x7f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0084 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0085 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0086 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0087 : Tree := (.leaf [o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0088 : Tree := (.leaf [o17x1196])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0089 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0091 : Tree := (.split
    [o17x900,o17x919,o17x1021,o17x4669,o17x4676,o17x4774] q17x7f0Part0087 q17x7f0Part0088
    q17x7f0Part0089 q17x7f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0092 : Tree := (.split [o17x4764, o17x4729, o17x853, o17x855,
    o17x788, o17x4765, o17x4759, o17x858, o17x1003,
   o17x1004, o17x859, o17x4766, o17x4760, o17x4767, o17x1019, o17x4734, o17x1517, o17x4768,
   o17x1007, o17x4769, o17x4770, o17x769, o17x770, o17x1422, o17x4771, o17x1027, o17x4772,
   o17x889, o17x4773, o17x1028, o17x4754, o17x980, o17x873, o17x892, o17x4722, o17x4725]
    q17x7f0Part0084 q17x7f0Part0085 q17x7f0Part0086 q17x7f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0093 : Tree := (.leaf [o17x812, o17x4720,
   o17x4690, o17x4710, o17x4712])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0094 : Tree := (.leaf
    [o17x4717,o17x853,o17x4778,o17x4766,o17x4779,o17x889,o17x4780])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0095 : Tree := (.leaf
    [o17x812,o17x4717,o17x4690,o17x4710,o17x4712,o17x4713,o17x4721])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0096 : Tree := (.leaf
    [o17x853,o17x4778,o17x4720,o17x4766,o17x4781,o17x4779,o17x1485,o17x825,o17x1031])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0097 : Tree := (.split [o17x4665, o17x785, o17x787, o17x741,
    o17x4688, o17x801, o17x4669,
   o17x4670, o17x4671, o17x1467, o17x4701, o17x4722, o17x4725] q17x7f0Part0093 q17x7f0Part0094
    q17x7f0Part0095 q17x7f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0098 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0099 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0100 : Tree := (.leaf [o17x4758, o17x785, o17x787])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0101 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0102 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0103 : Tree := (.leaf
    [o17x4717,o17x4758,o17x785,o17x1019,o17x991,o17x1501])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0104 : Tree := (.split [o17x4757, o17x853, o17x741, o17x4778,
    o17x1034, o17x4759, o17x1035, o17x990, o17x1003,
   o17x4749, o17x1004, o17x4766, o17x4669, o17x4670, o17x1468, o17x4763, o17x889, o17x4782,
   o17x1031, o17x4722, o17x4725] q17x7f0Part0100 q17x7f0Part0101 q17x7f0Part0102
    q17x7f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0105 : Tree := (.split [o17x4698, o17x4748, o17x784, o17x788,
    o17x4667, o17x796, o17x958, o17x4702, o17x752,
   o17x4760, o17x4775, o17x4734, o17x1517, o17x841, o17x4768, o17x835, o17x1016, o17x4676,
   o17x4776, o17x865, o17x4711, o17x4680, o17x868, o17x769, o17x770, o17x773, o17x4754, o17x980,
   o17x4777, o17x4724] q17x7f0Part0097 q17x7f0Part0098 q17x7f0Part0099 q17x7f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0107 : Tree := (.leaf [o17x4763])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0108 : Tree := (.leaf [o17x4763])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0110 : Tree := (.split [o17x785, o17x1021] q17x7f0Part0106
    q17x7f0Part0107 q17x7f0Part0108 q17x7f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0111 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0112 : Tree := (.leaf [o17x769])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0113 : Tree := (.leaf [o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0115 : Tree := (.split [o17x1021,o17x4763,o17x889]
    q17x7f0Part0111 q17x7f0Part0112 q17x7f0Part0113 q17x7f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0116 : Tree := (.leaf [o17x1021])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0117 : Tree := (.leaf [o17x1021,o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0118 : Tree := (.leaf [o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0119 : Tree := (.leaf [o17x1021,o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0120 : Tree := (.split [o17x785,o17x4763] q17x7f0Part0116
    q17x7f0Part0117 q17x7f0Part0118 q17x7f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0121 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0122 : Tree := (.leaf [o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0123 : Tree := (.leaf [o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0125 : Tree := (.split [o17x785,o17x1021,o17x4763]
    q17x7f0Part0121 q17x7f0Part0122 q17x7f0Part0123 q17x7f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0126 : Tree := (.split [o17x899, o17x4748, o17x4757,
    o17x4758, o17x853, o17x788, o17x1029, o17x1030, o17x4759,
   o17x796, o17x746, o17x1035, o17x990, o17x1003, o17x4749, o17x1473, o17x4702, o17x4750,
   o17x4751, o17x859, o17x1037, o17x4760, o17x754, o17x1019, o17x991, o17x4669, o17x4783,
   o17x4676, o17x4769, o17x4770, o17x770, o17x4784, o17x4752, o17x1027, o17x4762, o17x1028,
   o17x1012, o17x4722, o17x4725] q17x7f0Part0110 q17x7f0Part0115 q17x7f0Part0120
    q17x7f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0127 : Tree := (.split [o17x4737, o17x838, o17x740, o17x983,
    o17x984, o17x923, o17x4699, o17x744, o17x747,
   o17x985, o17x816, o17x4708, o17x818, o17x851, o17x964, o17x4738, o17x1445, o17x4714, o17x759,
   o17x4709, o17x987, o17x4706, o17x4739, o17x4740, o17x4741, o17x4742, o17x4743, o17x4744,
   o17x4745, o17x886, o17x872, o17x4682, o17x4746, o17x4747] q17x7f0Part0083 q17x7f0Part0092
    q17x7f0Part0105 q17x7f0Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x7f0Part0128 : Tree := (.split [] q17x7f0Part0056 q17x7f0Part0057
    q17x7f0Part0062 q17x7f0Part0127)

/-- Generated certificate tree. -/
noncomputable def q17x7f0 : Tree := q17x7f0Part0128
theorem okq17x7f0 : (covered 17 dirs17 (3, 3, 5) (1, 0, 0) (0, 1, 1) q17x7f0 |||
  (sunMask% [
      "1z116/2z214/10ez19/7z11/8z14/1008004z18/cz301/142z15/41800000c0000400000008z16",
      "/2090008048z11/1z120/22cz18/1e00000001801z20/488z12/459049z13/c2000001002z10/8",
      "z253/1z12/2008z15/3z18/1z160/38z30/2z26/22z11/3z277/1z87/2z133/587000008000438",
      "00020c03800000000184z17/4400002z15/2z21/9z11/8z243/10010000000002z76/8z131/a0e",
      "000000001070000018z11/208z23/44z14/cz21/2z255/a4c0930000008000000200001z18/180",
      "0000cz12/8z13/8z143/141cz10/c000003z12/41z12/40440110000080000002200000008z21/",
      "4z17/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
