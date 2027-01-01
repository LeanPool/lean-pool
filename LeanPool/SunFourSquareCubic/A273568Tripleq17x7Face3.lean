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


/-- Subdivision tree `q17x7f3` for the tripleq17x7face3 case. -/
noncomputable def q17x7f3_part_0000 : Tree := (.leaf [o17x785, o17x4682])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0001 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0002 : Tree := (.leaf [o17x4682])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0004 : Tree := (.split [o17x4995, o17x889, o17x4762]
    q17x7f3_part_0000 q17x7f3_part_0001 q17x7f3_part_0002 q17x7f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0007 : Tree := (.leaf [o17x4869,o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0009 : Tree := (.split [o17x740,o17x889,o17x4762]
    q17x7f3_part_0005 q17x7f3_part_0006 q17x7f3_part_0007 q17x7f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0010 : Tree := (.leaf [o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0011 : Tree := (.leaf [o17x4869,o17x4832,o17x4734])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0012 : Tree := (.leaf [o17x4869,o17x4832,o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0013 : Tree := (.leaf [o17x1460])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0014 : Tree := (.split [o17x4764,o17x889] q17x7f3_part_0010
    q17x7f3_part_0011 q17x7f3_part_0012 q17x7f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0015 : Tree := (.leaf [o17x1460])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0016 : Tree := (.leaf [o17x889,o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0017 : Tree := (.leaf [o17x1173,o17x1460,o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0018 : Tree := (.leaf [o17x1173,o17x1460])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0019 : Tree := (.split [o17x4764] q17x7f3_part_0015
    q17x7f3_part_0016 q17x7f3_part_0017 q17x7f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0020 : Tree := (.split [o17x899, o17x4737, o17x838, o17x4758,
    o17x4727, o17x853,
    o17x983, o17x788, o17x990, o17x4760, o17x991, o17x4669, o17x4994, o17x4676, o17x4742,
    o17x4763, o17x4743] q17x7f3_part_0004 q17x7f3_part_0009 q17x7f3_part_0014 q17x7f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0023 : Tree := (.leaf [o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0024 : Tree := (.leaf [o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0025 : Tree := (.split [o17x4737, o17x740, o17x983]
    q17x7f3_part_0021 q17x7f3_part_0022 q17x7f3_part_0023 q17x7f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0026 : Tree := (.leaf [o17x1196])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0027 : Tree := (.leaf [o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0028 : Tree := (.leaf [o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0029 : Tree := (.leaf [o17x4832])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0030 : Tree := (.split [o17x740,o17x983,o17x859,o17x4997]
    q17x7f3_part_0026 q17x7f3_part_0027 q17x7f3_part_0028 q17x7f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0031 : Tree := (.leaf [o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0032 : Tree := (.leaf [o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0033 : Tree := (.leaf [o17x1426])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0034 : Tree := (.leaf [o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0035 : Tree := (.split [o17x740,o17x4832,o17x4997,o17x4998]
    q17x7f3_part_0031 q17x7f3_part_0032 q17x7f3_part_0033 q17x7f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0036 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0037 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0038 : Tree := (.leaf [o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0040 : Tree := (.split [o17x4737,o17x4832,o17x983]
    q17x7f3_part_0036 q17x7f3_part_0037 q17x7f3_part_0038 q17x7f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0041 : Tree := (.split [o17x4764, o17x919, o17x4869, o17x853,
    o17x4937, o17x990, o17x4749, o17x1297, o17x851,
   o17x1199, o17x4760, o17x4734, o17x4996, o17x1517, o17x758, o17x4676, o17x912, o17x889,
   o17x872, o17x1439] q17x7f3_part_0025 q17x7f3_part_0030 q17x7f3_part_0035 q17x7f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0042 : Tree := (.leaf [o17x983, o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0043 : Tree := (.leaf [o17x4734,o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0045 : Tree := (.leaf [o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0046 : Tree := (.split [o17x4737, o17x4727, o17x758]
    q17x7f3_part_0042 q17x7f3_part_0043 q17x7f3_part_0044 q17x7f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0047 : Tree := (.leaf [o17x4737,o17x4749,o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0048 : Tree := (.leaf [o17x740,o17x4996,o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0049 : Tree := (.leaf [o17x4737,o17x4847])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0050 : Tree := (.leaf [o17x4737,o17x4727])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0051 : Tree := (.split [o17x4997,o17x758] q17x7f3_part_0047
    q17x7f3_part_0048 q17x7f3_part_0049 q17x7f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0053 : Tree := (.leaf [o17x4997])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0054 : Tree := (.leaf [o17x4913,o17x1149])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0056 : Tree := (.split [o17x4737,o17x4847,o17x4727]
    q17x7f3_part_0052 q17x7f3_part_0053 q17x7f3_part_0054 q17x7f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0057 : Tree := (.leaf [o17x4999])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0059 : Tree := (.leaf [o17x4847,o17x4999])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0060 : Tree := (.leaf [o17x4999])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0061 : Tree := (.split [o17x4737,o17x4727,o17x758]
    q17x7f3_part_0057 q17x7f3_part_0058 q17x7f3_part_0059 q17x7f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0062 : Tree := (.split [o17x4764, o17x899, o17x4869,
    o17x4832, o17x4942, o17x4937, o17x990, o17x816, o17x4751,
   o17x1297, o17x1199, o17x4927, o17x4760, o17x4994, o17x1426, o17x912, o17x889, o17x4998,
   o17x1439] q17x7f3_part_0046 q17x7f3_part_0051 q17x7f3_part_0056 q17x7f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0064 : Tree := (.leaf [o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0065 : Tree := (.leaf [o17x5000])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0066 : Tree := (.leaf [o17x5000])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0067 : Tree := (.split [o17x983, o17x1173, o17x990, o17x872]
    q17x7f3_part_0063 q17x7f3_part_0064 q17x7f3_part_0065 q17x7f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0068 : Tree := (.leaf [o17x983,o17x1173])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0069 : Tree := (.leaf [o17x983,o17x4998])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0070 : Tree := (.leaf [o17x1173])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0071 : Tree := (.leaf [o17x983,o17x1173])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0072 : Tree := (.split
    [o17x4869,o17x990,o17x912,o17x889,o17x872] q17x7f3_part_0068 q17x7f3_part_0069 q17x7f3_part_0070
    q17x7f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0073 : Tree := (.leaf [o17x990])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0074 : Tree := (.leaf [o17x990])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0076 : Tree := (.leaf [o17x990])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0077 : Tree := (.split [o17x4869,o17x1173,o17x5000]
    q17x7f3_part_0073 q17x7f3_part_0074 q17x7f3_part_0075 q17x7f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0078 : Tree := (.leaf [o17x780])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0079 : Tree := (.leaf [o17x4869,o17x872])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0080 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0081 : Tree := (.leaf [o17x5001])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0082 : Tree := (.split [o17x1173,o17x990,o17x5000]
    q17x7f3_part_0078 q17x7f3_part_0079 q17x7f3_part_0080 q17x7f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0083 : Tree := (.split [o17x4764, o17x899, o17x4737,
    o17x4727, o17x853, o17x4942, o17x4999, o17x4760, o17x991,
   o17x4870, o17x758, o17x4994, o17x1460] q17x7f3_part_0067 q17x7f3_part_0072 q17x7f3_part_0077
    q17x7f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0084 : Tree := (.split [o17x900, o17x4748, o17x4757, o17x784,
    o17x4989, o17x855, o17x1029,
    o17x1030, o17x4759, o17x1003, o17x985, o17x1021, o17x1473, o17x4990, o17x4766, o17x1037,
    o17x1019, o17x4783, o17x1139, o17x4923, o17x1007, o17x4991, o17x4709, o17x4741, o17x4769,
    o17x1495, o17x4940, o17x1400, o17x1402, o17x4992, o17x4770, o17x4932, o17x4784, o17x831,
    o17x1027, o17x4993] q17x7f3_part_0020 q17x7f3_part_0041 q17x7f3_part_0062 q17x7f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0085 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0086 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0087 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0088 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0089 : Tree := (.split [o17x900, o17x740, o17x4729, o17x4832,
    o17x855, o17x4942, o17x4759,
   o17x4937, o17x4760, o17x4734, o17x1007, o17x4741, o17x4769, o17x889, o17x872, o17x4682]
    q17x7f3_part_0085 q17x7f3_part_0086 q17x7f3_part_0087 q17x7f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0090 : Tree := (.leaf [o17x962,o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0091 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0092 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0093 : Tree := (.leaf [o17x812,o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0094 : Tree := (.leaf [o17x900,o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0095 : Tree := (.split [o17x941, o17x740, o17x1275, o17x1276,
    o17x4847, o17x4884, o17x4832, o17x4913, o17x4778,
   o17x5007, o17x4937, o17x4972, o17x4920, o17x1440, o17x798, o17x5008, o17x1413, o17x5009,
   o17x1410, o17x4933] q17x7f3_part_0091 q17x7f3_part_0092 q17x7f3_part_0093 q17x7f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0096 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0097 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0098 : Tree := (.leaf [o17x1174])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0099 : Tree := (.leaf [o17x4751])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0100 : Tree := (.split [o17x740, o17x4847, o17x4734]
    q17x7f3_part_0096 q17x7f3_part_0097 q17x7f3_part_0098 q17x7f3_part_0099)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0101 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0102 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0103 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0104 : Tree := (.leaf [o17x4913])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0105 : Tree := (.split [o17x812,o17x740,o17x4734]
    q17x7f3_part_0101 q17x7f3_part_0102 q17x7f3_part_0103 q17x7f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0106 : Tree := (.leaf [o17x740,o17x4734])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0107 : Tree := (.leaf [o17x941,o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0108 : Tree := (.leaf [o17x1109,o17x740])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0109 : Tree := (.leaf [o17x1109,o17x1124,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0110 : Tree := (.split [o17x4847,o17x4913,o17x1174,o17x1532]
    q17x7f3_part_0106 q17x7f3_part_0107 q17x7f3_part_0108 q17x7f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0111 : Tree := (.leaf [o17x4737])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0112 : Tree := (.leaf [o17x4913,o17x4734,o17x1532])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0113 : Tree := (.leaf [o17x4737,o17x4913,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0114 : Tree := (.leaf [o17x4737,o17x4913,o17x4933])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0115 : Tree := (.split [o17x784,o17x4847,o17x1174]
    q17x7f3_part_0111 q17x7f3_part_0112 q17x7f3_part_0113 q17x7f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0116 : Tree := (.split [o17x900, o17x4884, o17x4832, o17x855,
    o17x4942, o17x4759, o17x4937, o17x5010, o17x1440,
   o17x4883, o17x4769, o17x1410, o17x1411, o17x4875, o17x1431, o17x889, o17x4998] q17x7f3_part_0100
    q17x7f3_part_0105 q17x7f3_part_0110 q17x7f3_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0117 : Tree := (.split [o17x4764, o17x899, o17x4869,
    o17x4989, o17x4871, o17x923, o17x990, o17x1021, o17x1004,
   o17x818, o17x5002, o17x4865, o17x1199, o17x4997, o17x1019, o17x4723, o17x5003, o17x1417,
   o17x5004, o17x4774, o17x5005, o17x912, o17x1421, o17x1422, o17x1439, o17x982, o17x892,
   o17x5006] q17x7f3_part_0089 q17x7f3_part_0090 q17x7f3_part_0095 q17x7f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0118 : Tree := (.leaf [o17x4764, o17x4737, o17x1124,
    o17x1019])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0119 : Tree := (.leaf [o17x4737,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0120 : Tree := (.leaf [o17x1041,o17x4841])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0121 : Tree := (.leaf [o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0122 : Tree := (.leaf [o17x4737,o17x1124])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0123 : Tree := (.split [o17x4764,o17x1019,o17x1532]
    q17x7f3_part_0119 q17x7f3_part_0120 q17x7f3_part_0121 q17x7f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0124 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0125 : Tree := (.leaf [o17x4764,o17x4791])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0126 : Tree := (.leaf [o17x4791,o17x1050,o17x4872,o17x5008])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0127 : Tree := (.leaf [o17x4764,o17x1152])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0128 : Tree := (.split
    [o17x1041,o17x1291,o17x4841,o17x902,o17x1260,o17x1204] q17x7f3_part_0124 q17x7f3_part_0125
    q17x7f3_part_0126 q17x7f3_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0129 : Tree := (.leaf [o17x4727])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0131 : Tree := (.leaf [o17x1152])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0132 : Tree := (.leaf [o17x4727])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0133 : Tree := (.split [o17x4764,o17x4737,o17x1124]
    q17x7f3_part_0129 q17x7f3_part_0130 q17x7f3_part_0131 q17x7f3_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0134 : Tree := (.split [o17x900, o17x899, o17x4869, o17x4884,
    o17x855, o17x1149, o17x4765, o17x4942,
   o17x4759, o17x4937, o17x1096, o17x990, o17x5010, o17x1473, o17x1199, o17x5009, o17x5004,
   o17x4940, o17x4763] q17x7f3_part_0118 q17x7f3_part_0123 q17x7f3_part_0128 q17x7f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0135 : Tree := (.leaf [o17x4717, o17x838, o17x4869,
   o17x5010, o17x1019])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0136 : Tree := (.leaf
    [o17x4717,o17x1133,o17x838,o17x4791,o17x859,o17x1199])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0137 : Tree := (.leaf [o17x1019])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0138 : Tree := (.leaf [o17x1019])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0141 : Tree := (.split
    [o17x900,o17x1187,o17x1133,o17x4791,o17x5015] q17x7f3_part_0137 q17x7f3_part_0138
    q17x7f3_part_0139 q17x7f3_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0142 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0143 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0144 : Tree := (.leaf [o17x1133,o17x4869,o17x5015])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0145 : Tree := (.leaf [o17x4869,o17x1050])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0146 : Tree := (.split
    [o17x900,o17x4791,o17x4872,o17x1260,o17x4877] q17x7f3_part_0142 q17x7f3_part_0143
    q17x7f3_part_0144 q17x7f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0147 : Tree := (.split [o17x899, o17x1041, o17x1275,
    o17x4884, o17x4778, o17x4881, o17x4937, o17x4972,
   o17x4841, o17x1096, o17x1473, o17x5008, o17x4767, o17x1129, o17x4903, o17x5009, o17x5004,
   o17x4940, o17x904, o17x1204, o17x5005, o17x5014, o17x982] q17x7f3_part_0135 q17x7f3_part_0136
    q17x7f3_part_0141 q17x7f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0152 : Tree := (.split [o17x919, o17x4869, o17x4778,
    o17x4966] q17x7f3_part_0148 q17x7f3_part_0149 q17x7f3_part_0150 q17x7f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0155 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0156 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0157 : Tree := (.split [o17x1187,o17x919,o17x5008]
    q17x7f3_part_0153 q17x7f3_part_0154 q17x7f3_part_0155 q17x7f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0158 : Tree := (.leaf [o17x4869])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0159 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0160 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0161 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0162 : Tree := (.split [o17x1187,o17x4966,o17x4879]
    q17x7f3_part_0158 q17x7f3_part_0159 q17x7f3_part_0160 q17x7f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0163 : Tree := (.leaf [o17x4966,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0164 : Tree := (.leaf [o17x4778,o17x4966,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0165 : Tree := (.leaf [o17x4778,o17x4966,o17x1225])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0166 : Tree := (.leaf [o17x4878,o17x1051])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0167 : Tree := (.split [o17x919,o17x4869] q17x7f3_part_0163
    q17x7f3_part_0164 q17x7f3_part_0165 q17x7f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0168 : Tree := (.split [o17x900, o17x4785, o17x1133,
    o17x1041, o17x4884, o17x1143, o17x1149, o17x4791,
   o17x1173, o17x4841, o17x1096, o17x902, o17x1050, o17x1241, o17x4767, o17x4838, o17x4877]
    q17x7f3_part_0152 q17x7f3_part_0157 q17x7f3_part_0162 q17x7f3_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0169 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0170 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0171 : Tree := (.leaf [o17x4851])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0172 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0173 : Tree := (.split [o17x919, o17x855, o17x4942,
   o17x1051] q17x7f3_part_0169 q17x7f3_part_0170 q17x7f3_part_0171 q17x7f3_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0174 : Tree := (.leaf [o17x4942,o17x1051,o17x4940])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0175 : Tree := (.leaf [o17x4940,o17x904])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0176 : Tree := (.leaf [o17x4789,o17x1051])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0177 : Tree := (.leaf [o17x4789,o17x1051])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0178 : Tree := (.split [o17x919,o17x855,o17x902]
    q17x7f3_part_0174 q17x7f3_part_0175 q17x7f3_part_0176 q17x7f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0183 : Tree := (.split
    [o17x919,o17x4789,o17x1473,o17x1051,o17x4903] q17x7f3_part_0179 q17x7f3_part_0180
    q17x7f3_part_0181 q17x7f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0184 : Tree := (.leaf [o17x4727,o17x1473])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0185 : Tree := (.leaf [o17x919,o17x855])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0186 : Tree := (.leaf [o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0187 : Tree := (.leaf [o17x4727,o17x4815])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0188 : Tree := (.split [o17x4804,o17x4907,o17x1051,o17x1160]
    q17x7f3_part_0184 q17x7f3_part_0185 q17x7f3_part_0186 q17x7f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0189 : Tree := (.split [o17x900, o17x4785, o17x1041,
    o17x4869, o17x4884, o17x1124, o17x1149, o17x1291,
   o17x4759, o17x1173, o17x4841, o17x1141, o17x1096, o17x1152, o17x4848, o17x1050, o17x1260,
   o17x4838, o17x1156, o17x1436, o17x4856, o17x5016] q17x7f3_part_0173 q17x7f3_part_0178
    q17x7f3_part_0183 q17x7f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0190 : Tree := (.split [o17x1109, o17x4748, o17x1276,
    o17x4847, o17x4832, o17x4913, o17x5001, o17x4871,
   o17x4920, o17x4901, o17x1127, o17x4882, o17x4902, o17x4990, o17x4766, o17x1413, o17x1146,
   o17x1174, o17x1426, o17x4885, o17x1427, o17x4930, o17x1430, o17x1266, o17x1203, o17x4875,
   o17x4854, o17x5011, o17x889, o17x4933, o17x5012, o17x1028, o17x1121, o17x5013, o17x1433]
    q17x7f3_part_0134 q17x7f3_part_0147 q17x7f3_part_0168 q17x7f3_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0191 : Tree := (.leaf [o17x990, o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0192 : Tree := (.leaf [o17x990,o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0195 : Tree := (.split [o17x4758, o17x984, o17x985]
    q17x7f3_part_0191 q17x7f3_part_0192 q17x7f3_part_0193 q17x7f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0196 : Tree := (.leaf [o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0197 : Tree := (.leaf [o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0198 : Tree := (.leaf [o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0200 : Tree := (.split [o17x4884,o17x855,o17x984]
    q17x7f3_part_0196 q17x7f3_part_0197 q17x7f3_part_0198 q17x7f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0201 : Tree := (.leaf [o17x855])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0202 : Tree := (.leaf [o17x855])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0203 : Tree := (.leaf [o17x855])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0204 : Tree := (.leaf [o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0205 : Tree := (.split
    [o17x1109,o17x4884,o17x4908,o17x5021,o17x4859] q17x7f3_part_0201 q17x7f3_part_0202
    q17x7f3_part_0203 q17x7f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0206 : Tree := (.leaf [o17x1004])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0208 : Tree := (.leaf [o17x1109,o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0209 : Tree := (.leaf [o17x1109,o17x4931])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0210 : Tree := (.split [o17x4884,o17x4986,o17x5022]
    q17x7f3_part_0206 q17x7f3_part_0207 q17x7f3_part_0208 q17x7f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0211 : Tree := (.split [o17x4764, o17x899, o17x4737,
   o17x4989, o17x4942, o17x4999, o17x4938, o17x1021, o17x1473, o17x4741, o17x5020, o17x4932]
    q17x7f3_part_0195 q17x7f3_part_0200 q17x7f3_part_0205 q17x7f3_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0212 : Tree := (.leaf [o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0213 : Tree := (.leaf [o17x990,o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0214 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0215 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0216 : Tree := (.split [o17x4999, o17x816] q17x7f3_part_0212
    q17x7f3_part_0213 q17x7f3_part_0214 q17x7f3_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0218 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0219 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0220 : Tree := (.leaf [o17x1109])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0221 : Tree := (.split
    [o17x4913,o17x4871,o17x990,o17x5023,o17x4769] q17x7f3_part_0217 q17x7f3_part_0218
    q17x7f3_part_0219 q17x7f3_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0222 : Tree := (.leaf [o17x1109,o17x4913,o17x1149,o17x4871])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0223 : Tree := (.leaf [o17x1109,o17x4913,o17x4999,o17x4859])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0224 : Tree := (.split [o17x4764, o17x899, o17x4737,
    o17x4989, o17x4884, o17x4908, o17x855, o17x4942, o17x1473,
   o17x5021, o17x4741, o17x4932] q17x7f3_part_0216 q17x7f3_part_0221 q17x7f3_part_0222
    q17x7f3_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0225 : Tree := (.leaf [o17x4938])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0226 : Tree := (.leaf [o17x855])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0227 : Tree := (.leaf [o17x1065])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0228 : Tree := (.leaf [o17x4938])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0229 : Tree := (.split [o17x4764, o17x4737, o17x1473]
    q17x7f3_part_0225 q17x7f3_part_0226 q17x7f3_part_0227 q17x7f3_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0230 : Tree := (.leaf [o17x4764,o17x4737,o17x4871,o17x1473])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0231 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0232 : Tree := (.leaf [o17x4764])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0233 : Tree := (.leaf [o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0234 : Tree := (.leaf [o17x1160])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0235 : Tree := (.split [o17x4737, o17x4748, o17x4804,
    o17x4871, o17x1141, o17x1096, o17x4848, o17x4914,
   o17x1293, o17x4815, o17x1159, o17x4854, o17x4856] q17x7f3_part_0231 q17x7f3_part_0232
    q17x7f3_part_0233 q17x7f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0236 : Tree := (.leaf [o17x4764,o17x4737,o17x4815,o17x1065])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0237 : Tree := (.split [o17x1109, o17x4785, o17x4847,
    o17x4884, o17x4832, o17x4913, o17x1149, o17x4881,
   o17x4937, o17x4841, o17x4999, o17x1127, o17x4902, o17x1199, o17x1174, o17x1260, o17x4838,
   o17x1442, o17x4932, o17x4919, o17x4933] q17x7f3_part_0229 q17x7f3_part_0230 q17x7f3_part_0235
    q17x7f3_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0238 : Tree := (.leaf [o17x4989,
   o17x5022, o17x4931])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0239 : Tree := (.leaf [o17x4989,o17x4908,o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0240 : Tree := (.leaf [o17x4989,o17x4832,o17x4908])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0241 : Tree := (.leaf [o17x4908,o17x5022])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0242 : Tree := (.split [o17x4741] q17x7f3_part_0238
    q17x7f3_part_0239 q17x7f3_part_0240 q17x7f3_part_0241)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0244 : Tree := (.leaf [o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0245 : Tree := (.leaf [o17x1149])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0246 : Tree := (.leaf [o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0247 : Tree := (.split [o17x4989,o17x4832,o17x4908,o17x4933]
    q17x7f3_part_0243 q17x7f3_part_0244 q17x7f3_part_0245 q17x7f3_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0248 : Tree := (.leaf
    [o17x4832,o17x4908,o17x4881,o17x1127,o17x1200])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0250 : Tree := (.leaf [o17x4881])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0251 : Tree := (.leaf [o17x4881,o17x1127])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0252 : Tree := (.leaf [o17x4881,o17x1156])
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0253 : Tree := (.split [o17x4832,o17x1200,o17x5024]
    q17x7f3_part_0249 q17x7f3_part_0250 q17x7f3_part_0251 q17x7f3_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0254 : Tree := (.split [o17x4764, o17x1109, o17x4737,
    o17x4785, o17x4884, o17x4913, o17x4942, o17x4999,
   o17x4938, o17x1260, o17x4815, o17x4917, o17x4932] q17x7f3_part_0242 q17x7f3_part_0247
    q17x7f3_part_0248 q17x7f3_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0255 : Tree := (.split [o17x900, o17x4869, o17x4727,
    o17x1124, o17x1291, o17x1030, o17x1172, o17x1173,
   o17x1099, o17x1297, o17x4927, o17x4760, o17x991, o17x4870, o17x5017, o17x4994, o17x4923,
   o17x5018, o17x1205, o17x5000, o17x1467, o17x1497, o17x1220, o17x1430, o17x1436, o17x1266,
   o17x4770, o17x1410, o17x5019, o17x1439, o17x4993] q17x7f3_part_0211 q17x7f3_part_0224
    q17x7f3_part_0237 q17x7f3_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x7f3_part_0256 : Tree := (.split [] q17x7f3_part_0084 q17x7f3_part_0117
    q17x7f3_part_0190 q17x7f3_part_0255)

/-- Generated certificate tree. -/
noncomputable def q17x7f3 : Tree := q17x7f3_part_0256
theorem okq17x7f3 : (covered 17 dirs17 (3, 3, 5) (0, -1, 0) (1, 0, 1) q17x7f3 |||
  (sunMask% [
      "1z97/1z241/2108z16/20000020002z181/4z39/4z60/10000012004000012z17/240214580000",
      "000080009000000408z82/800000000020004000004z45/1z70/4z23/88z12/1z99/4202800001",
      "2000004z700/4z1603/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
