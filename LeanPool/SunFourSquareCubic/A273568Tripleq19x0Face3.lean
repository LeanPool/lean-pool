/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x0f3` for the tripleq19x0face3 case. -/
noncomputable def q19x0f3_part_0000 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0001 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0002 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0003 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0004 : Tree := (.leaf [o19x386,o19x3,o19x95])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0005 : Tree := (.leaf [o19x386,o19x95])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0006 : Tree := (.split [o19x92,o19x45,o19x192]
    q19x0f3_part_0002 q19x0f3_part_0003 q19x0f3_part_0004 q19x0f3_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0007 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0008 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0009 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0010 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0011 : Tree := (.split [o19x92] q19x0f3_part_0007
    q19x0f3_part_0008 q19x0f3_part_0009 q19x0f3_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0012 : Tree := (.split [o19x2, o19x171, o19x69, o19x27,
    o19x394, o19x173, o19x505, o19x108, o19x506, o19x6, o19x329, o19x507, o19x76, o19x130,
    o19x131, o19x146, o19x167, o19x96, o19x233, o19x508, o19x509, o19x510, o19x511, o19x178,
    o19x50, o19x176, o19x512, o19x513, o19x89, o19x126, o19x24, o19x514, o19x515] q19x0f3_part_0000
    q19x0f3_part_0001 q19x0f3_part_0006 q19x0f3_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0013 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0014 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0015 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0016 : Tree := (.leaf [o19x132])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0018 : Tree := (.split
    [o19x172,o19x173,o19x28,o19x517,o19x180,o19x513,o19x518,o19x515,o19x66] q19x0f3_part_0014
    q19x0f3_part_0015 q19x0f3_part_0016 q19x0f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0019 : Tree := (.leaf [o19x506,o19x513])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0020 : Tree := (.leaf [o19x150,o19x132])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0021 : Tree := (.leaf [o19x150,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0022 : Tree := (.leaf [o19x150,o19x328])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0023 : Tree := (.split
    [o19x172,o19x78,o19x362,o19x519,o19x180,o19x518,o19x66] q19x0f3_part_0019 q19x0f3_part_0020
    q19x0f3_part_0021 q19x0f3_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0024 : Tree := (.leaf [o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0025 : Tree := (.leaf [o19x519,o19x66])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0026 : Tree := (.leaf [o19x519,o19x66])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0027 : Tree := (.leaf [o19x386])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0028 : Tree := (.split
    [o19x172,o19x173,o19x328,o19x505,o19x508,o19x513,o19x514,o19x515] q19x0f3_part_0024
    q19x0f3_part_0025 q19x0f3_part_0026 q19x0f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0029 : Tree := (.split [o19x2, o19x171, o19x69, o19x27,
    o19x394, o19x29, o19x92, o19x95, o19x108, o19x6,
   o19x76, o19x130, o19x516, o19x131, o19x146, o19x167, o19x96, o19x98, o19x99, o19x509, o19x45,
   o19x192, o19x178, o19x51, o19x176, o19x126, o19x60] q19x0f3_part_0013 q19x0f3_part_0018
    q19x0f3_part_0023 q19x0f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0030 : Tree := (.leaf [o19x27, o19x130, o19x513])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0031 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0032 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0033 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0034 : Tree := (.split [o19x2, o19x171, o19x394, o19x505,
   o19x528, o19x131, o19x364, o19x233, o19x508, o19x509, o19x510, o19x192, o19x178, o19x529,
   o19x196] q19x0f3_part_0030 q19x0f3_part_0031 q19x0f3_part_0032 q19x0f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0035 : Tree := (.leaf
    [o19x150,o19x2,o19x171,o19x121,o19x530,o19x192])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0036 : Tree := (.leaf [o19x2,o19x192])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0037 : Tree := (.leaf [o19x26,o19x530])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0038 : Tree := (.leaf [o19x26,o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0039 : Tree := (.leaf [o19x26])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0040 : Tree := (.split
    [o19x150,o19x151,o19x121,o19x395,o19x531,o19x287,o19x532,o19x177] q19x0f3_part_0036
    q19x0f3_part_0037 q19x0f3_part_0038 q19x0f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0041 : Tree := (.leaf [o19x192])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0042 : Tree := (.leaf [o19x192])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0045 : Tree := (.split
    [o19x150,o19x171,o19x394,o19x395,o19x505,o19x528,o19x531,o19x168] q19x0f3_part_0041
    q19x0f3_part_0042 q19x0f3_part_0043 q19x0f3_part_0044)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0046 : Tree := (.split [o19x69, o19x172, o19x386, o19x92,
    o19x328, o19x95, o19x108, o19x329, o19x362, o19x520,
   o19x200, o19x521, o19x202, o19x45, o19x84, o19x522, o19x523, o19x524, o19x284, o19x180,
   o19x176, o19x525, o19x526, o19x527, o19x149] q19x0f3_part_0034 q19x0f3_part_0035
    q19x0f3_part_0040 q19x0f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0047 : Tree := (.leaf [o19x27, o19x329, o19x544])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0048 : Tree := (.leaf [o19x69,o19x27,o19x329])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0049 : Tree := (.leaf [o19x329,o19x544])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0050 : Tree := (.leaf [o19x545,o19x338,o19x544])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0051 : Tree := (.split [o19x171, o19x339, o19x6, o19x341,
    o19x131, o19x233, o19x542, o19x509, o19x50, o19x543,
   o19x89, o19x24] q19x0f3_part_0047 q19x0f3_part_0048 q19x0f3_part_0049 q19x0f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0052 : Tree := (.leaf [o19x27, o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0053 : Tree := (.leaf [o19x192,o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0054 : Tree := (.leaf [o19x172,o19x192])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0055 : Tree := (.leaf [o19x542,o19x544])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0056 : Tree := (.split [o19x171, o19x69, o19x95, o19x6,
    o19x329, o19x130, o19x131, o19x233, o19x509, o19x50] q19x0f3_part_0052 q19x0f3_part_0053
    q19x0f3_part_0054 q19x0f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0057 : Tree := (.leaf [o19x341, o19x131, o19x233, o19x509])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0058 : Tree := (.leaf [o19x150,o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0059 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0060 : Tree := (.leaf [o19x150,o19x131])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0061 : Tree := (.split [o19x106, o19x95, o19x6, o19x329,
    o19x363, o19x542, o19x543, o19x546, o19x149, o19x544] q19x0f3_part_0057 q19x0f3_part_0058
    q19x0f3_part_0059 q19x0f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0062 : Tree := (.leaf [o19x6, o19x509, o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0063 : Tree := (.leaf [o19x6,o19x329,o19x509,o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0064 : Tree := (.leaf [o19x95,o19x329,o19x290,o19x149])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0065 : Tree := (.leaf [o19x290,o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0066 : Tree := (.split [o19x106, o19x339, o19x341, o19x545,
    o19x131, o19x363, o19x542, o19x209, o19x543,
   o19x24, o19x544] q19x0f3_part_0062 q19x0f3_part_0063 q19x0f3_part_0064 q19x0f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0067 : Tree := (.split [o19x2, o19x394, o19x386, o19x92,
    o19x328, o19x505, o19x108, o19x528, o19x76, o19x533,
   o19x534, o19x364, o19x508, o19x510, o19x45, o19x535, o19x178, o19x176, o19x168, o19x525,
   o19x513, o19x536, o19x537, o19x538, o19x539, o19x540, o19x529, o19x515, o19x541]
    q19x0f3_part_0051 q19x0f3_part_0056 q19x0f3_part_0061 q19x0f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0068 : Tree := (.split [o19x158, o19x305, o19x325, o19x163,
    o19x487, o19x174, o19x488, o19x489,
    o19x133, o19x147, o19x490, o19x491, o19x492, o19x33, o19x493, o19x135, o19x494, o19x495,
    o19x496, o19x497, o19x498, o19x392, o19x499, o19x179, o19x52, o19x500, o19x501, o19x502,
    o19x169, o19x397, o19x503, o19x504, o19x170, o19x65] q19x0f3_part_0012 q19x0f3_part_0029
    q19x0f3_part_0046 q19x0f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0069 : Tree := (.leaf [o19x26, o19x394, o19x518])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0070 : Tree := (.leaf [o19x26])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0071 : Tree := (.leaf [o19x150,o19x26])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0072 : Tree := (.leaf [o19x150,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0073 : Tree := (.split [o19x2, o19x171, o19x151, o19x305,
    o19x74, o19x32, o19x146, o19x178, o19x51, o19x126] q19x0f3_part_0069 q19x0f3_part_0070
    q19x0f3_part_0071 q19x0f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0074 : Tree := (.leaf [o19x178,o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0075 : Tree := (.leaf [o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0076 : Tree := (.leaf [o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0078 : Tree := (.split
    [o19x150,o19x26,o19x151,o19x128,o19x74,o19x35,o19x179] q19x0f3_part_0074 q19x0f3_part_0075
    q19x0f3_part_0076 q19x0f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0079 : Tree := (.leaf [o19x179])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0082 : Tree := (.leaf [o19x179])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0083 : Tree := (.split
    [o19x150,o19x26,o19x151,o19x128,o19x35,o19x343,o19x126] q19x0f3_part_0079 q19x0f3_part_0080
    q19x0f3_part_0081 q19x0f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0084 : Tree := (.leaf [o19x178])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0087 : Tree := (.leaf [o19x178])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0088 : Tree := (.split
    [o19x150,o19x2,o19x151,o19x394,o19x146,o19x562,o19x500,o19x177,o19x126] q19x0f3_part_0084
    q19x0f3_part_0085 q19x0f3_part_0086 q19x0f3_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0089 : Tree := (.split [o19x158,
   o19x69, o19x27, o19x29, o19x92, o19x108, o19x78, o19x131, o19x553, o19x133, o19x554, o19x147,
   o19x490, o19x167, o19x33, o19x555, o19x493, o19x219, o19x186, o19x556, o19x557, o19x509,
   o19x221, o19x558, o19x559, o19x496, o19x560, o19x192, o19x48, o19x524, o19x499, o19x180,
   o19x176, o19x55, o19x88, o19x502, o19x504, o19x60, o19x170, o19x105, o19x561, o19x145]
    q19x0f3_part_0073 q19x0f3_part_0078 q19x0f3_part_0083 q19x0f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0090 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0093 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0094 : Tree := (.split [o19x108, o19x14, o19x49,
   o19x499, o19x180] q19x0f3_part_0090 q19x0f3_part_0091 q19x0f3_part_0092 q19x0f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0096 : Tree := (.leaf [o19x306,o19x81])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0097 : Tree := (.leaf [o19x158,o19x306,o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0098 : Tree := (.leaf [o19x306,o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0099 : Tree := (.split [o19x74,o19x108,o19x49,o19x152]
    q19x0f3_part_0095 q19x0f3_part_0096 q19x0f3_part_0097 q19x0f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0100 : Tree := (.leaf [o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0101 : Tree := (.leaf [o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0102 : Tree := (.leaf [o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0104 : Tree := (.split [o19x158,o19x306,o19x180]
    q19x0f3_part_0100 q19x0f3_part_0101 q19x0f3_part_0102 q19x0f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0106 : Tree := (.leaf [o19x306,o19x49])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0107 : Tree := (.leaf [o19x306])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0108 : Tree := (.leaf [o19x306])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0109 : Tree := (.split [o19x158,o19x499,o19x180]
    q19x0f3_part_0105 q19x0f3_part_0106 q19x0f3_part_0107 q19x0f3_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0110 : Tree := (.split [o19x150, o19x26, o19x69, o19x151,
    o19x27, o19x128, o19x153, o19x230, o19x29, o19x92,
   o19x93, o19x4, o19x30, o19x75, o19x563, o19x133, o19x35, o19x271, o19x221, o19x38, o19x39,
   o19x40, o19x390, o19x137, o19x558, o19x564, o19x109] q19x0f3_part_0094 q19x0f3_part_0099
    q19x0f3_part_0104 q19x0f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0114 : Tree := (.leaf [o19x287])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0115 : Tree := (.split [o19x69, o19x29, o19x93]
    q19x0f3_part_0111 q19x0f3_part_0112 q19x0f3_part_0113 q19x0f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0116 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0117 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0118 : Tree := (.leaf [o19x435,o19x270])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0119 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0120 : Tree := (.split [o19x29,o19x93] q19x0f3_part_0116
    q19x0f3_part_0117 q19x0f3_part_0118 q19x0f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0121 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0123 : Tree := (.leaf [o19x568])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0124 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0125 : Tree := (.split [o19x435,o19x270,o19x234,o19x372]
    q19x0f3_part_0121 q19x0f3_part_0122 q19x0f3_part_0123 q19x0f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0126 : Tree := (.leaf [o19x69,o19x234,o19x372,o19x287])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0127 : Tree := (.split [o19x158, o19x150, o19x26, o19x151,
    o19x128, o19x153, o19x306, o19x563, o19x565,
   o19x219, o19x566, o19x271, o19x558, o19x355, o19x48, o19x499, o19x567, o19x109, o19x180,
   o19x396, o19x343] q19x0f3_part_0115 q19x0f3_part_0120 q19x0f3_part_0125 q19x0f3_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0128 : Tree := (.leaf [o19x394, o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0129 : Tree := (.leaf [o19x394])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0130 : Tree := (.leaf [o19x372])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0131 : Tree := (.leaf [o19x394,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0132 : Tree := (.split [o19x163, o19x520, o19x553, o19x219,
    o19x570, o19x48, o19x179, o19x502] q19x0f3_part_0128 q19x0f3_part_0129 q19x0f3_part_0130
    q19x0f3_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0133 : Tree := (.leaf [o19x287,o19x502,o19x343])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0134 : Tree := (.leaf [o19x306,o19x93,o19x75])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0135 : Tree := (.leaf
    [o19x306,o19x109,o19x372,o19x287,o19x343])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0136 : Tree := (.leaf [o19x386,o19x372,o19x287])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0137 : Tree := (.split [o19x26,o19x556,o19x48]
    q19x0f3_part_0133 q19x0f3_part_0134 q19x0f3_part_0135 q19x0f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0139 : Tree := (.leaf [o19x109,o19x343])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0140 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0141 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0142 : Tree := (.split
    [o19x26,o19x306,o19x564,o19x48,o19x372,o19x287] q19x0f3_part_0138 q19x0f3_part_0139
    q19x0f3_part_0140 q19x0f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0143 : Tree := (.leaf [o19x570,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0144 : Tree := (.leaf [o19x48])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0145 : Tree := (.leaf [o19x304,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0146 : Tree := (.leaf [o19x304,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0147 : Tree := (.split
    [o19x26,o19x386,o19x163,o19x328,o19x372,o19x287] q19x0f3_part_0143 q19x0f3_part_0144
    q19x0f3_part_0145 q19x0f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0148 : Tree := (.split [o19x158, o19x150, o19x69, o19x151,
    o19x395, o19x108, o19x329, o19x420, o19x557,
   o19x192, o19x524, o19x499, o19x180, o19x176, o19x358, o19x56, o19x569, o19x397, o19x177,
   o19x126] q19x0f3_part_0132 q19x0f3_part_0137 q19x0f3_part_0142 q19x0f3_part_0147)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0149 : Tree := (.split [o19x68, o19x90, o19x172, o19x121,
    o19x530, o19x95, o19x174, o19x507, o19x362, o19x130,
   o19x516, o19x132, o19x200, o19x96, o19x97, o19x135, o19x202, o19x208, o19x342, o19x547,
   o19x136, o19x548, o19x43, o19x377, o19x549, o19x368, o19x45, o19x523, o19x175, o19x550,
   o19x551, o19x501, o19x536, o19x104, o19x532, o19x141, o19x552, o19x66] q19x0f3_part_0089
    q19x0f3_part_0110 q19x0f3_part_0127 q19x0f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0150 : Tree := (.leaf [o19x69, o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0151 : Tree := (.leaf [o19x69,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0152 : Tree := (.leaf [o19x288])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0153 : Tree := (.leaf [o19x585,o19x571])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0154 : Tree := (.split [o19x151, o19x386, o19x163, o19x92,
    o19x45, o19x141] q19x0f3_part_0150 q19x0f3_part_0151 q19x0f3_part_0152 q19x0f3_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0155 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0156 : Tree := (.leaf [o19x69])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0157 : Tree := (.leaf [o19x558,o19x109])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0159 : Tree := (.split
    [o19x151,o19x71,o19x45,o19x586,o19x288,o19x141] q19x0f3_part_0155 q19x0f3_part_0156
    q19x0f3_part_0157 q19x0f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0160 : Tree := (.leaf [o19x163,o19x45,o19x141])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0161 : Tree := (.leaf
    [o19x71,o19x45,o19x109,o19x343,o19x141])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0162 : Tree := (.leaf [o19x71,o19x327,o19x309])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0163 : Tree := (.leaf [o19x45,o19x511,o19x109])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0164 : Tree := (.split [o19x151,o19x587,o19x288]
    q19x0f3_part_0160 q19x0f3_part_0161 q19x0f3_part_0162 q19x0f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0165 : Tree := (.leaf [o19x173,
   o19x527])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0166 : Tree := (.leaf [o19x141])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0167 : Tree := (.leaf [o19x173])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0168 : Tree := (.leaf [o19x173,o19x527])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0169 : Tree := (.split [o19x386, o19x435, o19x588, o19x492,
    o19x585, o19x45, o19x511, o19x288] q19x0f3_part_0165 q19x0f3_part_0166 q19x0f3_part_0167
    q19x0f3_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0170 : Tree := (.split [o19x158, o19x150, o19x26, o19x304,
    o19x95, o19x174, o19x341, o19x200, o19x582, o19x281,
   o19x583, o19x180, o19x176, o19x358, o19x412, o19x584, o19x532, o19x397, o19x177, o19x126]
    q19x0f3_part_0154 q19x0f3_part_0159 q19x0f3_part_0164 q19x0f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0171 : Tree := (.leaf [o19x304, o19x45, o19x447, o19x141])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0172 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0173 : Tree := (.leaf [o19x558])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0175 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0176 : Tree := (.split
    [o19x219,o19x35,o19x593,o19x155,o19x447] q19x0f3_part_0172 q19x0f3_part_0173 q19x0f3_part_0174
    q19x0f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0177 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0178 : Tree := (.leaf [o19x219,o19x35])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0179 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0180 : Tree := (.leaf [o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0181 : Tree := (.split [o19x264,o19x327] q19x0f3_part_0177
    q19x0f3_part_0178 q19x0f3_part_0179 q19x0f3_part_0180)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0182 : Tree := (.leaf [o19x45])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0183 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0186 : Tree := (.split [o19x304,o19x264,o19x327]
    q19x0f3_part_0182 q19x0f3_part_0183 q19x0f3_part_0184 q19x0f3_part_0185)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0187 : Tree := (.split [o19x158, o19x150, o19x26, o19x151,
    o19x27, o19x360, o19x71, o19x589, o19x435, o19x590,
   o19x591, o19x36, o19x175, o19x109, o19x180, o19x568, o19x124, o19x288, o19x532, o19x592,
   o19x343, o19x177] q19x0f3_part_0171 q19x0f3_part_0176 q19x0f3_part_0181 q19x0f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0188 : Tree := (.leaf [o19x71])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0189 : Tree := (.leaf [o19x71])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0190 : Tree := (.leaf [o19x71,o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0192 : Tree := (.split [o19x150, o19x532,
   o19x177] q19x0f3_part_0188 q19x0f3_part_0189 q19x0f3_part_0190 q19x0f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0193 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0194 : Tree := (.leaf [o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0195 : Tree := (.leaf [o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0196 : Tree := (.leaf [o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0197 : Tree := (.split [o19x150,o19x71,o19x177]
    q19x0f3_part_0193 q19x0f3_part_0194 q19x0f3_part_0195 q19x0f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0198 : Tree := (.leaf [o19x71,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0199 : Tree := (.leaf [o19x150,o19x71,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0200 : Tree := (.leaf [o19x71,o19x314])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0202 : Tree := (.split [o19x311,o19x341,o19x379,o19x289]
    q19x0f3_part_0198 q19x0f3_part_0199 q19x0f3_part_0200 q19x0f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0203 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0206 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0207 : Tree := (.split
    [o19x341,o19x532,o19x289,o19x177,o19x261] q19x0f3_part_0203 q19x0f3_part_0204 q19x0f3_part_0205
    q19x0f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0208 : Tree := (.split [o19x158, o19x26, o19x304, o19x151,
    o19x27, o19x360, o19x153, o19x442, o19x264, o19x327,
   o19x328, o19x309, o19x589, o19x243, o19x266, o19x364, o19x270, o19x36, o19x436, o19x370,
   o19x586, o19x568, o19x343, o19x297, o19x299, o19x300, o19x374] q19x0f3_part_0192
    q19x0f3_part_0197 q19x0f3_part_0202 q19x0f3_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0209 : Tree := (.leaf [o19x398])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0212 : Tree := (.leaf [o19x398])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0213 : Tree := (.split [o19x158, o19x239, o19x26, o19x173,
    o19x376, o19x535,
   o19x180, o19x358, o19x603] q19x0f3_part_0209 q19x0f3_part_0210 q19x0f3_part_0211
    q19x0f3_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0214 : Tree := (.leaf [o19x399])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0217 : Tree := (.leaf [o19x399])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0218 : Tree := (.split
    [o19x158,o19x26,o19x151,o19x360,o19x270,o19x109,o19x358] q19x0f3_part_0214 q19x0f3_part_0215
    q19x0f3_part_0216 q19x0f3_part_0217)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0219 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0220 : Tree := (.leaf [o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0221 : Tree := (.leaf [o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0222 : Tree := (.leaf [o19x398,o19x289])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0223 : Tree := (.split
    [o19x158,o19x26,o19x151,o19x360,o19x309,o19x270,o19x399] q19x0f3_part_0219 q19x0f3_part_0220
    q19x0f3_part_0221 q19x0f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0224 : Tree := (.leaf [o19x158, o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0225 : Tree := (.leaf [o19x158,o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0226 : Tree := (.leaf [o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0227 : Tree := (.leaf [o19x151,o19x173,o19x604])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0228 : Tree := (.split [o19x239, o19x68, o19x26, o19x393,
    o19x265, o19x311, o19x376, o19x358, o19x398, o19x291] q19x0f3_part_0224 q19x0f3_part_0225
    q19x0f3_part_0226 q19x0f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0229 : Tree := (.split [o19x150, o19x304, o19x153, o19x264,
    o19x328, o19x307, o19x341, o19x435, o19x489,
   o19x388, o19x594, o19x269, o19x595, o19x588, o19x364, o19x596, o19x375, o19x365, o19x405,
   o19x587, o19x582, o19x597, o19x436, o19x390, o19x277, o19x598, o19x599, o19x333, o19x369,
   o19x511, o19x318, o19x279, o19x412, o19x600, o19x601, o19x568, o19x602, o19x584, o19x288,
   o19x532, o19x397, o19x177] q19x0f3_part_0213 q19x0f3_part_0218 q19x0f3_part_0223
    q19x0f3_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0230 : Tree := (.split [o19x305, o19x325, o19x172, o19x121,
    o19x129, o19x572, o19x361, o19x395, o19x506,
   o19x573, o19x329, o19x363, o19x420, o19x132, o19x331, o19x96, o19x421, o19x426, o19x272,
   o19x574, o19x334, o19x575, o19x497, o19x576, o19x577, o19x499, o19x372, o19x396, o19x578,
   o19x287, o19x294, o19x149, o19x579, o19x144, o19x373, o19x580, o19x110, o19x581]
    q19x0f3_part_0170 q19x0f3_part_0187 q19x0f3_part_0208 q19x0f3_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0231 : Tree := (.leaf [o19x52, o19x319])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0232 : Tree := (.leaf [o19x95,o19x329,o19x377,o19x52])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0233 : Tree := (.leaf [o19x242,o19x95,o19x597,o19x377])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0234 : Tree := (.leaf [o19x242,o19x597,o19x377])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0235 : Tree := (.split [o19x106, o19x339, o19x615, o19x108,
    o19x365,
   o19x135, o19x508, o19x616, o19x510, o19x427, o19x253] q19x0f3_part_0231 q19x0f3_part_0232
    q19x0f3_part_0233 q19x0f3_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0236 : Tree := (.leaf [o19x158, o19x365])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0237 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0238 : Tree := (.leaf [o19x158,o19x304])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0239 : Tree := (.leaf [o19x108,o19x445,o19x365,o19x597])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0240 : Tree := (.split [o19x339, o19x242, o19x95, o19x329,
    o19x135, o19x508, o19x617, o19x377, o19x616,
   o19x510] q19x0f3_part_0236 q19x0f3_part_0237 q19x0f3_part_0238 q19x0f3_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0241 : Tree := (.leaf [o19x508, o19x616])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0242 : Tree := (.leaf [o19x121,o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0243 : Tree := (.leaf [o19x253,o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0244 : Tree := (.leaf [o19x153,o19x253])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0245 : Tree := (.split [o19x304, o19x393, o19x361, o19x242,
    o19x95, o19x329, o19x445, o19x365, o19x597,
   o19x292] q19x0f3_part_0241 q19x0f3_part_0242 q19x0f3_part_0243 q19x0f3_part_0244)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0246 : Tree := (.leaf [o19x615, o19x100, o19x616])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0247 : Tree := (.leaf [o19x95,o19x616])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0248 : Tree := (.leaf [o19x304,o19x153,o19x95])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0249 : Tree := (.leaf [o19x153,o19x95,o19x616])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0250 : Tree := (.split [o19x106, o19x393, o19x361, o19x242,
    o19x445, o19x365, o19x508, o19x597, o19x377,
   o19x510, o19x253, o19x292] q19x0f3_part_0246 q19x0f3_part_0247 q19x0f3_part_0248
    q19x0f3_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0251 : Tree := (.split [o19x239, o19x173, o19x163, o19x92,
    o19x328,
   o19x607, o19x505, o19x310, o19x528, o19x341, o19x133, o19x494, o19x542, o19x608, o19x609,
   o19x610, o19x611, o19x612, o19x613, o19x495, o19x614, o19x497, o19x391, o19x498, o19x398,
   o19x500, o19x543, o19x287, o19x397] q19x0f3_part_0235 q19x0f3_part_0240 q19x0f3_part_0245
    q19x0f3_part_0250)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0252 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0253 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0254 : Tree := (.leaf [o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0255 : Tree := (.leaf [o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0256 : Tree := (.split [o19x158, o19x393, o19x173, o19x505,
   o19x174, o19x528, o19x391, o19x503] q19x0f3_part_0252 q19x0f3_part_0253 q19x0f3_part_0254
    q19x0f3_part_0255)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0257 : Tree := (.leaf [o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0258 : Tree := (.leaf [o19x69,o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0259 : Tree := (.leaf [o19x151,o19x573])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0260 : Tree := (.leaf [o19x239,o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0261 : Tree := (.split
    [o19x158,o19x26,o19x172,o19x174,o19x45,o19x499,o19x180,o19x503] q19x0f3_part_0257
    q19x0f3_part_0258 q19x0f3_part_0259 q19x0f3_part_0260)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0262 : Tree := (.leaf
    [o19x158,o19x239,o19x26,o19x172,o19x573,o19x412])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0263 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0264 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0265 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0266 : Tree := (.leaf [o19x153,o19x361,o19x614])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0267 : Tree := (.split [o19x239, o19x393, o19x173, o19x505,
    o19x528, o19x445, o19x133, o19x365, o19x542,
   o19x597, o19x608, o19x277, o19x408, o19x412, o19x398] q19x0f3_part_0263 q19x0f3_part_0264
    q19x0f3_part_0265 q19x0f3_part_0266)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0268 : Tree := (.split [o19x304, o19x121, o19x163, o19x92,
    o19x328, o19x129, o19x95, o19x329, o19x341, o19x488,
   o19x420, o19x492, o19x421, o19x377, o19x498, o19x618, o19x571, o19x619, o19x322, o19x578,
   o19x287, o19x584, o19x58, o19x397, o19x177] q19x0f3_part_0256 q19x0f3_part_0261 q19x0f3_part_0262
    q19x0f3_part_0267)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0269 : Tree := (.leaf [o19x163])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0270 : Tree := (.leaf [o19x621,o19x272])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0271 : Tree := (.leaf [o19x621,o19x272])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0272 : Tree := (.leaf [o19x272])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0273 : Tree := (.split [o19x394,
   o19x121, o19x92, o19x528, o19x542, o19x609, o19x620, o19x614] q19x0f3_part_0269 q19x0f3_part_0270
    q19x0f3_part_0271 q19x0f3_part_0272)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0274 : Tree := (.leaf [o19x158,o19x92])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0275 : Tree := (.leaf [o19x158,o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0276 : Tree := (.leaf [o19x158,o19x96])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0277 : Tree := (.leaf [o19x507,o19x614])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0278 : Tree := (.split
    [o19x121,o19x307,o19x621,o19x129,o19x272,o19x604,o19x177] q19x0f3_part_0274 q19x0f3_part_0275
    q19x0f3_part_0276 q19x0f3_part_0277)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0279 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0280 : Tree := (.leaf [o19x96])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0281 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0282 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0283 : Tree := (.split [o19x394, o19x121, o19x263, o19x609,
    o19x272, o19x613, o19x614, o19x604, o19x622,
   o19x177] q19x0f3_part_0279 q19x0f3_part_0280 q19x0f3_part_0281 q19x0f3_part_0282)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0284 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0285 : Tree := (.split [o19x239, o19x304, o19x393, o19x173,
    o19x153, o19x264, o19x328, o19x572, o19x361,
   o19x242, o19x310, o19x329, o19x341, o19x154, o19x132, o19x388, o19x376, o19x365, o19x332,
   o19x597, o19x277, o19x377, o19x358, o19x412, o19x398, o19x287, o19x291] q19x0f3_part_0273
    q19x0f3_part_0278 q19x0f3_part_0283 q19x0f3_part_0284)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0286 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0287 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0288 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0289 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0290 : Tree := (.split [o19x328] q19x0f3_part_0286
    q19x0f3_part_0287 q19x0f3_part_0288 q19x0f3_part_0289)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0291 : Tree := (.leaf [o19x163,o19x329])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0292 : Tree := (.leaf [o19x240,o19x163,o19x329])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0293 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0294 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0295 : Tree := (.split [o19x328,o19x412,o19x287]
    q19x0f3_part_0291 q19x0f3_part_0292 q19x0f3_part_0293 q19x0f3_part_0294)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0296 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0297 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0298 : Tree := (.split [o19x239, o19x304, o19x393, o19x394,
    o19x173, o19x153, o19x572, o19x361, o19x242,
   o19x95, o19x310, o19x506, o19x528, o19x507, o19x341, o19x445, o19x132, o19x388, o19x376,
   o19x365, o19x542, o19x597, o19x609, o19x620, o19x277, o19x377, o19x614, o19x623, o19x319,
   o19x253, o19x358, o19x398, o19x502, o19x292] q19x0f3_part_0290 q19x0f3_part_0295
    q19x0f3_part_0296 q19x0f3_part_0297)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0299 : Tree := (.split [o19x150, o19x68, o19x90, o19x386,
    o19x395, o19x605, o19x534, o19x363, o19x520, o19x606,
   o19x489, o19x269, o19x595, o19x490, o19x364, o19x375, o19x521, o19x390, o19x274, o19x598,
   o19x511, o19x575, o19x535, o19x392, o19x176, o19x531, o19x525, o19x601, o19x536, o19x537,
   o19x169, o19x532, o19x399, o19x290] q19x0f3_part_0251 q19x0f3_part_0268 q19x0f3_part_0285
    q19x0f3_part_0298)
/-- Generated certificate helper. -/
noncomputable def q19x0f3_part_0300 : Tree := (.split [] q19x0f3_part_0068 q19x0f3_part_0149
    q19x0f3_part_0230 q19x0f3_part_0299)

/-- Generated certificate tree. -/
noncomputable def q19x0f3 : Tree := q19x0f3_part_0300
theorem okq19x0f3 : (covered 19 dirs19 (0, 1, 3) (0, -1, 0) (1, 0, 1) q19x0f3 |||
  (sunMask% [
      "8z21/2z60/140800000000800001z421/6z199/23z11/e0000001z53/803z12/30000021z11/40",
      "000001z97/8z310/40000000040000000004z851/40000000009300000cz17/19180000c060000",
      "100004000000088z30/400000000083004034z17/20080000000012000008z80/4z102/1z134/1",
      "z39/22000004z16/208010008z16/8506010800000002z39/1001z100/2z15/98z23/3800004z6",
      "3/1z26/10004z395/24000002180000000018000000400001z170/2z13/2z80/3z409/88000000",
      "04000000008000002z65/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
