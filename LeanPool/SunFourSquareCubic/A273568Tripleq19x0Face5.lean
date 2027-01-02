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


/-- Subdivision tree `q19x0f5` for the tripleq19x0face5 case. -/
noncomputable def q19x0f5Part0000 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0001 : Tree := (.leaf [o19x456])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0002 : Tree := (.leaf [o19x121,o19x197])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0003 : Tree := (.leaf [o19x456])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0004 : Tree := (.leaf [o19x121,o19x197])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0005 : Tree := (.split [o19x1,o19x181,o19x28,o19x71,o19x117]
    q19x0f5Part0001 q19x0f5Part0002 q19x0f5Part0003 q19x0f5Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0006 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0007 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0008 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0009 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0010 : Tree := (.split
    [o19x381,o19x230,o19x117,o19x456,o19x464] q19x0f5Part0006 q19x0f5Part0007 q19x0f5Part0008
    q19x0f5Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0011 : Tree := (.leaf [o19x181,o19x117])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0012 : Tree := (.leaf [o19x181,o19x127,o19x121])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0013 : Tree := (.leaf [o19x127])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0014 : Tree := (.leaf [o19x127])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0015 : Tree := (.split
    [o19x69,o19x28,o19x71,o19x136,o19x456,o19x64,o19x120] q19x0f5Part0011 q19x0f5Part0012
    q19x0f5Part0013 q19x0f5Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0016 : Tree := (.split [o19x432, o19x215, o19x107, o19x29,
    o19x216, o19x31, o19x112, o19x184, o19x459, o19x9, o19x219, o19x186, o19x454, o19x189,
    o19x223, o19x430, o19x123, o19x723, o19x724, o19x139, o19x225, o19x62, o19x725, o19x726,
    o19x213] q19x0f5Part0000 q19x0f5Part0005 q19x0f5Part0010 q19x0f5Part0015)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0017 : Tree := (.leaf [o19x216, o19x205])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0019 : Tree := (.leaf [o19x127,o19x213])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0020 : Tree := (.leaf [o19x127])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0021 : Tree := (.split [o19x181, o19x197, o19x196]
    q19x0f5Part0017 q19x0f5Part0018 q19x0f5Part0019 q19x0f5Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0022 : Tree := (.leaf [o19x181])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0023 : Tree := (.leaf [o19x67])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0024 : Tree := (.leaf [o19x404,o19x725])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0025 : Tree := (.leaf [o19x404])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0026 : Tree := (.split
    [o19x127,o19x197,o19x147,o19x56,o19x65,o19x196] q19x0f5Part0022 q19x0f5Part0023
    q19x0f5Part0024 q19x0f5Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0027 : Tree := (.leaf [o19x432,o19x215,o19x197,o19x12])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0028 : Tree := (.leaf [o19x197,o19x147,o19x12,o19x196])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0029 : Tree := (.leaf [o19x432,o19x215,o19x270,o19x436])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0030 : Tree := (.leaf [o19x432,o19x197,o19x727])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0031 : Tree := (.split
    [o19x127,o19x216,o19x404,o19x64,o19x213] q19x0f5Part0027 q19x0f5Part0028 q19x0f5Part0029
    q19x0f5Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0032 : Tree := (.leaf [o19x65,o19x213,o19x196])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0033 : Tree := (.leaf [o19x27,o19x271,o19x65])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0034 : Tree := (.leaf [o19x426])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0035 : Tree := (.leaf [o19x426,o19x65])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0036 : Tree := (.split
    [o19x127,o19x197,o19x147,o19x404,o19x270,o19x56] q19x0f5Part0032 q19x0f5Part0033
    q19x0f5Part0034 q19x0f5Part0035)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0037 : Tree := (.split [o19x69, o19x326, o19x121, o19x28,
    o19x107, o19x29, o19x71, o19x31, o19x217, o19x9,
   o19x202, o19x118, o19x208, o19x114, o19x136, o19x483, o19x123, o19x139, o19x225]
    q19x0f5Part0021 q19x0f5Part0026 q19x0f5Part0031 q19x0f5Part0036)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0038 : Tree := (.leaf [o19x423])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0039 : Tree := (.leaf [o19x423])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0040 : Tree := (.leaf [o19x461])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0042 : Tree := (.split [o19x381, o19x107, o19x730, o19x123,
    o19x725] q19x0f5Part0038 q19x0f5Part0039 q19x0f5Part0040 q19x0f5Part0041)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0043 : Tree := (.leaf [o19x381,o19x136])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0044 : Tree := (.leaf [o19x69,o19x71,o19x136])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0045 : Tree := (.leaf [o19x381,o19x442])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0046 : Tree := (.leaf [o19x442,o19x71])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0047 : Tree := (.split
    [o19x107,o19x112,o19x730,o19x123,o19x225,o19x62,o19x725] q19x0f5Part0043 q19x0f5Part0044
    q19x0f5Part0045 q19x0f5Part0046)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0050 : Tree := (.leaf [o19x485])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0051 : Tree := (.leaf [o19x485])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0052 : Tree := (.split
    [o19x381,o19x442,o19x245,o19x10,o19x731,o19x732] q19x0f5Part0048 q19x0f5Part0049
    q19x0f5Part0050 q19x0f5Part0051)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0053 : Tree := (.leaf [o19x381,o19x107])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0054 : Tree := (.leaf [o19x107,o19x264,o19x312,o19x62])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0055 : Tree := (.leaf [o19x381,o19x312,o19x10])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0056 : Tree := (.leaf [o19x381,o19x312,o19x35])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0057 : Tree := (.split
    [o19x442,o19x402,o19x731,o19x730,o19x225,o19x702] q19x0f5Part0053 q19x0f5Part0054
    q19x0f5Part0055 q19x0f5Part0056)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0058 : Tree := (.split [o19x127, o19x432, o19x360, o19x215,
    o19x230, o19x29, o19x216, o19x31, o19x184, o19x459,
   o19x404, o19x728, o19x454, o19x456, o19x430, o19x723, o19x429, o19x729, o19x64, o19x213,
   o19x120] q19x0f5Part0042 q19x0f5Part0047 q19x0f5Part0052 q19x0f5Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0059 : Tree := (.leaf [o19x215, o19x456, o19x123])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0060 : Tree := (.leaf [o19x442])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0061 : Tree := (.leaf [o19x215,o19x442])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0062 : Tree := (.leaf [o19x442,o19x596])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0063 : Tree := (.split [o19x432, o19x121, o19x107,
   o19x71, o19x216, o19x112, o19x727, o19x9, o19x436, o19x136, o19x139, o19x225, o19x61, o19x62,
   o19x296] q19x0f5Part0059 q19x0f5Part0060 q19x0f5Part0061 q19x0f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0064 : Tree := (.leaf [o19x197, o19x727, o19x483,
   o19x225])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0065 : Tree := (.leaf [o19x197,o19x550])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0066 : Tree := (.leaf [o19x216,o19x727,o19x596,o19x436])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0067 : Tree := (.leaf [o19x306,o19x727])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0068 : Tree := (.split [o19x121, o19x442, o19x107, o19x71,
    o19x31, o19x217, o19x112, o19x154, o19x9, o19x202,
   o19x136, o19x447, o19x139, o19x61, o19x62, o19x735] q19x0f5Part0064 q19x0f5Part0065
    q19x0f5Part0066 q19x0f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0069 : Tree := (.leaf [o19x107, o19x139, o19x62])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0070 : Tree := (.leaf [o19x381,o19x107])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0071 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0072 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0073 : Tree := (.split [o19x432, o19x121, o19x215, o19x442,
    o19x264, o19x327, o19x184, o19x312, o19x596,
   o19x730, o19x736, o19x429] q19x0f5Part0069 q19x0f5Part0070 q19x0f5Part0071
    q19x0f5Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0078 : Tree := (.split [o19x381, o19x442, o19x306, o19x264,
    o19x71, o19x327, o19x129, o19x312, o19x727,
   o19x580] q19x0f5Part0074 q19x0f5Part0075 q19x0f5Part0076 q19x0f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0079 : Tree := (.split [o19x127, o19x326, o19x230, o19x29,
    o19x459, o19x404, o19x270, o19x208, o19x728,
   o19x439, o19x723, o19x733, o19x64, o19x734, o19x213] q19x0f5Part0063 q19x0f5Part0068
    q19x0f5Part0073 q19x0f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0080 : Tree := (.split [o19x156, o19x359, o19x125, o19x210,
    o19x206, o19x128, o19x93, o19x212,
    o19x73, o19x199, o19x387, o19x554, o19x716, o19x81, o19x717, o19x221, o19x222, o19x190,
    o19x718, o19x211, o19x719, o19x161, o19x720, o19x586, o19x54, o19x224, o19x721, o19x152,
    o19x142, o19x468, o19x722, o19x145, o19x226] q19x0f5Part0016 q19x0f5Part0037
    q19x0f5Part0058 q19x0f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0081 : Tree := (.leaf [o19x210, o19x206])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0082 : Tree := (.leaf [o19x78,o19x105])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0083 : Tree := (.leaf [o19x210,o19x206,o19x404,o19x717])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0084 : Tree := (.leaf [o19x78,o19x717,o19x105])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0085 : Tree := (.split [o19x359, o19x68, o19x90,
   o19x69, o19x107, o19x77, o19x147] q19x0f5Part0081 q19x0f5Part0082 q19x0f5Part0083
    q19x0f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0086 : Tree := (.leaf [o19x69, o19x77, o19x133, o19x147])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0087 : Tree := (.leaf
    [o19x306,o19x77,o19x133,o19x147,o19x270])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0088 : Tree := (.leaf [o19x306,o19x133,o19x270])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0089 : Tree := (.leaf [o19x306,o19x133,o19x270,o19x57])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0090 : Tree := (.split [o19x68, o19x90, o19x107, o19x78,
    o19x131, o19x132, o19x271, o19x39, o19x105] q19x0f5Part0086 q19x0f5Part0087
    q19x0f5Part0088 q19x0f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0091 : Tree := (.leaf [o19x69, o19x206,
   o19x212, o19x147, o19x123])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0092 : Tree := (.leaf [o19x68,o19x78,o19x131])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0093 : Tree := (.leaf [o19x206,o19x212,o19x114,o19x550])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0094 : Tree := (.leaf [o19x212,o19x78,o19x131])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0095 : Tree := (.split [o19x359, o19x90, o19x210, o19x107,
    o19x404, o19x717, o19x586] q19x0f5Part0091 q19x0f5Part0092 q19x0f5Part0093
    q19x0f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0096 : Tree := (.leaf [o19x107, o19x404, o19x407, o19x717])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0097 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0098 : Tree := (.leaf
    [o19x210,o19x153,o19x107,o19x404,o19x717])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0099 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0100 : Tree := (.split [o19x68, o19x90, o19x306, o19x78,
    o19x131, o19x132, o19x270, o19x271, o19x39, o19x105] q19x0f5Part0096 q19x0f5Part0097
    q19x0f5Part0098 q19x0f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0101 : Tree := (.split [o19x156, o19x125, o19x73, o19x30,
    o19x31, o19x75,
   o19x112, o19x9, o19x33, o19x97, o19x40, o19x739, o19x161, o19x20, o19x56, o19x88, o19x157,
   o19x141, o19x142, o19x61, o19x62, o19x65, o19x160, o19x145] q19x0f5Part0085 q19x0f5Part0090
    q19x0f5Part0095 q19x0f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0102 : Tree := (.leaf [o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0104 : Tree := (.leaf [o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0106 : Tree := (.split [o19x156, o19x150, o19x81]
    q19x0f5Part0102 q19x0f5Part0103 q19x0f5Part0104 q19x0f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0107 : Tree := (.leaf [o19x108])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0108 : Tree := (.leaf [o19x69,o19x108])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0110 : Tree := (.leaf [o19x69,o19x108])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0111 : Tree := (.split
    [o19x150,o19x151,o19x92,o19x81,o19x148] q19x0f5Part0107 q19x0f5Part0108 q19x0f5Part0109
    q19x0f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0112 : Tree := (.leaf [o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0114 : Tree := (.leaf [o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0115 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0116 : Tree := (.split [o19x156,o19x150,o19x81]
    q19x0f5Part0112 q19x0f5Part0113 q19x0f5Part0114 q19x0f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0117 : Tree := (.leaf [o19x81])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0118 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0119 : Tree := (.leaf [o19x158,o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0120 : Tree := (.leaf [o19x158,o19x180])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0121 : Tree := (.split [o19x150,o19x172,o19x92,o19x439]
    q19x0f5Part0117 q19x0f5Part0118 q19x0f5Part0119 q19x0f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0122 : Tree := (.split [o19x68, o19x90, o19x26, o19x306,
    o19x31, o19x74, o19x32, o19x95, o19x75, o19x78,
   o19x130, o19x131, o19x132, o19x9, o19x96, o19x33, o19x97, o19x135, o19x34, o19x271, o19x38,
   o19x39, o19x40, o19x43, o19x45, o19x47, o19x49, o19x619, o19x88, o19x157, o19x141, o19x142,
   o19x105, o19x145] q19x0f5Part0106 q19x0f5Part0111 q19x0f5Part0116 q19x0f5Part0121)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0123 : Tree := (.leaf [o19x90, o19x206,
   o19x107, o19x97, o19x439, o19x65])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0124 : Tree := (.leaf [o19x153,o19x107,o19x78,o19x97,o19x65])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0125 : Tree := (.leaf [o19x206,o19x107,o19x573,o19x439])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0126 : Tree := (.leaf [o19x153,o19x78,o19x97])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0127 : Tree := (.split [o19x210, o19x442,
   o19x212, o19x31, o19x112, o19x9, o19x717, o19x88, o19x141, o19x61] q19x0f5Part0123
    q19x0f5Part0124 q19x0f5Part0125 q19x0f5Part0126)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0129 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0130 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0131 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0132 : Tree := (.split [o19x90, o19x153, o19x31, o19x112,
    o19x78, o19x362, o19x132, o19x9, o19x96, o19x97,
   o19x88, o19x141, o19x105] q19x0f5Part0128 q19x0f5Part0129 q19x0f5Part0130
    q19x0f5Part0131)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0133 : Tree := (.leaf [o19x31])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0134 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0135 : Tree := (.leaf [o19x264,o19x327])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0136 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0137 : Tree := (.split [o19x381,o19x172,o19x312,o19x439]
    q19x0f5Part0133 q19x0f5Part0134 q19x0f5Part0135 q19x0f5Part0136)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0138 : Tree := (.leaf [o19x158,o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0139 : Tree := (.split [o19x156, o19x359, o19x125, o19x306,
    o19x621, o19x75, o19x404, o19x270, o19x407,
   o19x271, o19x740, o19x550, o19x157, o19x741, o19x160, o19x145] q19x0f5Part0127
    q19x0f5Part0132 q19x0f5Part0137 q19x0f5Part0138)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0140 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0141 : Tree := (.leaf [o19x81])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0142 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0144 : Tree := (.split [o19x742, o19x45, o19x743]
    q19x0f5Part0140 q19x0f5Part0141 q19x0f5Part0142 q19x0f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0146 : Tree := (.leaf [o19x435,o19x396])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0147 : Tree := (.leaf [o19x742])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0148 : Tree := (.leaf [o19x435,o19x396])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0149 : Tree := (.split [o19x507,o19x45] q19x0f5Part0145
    q19x0f5Part0146 q19x0f5Part0147 q19x0f5Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0150 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0151 : Tree := (.leaf [o19x45])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0152 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0153 : Tree := (.leaf [o19x309,o19x104])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0154 : Tree := (.split [o19x742,o19x593] q19x0f5Part0150
    q19x0f5Part0151 q19x0f5Part0152 q19x0f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0156 : Tree := (.leaf [o19x396])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0157 : Tree := (.leaf [o19x396])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0158 : Tree := (.leaf [o19x396])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0159 : Tree := (.split [o19x507,o19x435,o19x45]
    q19x0f5Part0155 q19x0f5Part0156 q19x0f5Part0157 q19x0f5Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0160 : Tree := (.split [o19x158, o19x150, o19x26, o19x151,
    o19x153, o19x306, o19x75, o19x590, o19x270, o19x591,
   o19x271, o19x148, o19x180, o19x141] q19x0f5Part0144 q19x0f5Part0149 q19x0f5Part0154
    q19x0f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0161 : Tree := (.split [o19x127, o19x27, o19x91, o19x326,
    o19x121, o19x230, o19x29, o19x71, o19x93, o19x129,
   o19x154, o19x134, o19x35, o19x36, o19x136, o19x44, o19x137, o19x737, o19x138, o19x379,
   o19x738, o19x109, o19x155, o19x447, o19x139, o19x140, o19x152, o19x343, o19x177, o19x144,
   o19x468, o19x580, o19x64, o19x226] q19x0f5Part0101 q19x0f5Part0122 q19x0f5Part0139
    q19x0f5Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0162 : Tree := (.leaf [o19x468])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0163 : Tree := (.leaf [o19x468])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0166 : Tree := (.split [o19x156, o19x230, o19x245,
   o19x10, o19x731, o19x732] q19x0f5Part0162 q19x0f5Part0163 q19x0f5Part0164
    q19x0f5Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0167 : Tree := (.leaf [o19x156,o19x73,o19x245])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0168 : Tree := (.leaf [o19x156,o19x73,o19x270])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0169 : Tree := (.leaf [o19x156,o19x340])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0170 : Tree := (.leaf [o19x340,o19x29,o19x73,o19x278])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0171 : Tree := (.split
    [o19x230,o19x183,o19x732,o19x648,o19x437,o19x750] q19x0f5Part0167 q19x0f5Part0168
    q19x0f5Part0169 q19x0f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0172 : Tree := (.leaf [o19x467])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0174 : Tree := (.leaf [o19x204])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0175 : Tree := (.leaf [o19x204])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0176 : Tree := (.split
    [o19x156,o19x340,o19x751,o19x750,o19x356] q19x0f5Part0172 q19x0f5Part0173 q19x0f5Part0174
    q19x0f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0177 : Tree := (.leaf [o19x156,o19x230])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0178 : Tree := (.leaf [o19x230,o19x306])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0179 : Tree := (.leaf [o19x156,o19x373])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0180 : Tree := (.leaf [o19x304,o19x306,o19x373])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0181 : Tree := (.split
    [o19x340,o19x345,o19x751,o19x278,o19x437,o19x750,o19x356] q19x0f5Part0177 q19x0f5Part0178
    q19x0f5Part0179 q19x0f5Part0180)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0182 : Tree := (.split [o19x359, o19x432, o19x128, o19x215,
    o19x442,
   o19x264, o19x401, o19x434, o19x267, o19x185, o19x452, o19x717, o19x460, o19x273, o19x748,
   o19x211, o19x430, o19x352, o19x749, o19x462, o19x213] q19x0f5Part0166 q19x0f5Part0171
    q19x0f5Part0176 q19x0f5Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0183 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0184 : Tree := (.leaf [o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0185 : Tree := (.leaf [o19x340,o19x278,o19x371])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0186 : Tree := (.leaf [o19x156,o19x340])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0187 : Tree := (.split [o19x432, o19x172, o19x215, o19x230,
   o19x29, o19x93, o19x73, o19x401, o19x554, o19x211, o19x737, o19x750] q19x0f5Part0183
    q19x0f5Part0184 q19x0f5Part0185 q19x0f5Part0186)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0192 : Tree := (.split
    [o19x156,o19x230,o19x306,o19x29,o19x71,o19x93,o19x753,o19x73,o19x362,o19x548] q19x0f5Part0188
    q19x0f5Part0189 q19x0f5Part0190 q19x0f5Part0191)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0193 : Tree := (.leaf [o19x432, o19x230])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0194 : Tree := (.leaf [o19x230,o19x554])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0195 : Tree := (.leaf [o19x432,o19x462,o19x356])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0196 : Tree := (.leaf [o19x230])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0197 : Tree := (.split [o19x172, o19x215, o19x340, o19x306,
    o19x753, o19x345, o19x434, o19x246, o19x221,
   o19x42, o19x276, o19x278, o19x371, o19x437, o19x373] q19x0f5Part0193 q19x0f5Part0194
    q19x0f5Part0195 q19x0f5Part0196)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0198 : Tree := (.leaf [o19x753, o19x434,
   o19x554, o19x221])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0199 : Tree := (.leaf [o19x71,o19x753])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0200 : Tree := (.leaf [o19x753,o19x417,o19x437,o19x474])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0201 : Tree := (.leaf [o19x417,o19x577])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0202 : Tree := (.split [o19x172, o19x340, o19x230, o19x306,
    o19x433, o19x345, o19x267, o19x246, o19x98,
   o19x421, o19x276, o19x278, o19x754, o19x371, o19x234, o19x373] q19x0f5Part0198
    q19x0f5Part0199 q19x0f5Part0200 q19x0f5Part0201)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0203 : Tree := (.split [o19x359, o19x91, o19x442, o19x264,
    o19x185, o19x452, o19x35, o19x426, o19x717, o19x273,
   o19x718, o19x752, o19x430, o19x749, o19x226] q19x0f5Part0187 q19x0f5Part0192
    q19x0f5Part0197 q19x0f5Part0202)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0204 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0205 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0206 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0207 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0208 : Tree := (.split [o19x156, o19x442, o19x350,
   o19x273, o19x352] q19x0f5Part0204 q19x0f5Part0205 q19x0f5Part0206 q19x0f5Part0207)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0209 : Tree := (.leaf [o19x359])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0210 : Tree := (.leaf [o19x359])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0211 : Tree := (.leaf [o19x400,o19x350])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0212 : Tree := (.leaf [o19x359,o19x400,o19x172])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0213 : Tree := (.split
    [o19x304,o19x263,o19x306,o19x273,o19x352,o19x462,o19x373] q19x0f5Part0209 q19x0f5Part0210
    q19x0f5Part0211 q19x0f5Part0212)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0214 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0215 : Tree := (.leaf [o19x462])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0216 : Tree := (.leaf [o19x172,o19x417])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0217 : Tree := (.leaf [o19x462])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0218 : Tree := (.leaf [o19x172,o19x417])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0219 : Tree := (.split
    [o19x238,o19x400,o19x263,o19x306,o19x350] q19x0f5Part0215 q19x0f5Part0216 q19x0f5Part0217
    q19x0f5Part0218)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0220 : Tree := (.split [o19x432, o19x215, o19x340, o19x264,
    o19x401, o19x345, o19x434, o19x267, o19x435,
   o19x246, o19x452, o19x405, o19x460, o19x755, o19x748, o19x751, o19x278, o19x430, o19x437,
   o19x738, o19x749, o19x413, o19x703, o19x213, o19x356] q19x0f5Part0208 q19x0f5Part0213
    q19x0f5Part0214 q19x0f5Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0221 : Tree := (.leaf [o19x432, o19x215, o19x35,
   o19x221])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0222 : Tree := (.leaf [o19x215,o19x753,o19x417])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0223 : Tree := (.leaf [o19x432,o19x215,o19x417,o19x260])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0224 : Tree := (.leaf [o19x417,o19x375,o19x408,o19x260])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0225 : Tree := (.split [o19x359, o19x434, o19x185, o19x273,
    o19x430] q19x0f5Part0221 q19x0f5Part0222 q19x0f5Part0223 q19x0f5Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0226 : Tree := (.leaf [o19x208])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0227 : Tree := (.leaf [o19x208,o19x274])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0228 : Tree := (.leaf [o19x274,o19x430,o19x408])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0229 : Tree := (.leaf [o19x153,o19x36,o19x274])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0230 : Tree := (.split
    [o19x359,o19x417,o19x185,o19x375,o19x35,o19x273] q19x0f5Part0226 q19x0f5Part0227
    q19x0f5Part0228 q19x0f5Part0229)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0231 : Tree := (.leaf [o19x359,o19x430])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0232 : Tree := (.leaf [o19x359])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0233 : Tree := (.leaf [o19x434,o19x424])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0235 : Tree := (.split [o19x400,o19x417,o19x408]
    q19x0f5Part0231 q19x0f5Part0232 q19x0f5Part0233 q19x0f5Part0234)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0236 : Tree := (.leaf [o19x185,o19x751])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0237 : Tree := (.leaf [o19x185])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0238 : Tree := (.leaf [o19x400])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0239 : Tree := (.leaf [o19x302])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0240 : Tree := (.split
    [o19x359,o19x417,o19x375,o19x273,o19x274,o19x408] q19x0f5Part0236 q19x0f5Part0237
    q19x0f5Part0238 q19x0f5Part0239)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0241 : Tree := (.split [o19x304, o19x172, o19x91, o19x340,
    o19x263, o19x306, o19x264, o19x433, o19x267,
   o19x246, o19x351, o19x421, o19x426, o19x347, o19x371, o19x437, o19x474, o19x373, o19x356]
    q19x0f5Part0225 q19x0f5Part0230 q19x0f5Part0235 q19x0f5Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0242 : Tree := (.split [o19x381, o19x357, o19x428, o19x229,
    o19x127, o19x360, o19x327, o19x416, o19x312,
   o19x218, o19x744, o19x314, o19x166, o19x596, o19x728, o19x436, o19x739, o19x485, o19x367,
   o19x369, o19x439, o19x280, o19x138, o19x745, o19x379, o19x564, o19x733, o19x429, o19x746,
   o19x438, o19x414, o19x422, o19x747] q19x0f5Part0182 q19x0f5Part0203 q19x0f5Part0220
    q19x0f5Part0241)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0243 : Tree := (.leaf [o19x29, o19x93])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0244 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0245 : Tree := (.leaf [o19x267])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0246 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0247 : Tree := (.split [o19x156, o19x121, o19x73, o19x226]
    q19x0f5Part0243 q19x0f5Part0244 q19x0f5Part0245 q19x0f5Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0248 : Tree := (.leaf [o19x158,o19x156])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0249 : Tree := (.leaf [o19x229, o19x340, o19x530, o19x226])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0250 : Tree := (.leaf [o19x27,o19x307,o19x331])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0251 : Tree := (.leaf
    [o19x229,o19x325,o19x340,o19x331,o19x274,o19x226])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0252 : Tree := (.leaf
    [o19x27,o19x340,o19x307,o19x331,o19x274])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0253 : Tree := (.split [o19x428, o19x230, o19x345, o19x218,
    o19x267, o19x246, o19x728, o19x276, o19x318,
   o19x372] q19x0f5Part0249 q19x0f5Part0250 q19x0f5Part0251 q19x0f5Part0252)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0254 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0255 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0257 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0258 : Tree := (.split [o19x325, o19x27, o19x307, o19x129,
    o19x345, o19x267, o19x132, o19x246, o19x331, o19x96,
   o19x333, o19x318, o19x372] q19x0f5Part0254 q19x0f5Part0255 q19x0f5Part0256
    q19x0f5Part0257)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0259 : Tree := (.split [o19x381, o19x357, o19x127, o19x71,
   o19x309, o19x519, o19x185, o19x35, o19x36, o19x188, o19x756, o19x383, o19x369, o19x577,
   o19x382, o19x757] q19x0f5Part0247 q19x0f5Part0248 q19x0f5Part0253 q19x0f5Part0258)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0260 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0261 : Tree := (.leaf [o19x75,o19x334])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0262 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0263 : Tree := (.leaf [o19x334])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0264 : Tree := (.split [o19x758, o19x48, o19x759]
    q19x0f5Part0260 q19x0f5Part0261 q19x0f5Part0262 q19x0f5Part0263)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0265 : Tree := (.leaf [o19x175])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0266 : Tree := (.leaf [o19x45])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0267 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0268 : Tree := (.leaf [o19x175])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0269 : Tree := (.split [o19x506,o19x219,o19x334]
    q19x0f5Part0265 q19x0f5Part0266 q19x0f5Part0267 q19x0f5Part0268)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0270 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0271 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0272 : Tree := (.leaf [o19x381])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0273 : Tree := (.leaf [o19x314])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0274 : Tree := (.split [o19x758,o19x334,o19x760]
    q19x0f5Part0270 q19x0f5Part0271 q19x0f5Part0272 q19x0f5Part0273)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0275 : Tree := (.leaf [o19x758])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0276 : Tree := (.leaf [o19x219,o19x175])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0277 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0278 : Tree := (.leaf [o19x219,o19x175])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0279 : Tree := (.split [o19x506,o19x334] q19x0f5Part0275
    q19x0f5Part0276 q19x0f5Part0277 q19x0f5Part0278)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0280 : Tree := (.split [o19x158, o19x150, o19x26, o19x151,
    o19x27, o19x71, o19x309, o19x565, o19x35, o19x566,
   o19x36, o19x372, o19x378, o19x177] q19x0f5Part0264 q19x0f5Part0269 q19x0f5Part0274
    q19x0f5Part0279)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0281 : Tree := (.leaf [o19x229, o19x218, o19x347, o19x577])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0282 : Tree := (.leaf [o19x307,o19x218,o19x365])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0283 : Tree := (.leaf
    [o19x304,o19x229,o19x308,o19x375,o19x356])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0284 : Tree := (.leaf [o19x305,o19x307,o19x365])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0285 : Tree := (.split [o19x428, o19x127, o19x325, o19x340,
   o19x185, o19x728, o19x564] q19x0f5Part0281 q19x0f5Part0282 q19x0f5Part0283
    q19x0f5Part0284)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0286 : Tree := (.leaf [o19x428, o19x27, o19x340, o19x185,
    o19x728])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0287 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0288 : Tree := (.leaf [o19x340,o19x185,o19x188,o19x728])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0289 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0290 : Tree := (.split [o19x305, o19x325, o19x71, o19x307,
    o19x96, o19x365, o19x35, o19x36, o19x333, o19x300] q19x0f5Part0286 q19x0f5Part0287
    q19x0f5Part0288 q19x0f5Part0289)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0291 : Tree := (.leaf [o19x428,
   o19x229, o19x185, o19x728])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0292 : Tree := (.leaf [o19x307,o19x728,o19x333])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0293 : Tree := (.leaf [o19x428,o19x229])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0294 : Tree := (.leaf [o19x307,o19x333])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0295 : Tree := (.split [o19x304, o19x305, o19x127, o19x325,
    o19x340, o19x308, o19x375] q19x0f5Part0291 q19x0f5Part0292 q19x0f5Part0293
    q19x0f5Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0296 : Tree := (.leaf [o19x71, o19x364, o19x35])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0297 : Tree := (.leaf [o19x71,o19x364,o19x35,o19x282])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0298 : Tree := (.leaf [o19x304,o19x308,o19x364,o19x375])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0299 : Tree := (.leaf
    [o19x71,o19x308,o19x364,o19x375,o19x35])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0300 : Tree := (.split [o19x305, o19x325, o19x340, o19x307,
    o19x96, o19x365, o19x36, o19x333, o19x300] q19x0f5Part0296 q19x0f5Part0297 q19x0f5Part0298
    q19x0f5Part0299)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0301 : Tree := (.split [o19x381, o19x357, o19x309, o19x345,
    o19x312, o19x266, o19x267, o19x246, o19x269,
   o19x331, o19x274, o19x276, o19x367, o19x278, o19x383, o19x369, o19x318, o19x251, o19x281,
   o19x382, o19x372, o19x299, o19x722, o19x422] q19x0f5Part0285 q19x0f5Part0290
    q19x0f5Part0295 q19x0f5Part0300)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0302 : Tree := (.leaf [o19x357])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0303 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0304 : Tree := (.leaf [o19x357])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0305 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0306 : Tree := (.split [o19x158, o19x381, o19x314]
    q19x0f5Part0302 q19x0f5Part0303 q19x0f5Part0304 q19x0f5Part0305)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0307 : Tree := (.leaf [o19x150,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0308 : Tree := (.leaf [o19x150,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0309 : Tree := (.leaf [o19x314])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0310 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0311 : Tree := (.split [o19x158,o19x121,o19x328,o19x226]
    q19x0f5Part0307 q19x0f5Part0308 q19x0f5Part0309 q19x0f5Part0310)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0312 : Tree := (.leaf [o19x357])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0313 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0314 : Tree := (.leaf [o19x357])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0315 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0316 : Tree := (.split [o19x158,o19x381,o19x314]
    q19x0f5Part0312 q19x0f5Part0313 q19x0f5Part0314 q19x0f5Part0315)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0317 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0318 : Tree := (.leaf [o19x304,o19x341])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0319 : Tree := (.leaf [o19x341])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0320 : Tree := (.leaf [o19x304,o19x341])
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0321 : Tree := (.split
    [o19x158,o19x26,o19x328,o19x314,o19x282] q19x0f5Part0317 q19x0f5Part0318 q19x0f5Part0319
    q19x0f5Part0320)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0322 : Tree := (.split [o19x151, o19x305, o19x325, o19x71,
    o19x307, o19x361, o19x309, o19x265, o19x311,
   o19x329, o19x267, o19x363, o19x268, o19x132, o19x246, o19x269, o19x331, o19x96, o19x365,
   o19x36, o19x367, o19x333, o19x369, o19x334, o19x318, o19x522, o19x382, o19x372, o19x286,
   o19x287, o19x289, o19x294, o19x297, o19x299, o19x300] q19x0f5Part0306 q19x0f5Part0311
    q19x0f5Part0316 q19x0f5Part0321)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0323 : Tree := (.split [o19x359, o19x172, o19x91, o19x326,
    o19x153, o19x442, o19x306, o19x264, o19x327,
   o19x362, o19x165, o19x98, o19x270, o19x271, o19x548, o19x273, o19x485, o19x368, o19x439,
   o19x370, o19x371, o19x379, o19x380, o19x234, o19x109, o19x180, o19x724, o19x224, o19x152,
   o19x736, o19x343, o19x373, o19x301, o19x374] q19x0f5Part0259 q19x0f5Part0280
    q19x0f5Part0301 q19x0f5Part0322)
/-- Generated certificate helper. -/
noncomputable def q19x0f5Part0324 : Tree := (.split [] q19x0f5Part0080 q19x0f5Part0161
    q19x0f5Part0242 q19x0f5Part0323)

/-- Generated certificate tree. -/
noncomputable def q19x0f5 : Tree := q19x0f5Part0324
theorem okq19x0f5 : (covered 19 dirs19 (0, 1, 3) (0, 0, -1) (1, 1, 0) q19x0f5 |||
  (sunMask% [
      "1001028z32/1z14/208z14/2z25/20008z19/8z44/402z13/4z39/1z20/2z80/1z89/1001z35/2",
      "z14/4400001z261/8000004820004z57/8z319/4z87/2040000000001z130/11z15/2z53/12300",
      "80c00240000000002108190980300c06060031804z48/1000001z18/3100001z16/6c000000050",
      "0800000004000200c0280001z18/804z26/4z17/819z17/1z11/10000000002982428z14/10200",
      "018000000104z16/11z35/2z51/400008z142/20cz15/20180000300000060000004z25/4z52/2",
      "020080002z346/4z73/80040808z144/2z137/1z10/10a0000002z25/1z471/2z23/az14/8z147",
      "/2000000004z35/40a00004z89/8z51/1z69/1008z16/2z27/102z22/4z105/1z13/8z18/44000",
      "00001000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
