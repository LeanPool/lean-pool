/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x0f3` for the tripleq23x0face3 case. -/
noncomputable def q23x0f3Part0000 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0001 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0002 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0003 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0004 : Tree := (.leaf [o23x430,o23x136])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0005 : Tree := (.leaf [o23x452,o23x430])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0006 : Tree := (.split
    [o23x650,o23x9,o23x651,o23x652,o23x147,o23x653] q23x0f3Part0002 q23x0f3Part0003
    q23x0f3Part0004 q23x0f3Part0005)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0007 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0008 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0009 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0010 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0011 : Tree := (.split
    [o23x650,o23x430,o23x654,o23x655,o23x651,o23x656,o23x657,o23x653] q23x0f3Part0007
    q23x0f3Part0008 q23x0f3Part0009 q23x0f3Part0010)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0012 : Tree := (.split [o23x2, o23x241, o23x80, o23x640,
    o23x156,
    o23x213, o23x7, o23x35, o23x36, o23x233, o23x37, o23x641, o23x92, o23x192, o23x642, o23x643,
    o23x198, o23x644, o23x236, o23x645, o23x144, o23x237, o23x163, o23x646, o23x647, o23x152,
    o23x648, o23x65, o23x268, o23x649] q23x0f3Part0000 q23x0f3Part0001 q23x0f3Part0006
    q23x0f3Part0011)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0013 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0014 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0015 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0016 : Tree := (.leaf [o23x362,o23x661])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0018 : Tree := (.split
    [o23x35,o23x660,o23x38,o23x43,o23x237,o23x69,o23x70,o23x76] q23x0f3Part0014 q23x0f3Part0015
    q23x0f3Part0016 q23x0f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0019 : Tree := (.leaf [o23x70])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0020 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0021 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0022 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0023 : Tree := (.split [o23x496, o23x662, o23x431, o23x84,
    o23x660, o23x38, o23x362, o23x237, o23x117, o23x661] q23x0f3Part0019 q23x0f3Part0020
    q23x0f3Part0021 q23x0f3Part0022)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0024 : Tree := (.leaf [o23x650,o23x663,o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0025 : Tree := (.leaf [o23x84,o23x664,o23x69])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0026 : Tree := (.leaf [o23x663,o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0027 : Tree := (.leaf [o23x663,o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0028 : Tree := (.split
    [o23x640,o23x35,o23x660,o23x92,o23x237,o23x661,o23x653] q23x0f3Part0024 q23x0f3Part0025
    q23x0f3Part0026 q23x0f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0029 : Tree := (.split [o23x2, o23x241, o23x80, o23x213,
    o23x7, o23x131, o23x658, o23x9, o23x233, o23x659,
   o23x641, o23x136, o23x483, o23x192, o23x139, o23x94, o23x651, o23x214, o23x142, o23x198,
   o23x45, o23x236, o23x645, o23x144, o23x163, o23x185, o23x25, o23x152, o23x65, o23x29, o23x649,
   o23x147] q23x0f3Part0013 q23x0f3Part0018 q23x0f3Part0023 q23x0f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0030 : Tree := (.leaf [o23x430, o23x144, o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0031 : Tree := (.leaf [o23x199,o23x362,o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0032 : Tree := (.leaf [o23x199,o23x430,o23x362])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0033 : Tree := (.leaf [o23x199,o23x430,o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0034 : Tree := (.split [o23x2, o23x241, o23x640, o23x233,
   o23x659, o23x92, o23x671, o23x663, o23x198, o23x45, o23x236, o23x645, o23x25, o23x65, o23x29]
    q23x0f3Part0030 q23x0f3Part0031 q23x0f3Part0032 q23x0f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0035 : Tree := (.leaf [o23x645,o23x117])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0036 : Tree := (.leaf [o23x117])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0037 : Tree := (.leaf [o23x117])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0038 : Tree := (.leaf [o23x645])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0039 : Tree := (.split
    [o23x199,o23x2,o23x241,o23x659,o23x362,o23x29] q23x0f3Part0035 q23x0f3Part0036
    q23x0f3Part0037 q23x0f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0040 : Tree := (.leaf [o23x2,o23x468,o23x29])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0041 : Tree := (.leaf [o23x32,o23x117,o23x520,o23x62])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0042 : Tree := (.leaf [o23x32,o23x381,o23x398,o23x468])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0043 : Tree := (.leaf [o23x32,o23x672,o23x640,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0044 : Tree := (.split
    [o23x199,o23x200,o23x430,o23x233,o23x659,o23x98,o23x362] q23x0f3Part0040 q23x0f3Part0041
    q23x0f3Part0042 q23x0f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0045 : Tree := (.leaf [o23x2,o23x444,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0046 : Tree := (.leaf [o23x2,o23x362,o23x29])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0047 : Tree := (.leaf
    [o23x2,o23x347,o23x673,o23x664,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0048 : Tree := (.leaf [o23x2,o23x444,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0049 : Tree := (.split
    [o23x199,o23x241,o23x672,o23x640,o23x430,o23x45] q23x0f3Part0045 q23x0f3Part0046
    q23x0f3Part0047 q23x0f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0050 : Tree := (.split [o23x80, o23x156, o23x213, o23x131,
    o23x431, o23x665, o23x660, o23x641, o23x666, o23x42,
   o23x137, o23x483, o23x651, o23x142, o23x474, o23x667, o23x237, o23x668, o23x185, o23x661,
   o23x669, o23x649, o23x146, o23x670, o23x653] q23x0f3Part0034 q23x0f3Part0039
    q23x0f3Part0044 q23x0f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0051 : Tree := (.leaf [o23x233, o23x682, o23x144])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0052 : Tree := (.leaf [o23x80,o23x7,o23x641,o23x644,o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0053 : Tree := (.leaf [o23x233,o23x641])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0054 : Tree := (.leaf [o23x683,o23x142])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0055 : Tree := (.split [o23x241, o23x444, o23x672, o23x650,
    o23x92, o23x654, o23x655,
   o23x198, o23x268, o23x681] q23x0f3Part0051 q23x0f3Part0052 q23x0f3Part0053
    q23x0f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0056 : Tree := (.leaf [o23x444, o23x650, o23x7, o23x644])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0057 : Tree := (.leaf [o23x650,o23x7,o23x131,o23x136])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0058 : Tree := (.leaf [o23x444,o23x131,o23x431,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0059 : Tree := (.leaf [o23x444,o23x650])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0060 : Tree := (.split [o23x241, o23x80, o23x233, o23x641,
    o23x92, o23x483, o23x198, o23x645, o23x652, o23x646,
   o23x647, o23x152, o23x670] q23x0f3Part0056 q23x0f3Part0057 q23x0f3Part0058
    q23x0f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0061 : Tree := (.leaf [o23x650, o23x654])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0062 : Tree := (.leaf [o23x80,o23x131,o23x431,o23x652])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0063 : Tree := (.leaf [o23x199,o23x131,o23x431])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0064 : Tree := (.leaf [o23x199,o23x685,o23x654])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0065 : Tree := (.split [o23x148, o23x444, o23x672, o23x340,
    o23x641, o23x92, o23x483, o23x142, o23x684,
   o23x520, o23x450, o23x670, o23x681] q23x0f3Part0061 q23x0f3Part0062 q23x0f3Part0063
    q23x0f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0067 : Tree := (.leaf [o23x684])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0068 : Tree := (.leaf [o23x684])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0069 : Tree := (.leaf [o23x496])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0070 : Tree := (.split [o23x148, o23x444, o23x672, o23x650,
    o23x340, o23x683, o23x92, o23x483, o23x654,
   o23x142, o23x450, o23x670, o23x681] q23x0f3Part0066 q23x0f3Part0067 q23x0f3Part0068
    q23x0f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0071 : Tree := (.split [o23x2, o23x640, o23x452, o23x156,
    o23x430, o23x36, o23x37, o23x674, o23x671, o23x137,
   o23x93, o23x643, o23x663, o23x651, o23x236, o23x675, o23x50, o23x237, o23x676, o23x163,
   o23x656, o23x518, o23x459, o23x677, o23x678, o23x657, o23x669, o23x649, o23x679, o23x146,
   o23x680, o23x653] q23x0f3Part0055 q23x0f3Part0060 q23x0f3Part0065 q23x0f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0072 : Tree := (.split [o23x215, o23x382, o23x426, o23x522,
    o23x242, o23x620, o23x132, o23x134,
    o23x201, o23x621, o23x622, o23x243, o23x623, o23x624, o23x191, o23x392, o23x625, o23x141,
    o23x97, o23x177, o23x100, o23x626, o23x627, o23x439, o23x628, o23x629, o23x630, o23x631,
    o23x632, o23x52, o23x145, o23x633, o23x634, o23x28, o23x287, o23x635, o23x636, o23x478,
    o23x637, o23x638, o23x244, o23x639] q23x0f3Part0012 q23x0f3Part0029 q23x0f3Part0050
    q23x0f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0073 : Tree := (.leaf [o23x32, o23x59])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0074 : Tree := (.leaf [o23x32,o23x59])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0075 : Tree := (.leaf [o23x32])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0077 : Tree := (.split [o23x2, o23x241, o23x200, o23x382,
    o23x35, o23x622,
   o23x191, o23x43, o23x439, o23x645, o23x362, o23x51] q23x0f3Part0073 q23x0f3Part0074
    q23x0f3Part0075 q23x0f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0078 : Tree := (.leaf [o23x439,o23x118])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0079 : Tree := (.leaf [o23x193,o23x178])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0080 : Tree := (.leaf [o23x193,o23x178])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0081 : Tree := (.leaf [o23x439])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0082 : Tree := (.split [o23x199,o23x32,o23x200,o23x43,o23x51]
    q23x0f3Part0078 q23x0f3Part0079 q23x0f3Part0080 q23x0f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0083 : Tree := (.leaf [o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0084 : Tree := (.leaf [o23x178,o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0085 : Tree := (.leaf [o23x51,o23x183])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0086 : Tree := (.leaf [o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0087 : Tree := (.split
    [o23x199,o23x32,o23x200,o23x439,o23x700] q23x0f3Part0083 q23x0f3Part0084 q23x0f3Part0085
    q23x0f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0088 : Tree := (.leaf [o23x645])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0089 : Tree := (.leaf [o23x32,o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0092 : Tree := (.split
    [o23x199,o23x2,o23x200,o23x191,o23x439,o23x362] q23x0f3Part0088 q23x0f3Part0089
    q23x0f3Part0090 q23x0f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0093 : Tree := (.split [o23x215, o23x80, o23x522, o23x127,
    o23x128, o23x7, o23x620, o23x132,
   o23x134, o23x84, o23x659, o23x641, o23x88, o23x41, o23x483, o23x234, o23x97, o23x98, o23x177,
   o23x697, o23x100, o23x214, o23x198, o23x45, o23x475, o23x698, o23x163, o23x153, o23x216,
   o23x517, o23x197, o23x25, o23x60, o23x699, o23x238, o23x62, o23x29, o23x187, o23x70, o23x72,
   o23x74, o23x76, o23x244, o23x147] q23x0f3Part0077 q23x0f3Part0082 q23x0f3Part0087
    q23x0f3Part0092)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0094 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0095 : Tree := (.leaf [o23x138,o23x205,o23x208])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0096 : Tree := (.leaf
    [o23x138,o23x697,o23x205,o23x208,o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0097 : Tree := (.leaf [o23x215,o23x697])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0098 : Tree := (.split [o23x129, o23x82, o23x35, o23x134,
    o23x43, o23x94, o23x214, o23x118] q23x0f3Part0094 q23x0f3Part0095 q23x0f3Part0096
    q23x0f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0099 : Tree := (.leaf [o23x35, o23x214])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0100 : Tree := (.leaf [o23x35,o23x209])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0101 : Tree := (.leaf [o23x215,o23x697])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0102 : Tree := (.leaf [o23x697,o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0103 : Tree := (.split [o23x129, o23x82, o23x134, o23x43,
    o23x138, o23x205, o23x206, o23x180, o23x208, o23x118,
   o23x186, o23x414] q23x0f3Part0099 q23x0f3Part0100 q23x0f3Part0101 q23x0f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0104 : Tree := (.leaf [o23x134,o23x96])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0105 : Tree := (.leaf [o23x134,o23x96])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0106 : Tree := (.leaf [o23x514,o23x702])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0107 : Tree := (.leaf [o23x514,o23x134,o23x702])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0108 : Tree := (.split
    [o23x215,o23x129,o23x697,o23x118,o23x186,o23x414] q23x0f3Part0104 q23x0f3Part0105
    q23x0f3Part0106 q23x0f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0109 : Tree := (.leaf [o23x214])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0110 : Tree := (.leaf [o23x702,o23x186])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0111 : Tree := (.leaf [o23x702])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0112 : Tree := (.leaf [o23x439,o23x702])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0113 : Tree := (.split
    [o23x215,o23x134,o23x697,o23x414,o23x29] q23x0f3Part0109 q23x0f3Part0110 q23x0f3Part0111
    q23x0f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0114 : Tree := (.split [o23x199, o23x32, o23x80, o23x200,
    o23x522, o23x127, o23x173, o23x128, o23x174, o23x337,
   o23x132, o23x84, o23x41, o23x583, o23x193, o23x98, o23x175, o23x100, o23x198, o23x46, o23x179,
   o23x195, o23x207, o23x590, o23x51, o23x475, o23x183, o23x153, o23x701, o23x699, o23x62]
    q23x0f3Part0098 q23x0f3Part0103 q23x0f3Part0108 q23x0f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0115 : Tree := (.leaf [o23x134,
   o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0116 : Tree := (.leaf [o23x134,o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0117 : Tree := (.leaf [o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0118 : Tree := (.leaf [o23x134])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0119 : Tree := (.split [o23x80, o23x659, o23x699, o23x705]
    q23x0f3Part0115 q23x0f3Part0116 q23x0f3Part0117 q23x0f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0120 : Tree := (.leaf [o23x80,o23x705])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0121 : Tree := (.leaf [o23x80,o23x186])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0122 : Tree := (.leaf [o23x386,o23x533,o23x518,o23x705])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0123 : Tree := (.leaf [o23x80,o23x386,o23x705])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0124 : Tree := (.split
    [o23x174,o23x178,o23x198,o23x51,o23x699] q23x0f3Part0120 q23x0f3Part0121 q23x0f3Part0122
    q23x0f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0125 : Tree := (.leaf [o23x80,o23x174,o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0126 : Tree := (.leaf [o23x174,o23x51])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0127 : Tree := (.leaf [o23x290,o23x51,o23x706])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0128 : Tree := (.leaf [o23x80,o23x659,o23x290])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0129 : Tree := (.split
    [o23x496,o23x386,o23x178,o23x533,o23x518,o23x705] q23x0f3Part0125 q23x0f3Part0126
    q23x0f3Part0127 q23x0f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0130 : Tree := (.leaf [o23x161])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0131 : Tree := (.leaf [o23x699])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0132 : Tree := (.leaf [o23x381])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0133 : Tree := (.leaf [o23x381])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0134 : Tree := (.split [o23x80,o23x386,o23x659,o23x705]
    q23x0f3Part0130 q23x0f3Part0131 q23x0f3Part0132 q23x0f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0135 : Tree := (.split [o23x215, o23x199, o23x32, o23x200,
    o23x127, o23x173, o23x514, o23x431, o23x499, o23x84,
   o23x697, o23x703, o23x628, o23x256, o23x702, o23x631, o23x153, o23x366, o23x704, o23x410,
   o23x520, o23x414, o23x62] q23x0f3Part0119 q23x0f3Part0124 q23x0f3Part0129
    q23x0f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0136 : Tree := (.leaf [o23x2])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0137 : Tree := (.leaf [o23x2,o23x32,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0138 : Tree := (.leaf [o23x32,o23x499,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0139 : Tree := (.leaf [o23x32,o23x520])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0140 : Tree := (.split [o23x335, o23x127, o23x132, o23x134,
    o23x214, o23x698, o23x699, o23x29] q23x0f3Part0136 q23x0f3Part0137 q23x0f3Part0138
    q23x0f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0141 : Tree := (.leaf [o23x214])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0142 : Tree := (.leaf [o23x214])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0144 : Tree := (.leaf [o23x214])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0145 : Tree := (.split
    [o23x32,o23x127,o23x134,o23x499,o23x175,o23x702,o23x520,o23x414] q23x0f3Part0141
    q23x0f3Part0142 q23x0f3Part0143 q23x0f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0146 : Tree := (.leaf [o23x134])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0147 : Tree := (.leaf [o23x386])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0148 : Tree := (.leaf [o23x381])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0149 : Tree := (.leaf [o23x381])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0150 : Tree := (.split
    [o23x32,o23x127,o23x514,o23x499,o23x707,o23x520,o23x414] q23x0f3Part0146 q23x0f3Part0147
    q23x0f3Part0148 q23x0f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0151 : Tree := (.leaf [o23x97])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0152 : Tree := (.leaf [o23x499])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0153 : Tree := (.leaf [o23x381,o23x708])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0154 : Tree := (.leaf [o23x381,o23x708])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0155 : Tree := (.split
    [o23x32,o23x335,o23x217,o23x514,o23x134,o23x432,o23x520] q23x0f3Part0151 q23x0f3Part0152
    q23x0f3Part0153 q23x0f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0156 : Tree := (.split [o23x215, o23x199, o23x80, o23x200,
    o23x522, o23x496, o23x620, o23x431, o23x659,
   o23x191, o23x234, o23x98, o23x697, o23x703, o23x439, o23x362, o23x161, o23x475, o23x62]
    q23x0f3Part0140 q23x0f3Part0145 q23x0f3Part0150 q23x0f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0157 : Tree := (.split [o23x79, o23x126, o23x213, o23x445,
    o23x204, o23x131, o23x662, o23x233, o23x660, o23x38,
   o23x243, o23x686, o23x687, o23x202, o23x446, o23x136, o23x137, o23x150, o23x192, o23x141,
   o23x266, o23x688, o23x626, o23x548, o23x142, o23x689, o23x690, o23x691, o23x692, o23x181,
   o23x236, o23x237, o23x115, o23x52, o23x116, o23x117, o23x693, o23x184, o23x185, o23x694,
   o23x120, o23x152, o23x661, o23x635, o23x695, o23x696, o23x638, o23x492, o23x239, o23x75,
   o23x443] q23x0f3Part0093 q23x0f3Part0114 q23x0f3Part0135 q23x0f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0158 : Tree := (.leaf [o23x80, o23x659])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0159 : Tree := (.leaf [o23x80,o23x217])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0160 : Tree := (.leaf [o23x217])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0161 : Tree := (.leaf [o23x399])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0162 : Tree := (.split [o23x200, o23x33, o23x430, o23x132,
    o23x499, o23x233, o23x236] q23x0f3Part0158 q23x0f3Part0159 q23x0f3Part0160
    q23x0f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0163 : Tree := (.leaf [o23x80])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0164 : Tree := (.leaf [o23x80])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0165 : Tree := (.leaf [o23x84])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0166 : Tree := (.leaf [o23x430])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0167 : Tree := (.split
    [o23x200,o23x427,o23x217,o23x233,o23x686,o23x236,o23x116] q23x0f3Part0163 q23x0f3Part0164
    q23x0f3Part0165 q23x0f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0168 : Tree := (.leaf [o23x497])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0170 : Tree := (.leaf [o23x497])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0171 : Tree := (.leaf [o23x497])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0172 : Tree := (.split
    [o23x200,o23x427,o23x430,o23x217,o23x176,o23x236,o23x116,o23x724] q23x0f3Part0168
    q23x0f3Part0169 q23x0f3Part0170 q23x0f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0173 : Tree := (.leaf [o23x200,
   o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0174 : Tree := (.leaf [o23x200,o23x217,o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0175 : Tree := (.leaf [o23x305,o23x200,o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0176 : Tree := (.leaf [o23x305])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0177 : Tree := (.split [o23x33, o23x427, o23x430, o23x386,
    o23x497, o23x725, o23x326, o23x726] q23x0f3Part0173 q23x0f3Part0174 q23x0f3Part0175
    q23x0f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0178 : Tree := (.split [o23x215, o23x199, o23x32, o23x381,
    o23x242, o23x213, o23x131,
   o23x708, o23x665, o23x483, o23x141, o23x398, o23x722, o23x626, o23x142, o23x723, o23x366,
   o23x458, o23x184] q23x0f3Part0162 q23x0f3Part0167 q23x0f3Part0172 q23x0f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0179 : Tree := (.leaf [o23x80])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0180 : Tree := (.leaf [o23x80])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0181 : Tree := (.leaf [o23x725])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0182 : Tree := (.leaf [o23x725])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0183 : Tree := (.split [o23x381, o23x708, o23x84, o23x728]
    q23x0f3Part0179 q23x0f3Part0180 q23x0f3Part0181 q23x0f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0184 : Tree := (.leaf [o23x381,o23x708,o23x178])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0185 : Tree := (.leaf [o23x178,o23x704,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0186 : Tree := (.leaf [o23x129,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0187 : Tree := (.leaf [o23x381,o23x129,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0188 : Tree := (.split
    [o23x213,o23x84,o23x290,o23x256,o23x237,o23x728] q23x0f3Part0184 q23x0f3Part0185
    q23x0f3Part0186 q23x0f3Part0187)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0189 : Tree := (.leaf [o23x381,o23x84,o23x728])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0190 : Tree := (.leaf [o23x84,o23x256,o23x237,o23x728])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0191 : Tree := (.leaf [o23x381,o23x473])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0192 : Tree := (.leaf [o23x381,o23x728])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0193 : Tree := (.split
    [o23x129,o23x487,o23x290,o23x725,o23x370] q23x0f3Part0189 q23x0f3Part0190 q23x0f3Part0191
    q23x0f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0194 : Tree := (.leaf [o23x430])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0195 : Tree := (.leaf [o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0196 : Tree := (.leaf [o23x430,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0197 : Tree := (.leaf [o23x430,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0198 : Tree := (.split [o23x381,o23x708,o23x728,o23x725]
    q23x0f3Part0194 q23x0f3Part0195 q23x0f3Part0196 q23x0f3Part0197)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0199 : Tree := (.split [o23x215, o23x199, o23x32, o23x200,
    o23x427, o23x128, o23x131, o23x217, o23x386,
   o23x233, o23x722, o23x626, o23x236, o23x115, o23x116, o23x366, o23x724, o23x533, o23x727,
   o23x449, o23x661, o23x62, o23x706] q23x0f3Part0183 q23x0f3Part0188 q23x0f3Part0193
    q23x0f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0200 : Tree := (.leaf [o23x142,
   o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0201 : Tree := (.leaf [o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0202 : Tree := (.leaf [o23x473,o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0203 : Tree := (.leaf [o23x497])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0204 : Tree := (.split [o23x199, o23x430, o23x722, o23x116,
    o23x326] q23x0f3Part0200 q23x0f3Part0201 q23x0f3Part0202 q23x0f3Part0203)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0205 : Tree := (.leaf [o23x430,o23x233,o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0206 : Tree := (.leaf [o23x233,o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0207 : Tree := (.leaf [o23x430,o23x397])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0208 : Tree := (.leaf [o23x430,o23x397])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0209 : Tree := (.split
    [o23x199,o23x174,o23x722,o23x473,o23x116,o23x416] q23x0f3Part0205 q23x0f3Part0206
    q23x0f3Part0207 q23x0f3Part0208)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0210 : Tree := (.leaf [o23x722, o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0211 : Tree := (.leaf [o23x199,o23x722])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0212 : Tree := (.leaf [o23x338,o23x493])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0213 : Tree := (.leaf [o23x338,o23x497])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0214 : Tree := (.split [o23x174, o23x430, o23x389, o23x342,
    o23x434, o23x473, o23x116, o23x123, o23x416,
   o23x491, o23x478, o23x492] q23x0f3Part0210 q23x0f3Part0211 q23x0f3Part0212
    q23x0f3Part0213)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0215 : Tree := (.leaf [o23x199, o23x722])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0216 : Tree := (.leaf
    [o23x434,o23x722,o23x723,o23x123,o23x492])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0217 : Tree := (.leaf [o23x434,o23x123,o23x492])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0218 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0219 : Tree := (.split [o23x174, o23x430, o23x338, o23x389,
    o23x342, o23x390, o23x497, o23x416] q23x0f3Part0215 q23x0f3Part0216 q23x0f3Part0217
    q23x0f3Part0218)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0220 : Tree := (.split [o23x215, o23x32, o23x381, o23x200,
    o23x242, o23x427, o23x173, o23x128, o23x129,
   o23x386, o23x432, o23x38, o23x482, o23x344, o23x592, o23x176, o23x398, o23x402, o23x487,
   o23x729, o23x725, o23x366, o23x370, o23x184, o23x449, o23x476, o23x152, o23x376, o23x479,
   o23x76, o23x616] q23x0f3Part0204 q23x0f3Part0209 q23x0f3Part0214 q23x0f3Part0219)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0223 : Tree := (.leaf [o23x200,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0224 : Tree := (.leaf [o23x731])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0225 : Tree := (.split [o23x215, o23x305, o23x32, o23x483,
   o23x142, o23x723] q23x0f3Part0221 q23x0f3Part0222 q23x0f3Part0223 q23x0f3Part0224)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0226 : Tree := (.leaf [o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0227 : Tree := (.leaf [o23x236,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0228 : Tree := (.leaf [o23x290,o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0229 : Tree := (.leaf [o23x370])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0230 : Tree := (.split
    [o23x215,o23x32,o23x200,o23x142,o23x732] q23x0f3Part0226 q23x0f3Part0227 q23x0f3Part0228
    q23x0f3Part0229)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0231 : Tree := (.leaf [o23x142])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0232 : Tree := (.leaf [o23x482,o23x290])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0233 : Tree := (.leaf [o23x482,o23x290])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0234 : Tree := (.leaf [o23x142,o23x359])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0235 : Tree := (.split
    [o23x215,o23x32,o23x200,o23x342,o23x370] q23x0f3Part0231 q23x0f3Part0232 q23x0f3Part0233
    q23x0f3Part0234)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0237 : Tree := (.leaf [o23x200])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0238 : Tree := (.leaf [o23x200,o23x359])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0239 : Tree := (.leaf [o23x200,o23x359])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0240 : Tree := (.split [o23x305, o23x79, o23x32, o23x521,
    o23x733, o23x338, o23x342, o23x483, o23x142, o23x370,
   o23x58, o23x731] q23x0f3Part0236 q23x0f3Part0237 q23x0f3Part0238 q23x0f3Part0239)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0241 : Tree := (.split [o23x199, o23x381, o23x242, o23x427,
    o23x173, o23x730, o23x385, o23x430, o23x386,
   o23x708, o23x310, o23x432, o23x665, o23x191, o23x344, o23x141, o23x398, o23x399, o23x722,
   o23x468, o23x402, o23x497, o23x347, o23x487, o23x348, o23x471, o23x354, o23x356, o23x440,
   o23x195, o23x207, o23x360, o23x323, o23x484, o23x725, o23x366, o23x517, o23x326, o23x184,
   o23x726, o23x449, o23x459, o23x498, o23x238] q23x0f3Part0225 q23x0f3Part0230
    q23x0f3Part0235 q23x0f3Part0240)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0242 : Tree := (.split [o23x382, o23x426, o23x496, o23x709,
    o23x204, o23x337, o23x514, o23x431, o23x710,
   o23x149, o23x243, o23x481, o23x437, o23x438, o23x446, o23x489, o23x150, o23x707, o23x711,
   o23x234, o23x544, o23x712, o23x703, o23x275, o23x439, o23x205, o23x713, o23x714, o23x715,
   o23x716, o23x515, o23x357, o23x143, o23x447, o23x628, o23x407, o23x474, o23x717, o23x475,
   o23x518, o23x410, o23x520, o23x374, o23x414, o23x718, o23x415, o23x636, o23x719, o23x720,
   o23x229, o23x721] q23x0f3Part0178 q23x0f3Part0199 q23x0f3Part0220 q23x0f3Part0241)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0243 : Tree := (.leaf [o23x213])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0244 : Tree := (.leaf [o23x676])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0245 : Tree := (.leaf [o23x676])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0246 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0247 : Tree := (.split [o23x148, o23x444, o23x640,
   o23x750, o23x751, o23x36, o23x685, o23x191, o23x394, o23x439, o23x752, o23x753, o23x154]
    q23x0f3Part0243 q23x0f3Part0244 q23x0f3Part0245 q23x0f3Part0246)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0248 : Tree := (.leaf [o23x215, o23x685, o23x654])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0249 : Tree := (.leaf [o23x215,o23x131,o23x431])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0250 : Tree := (.leaf [o23x381,o23x131,o23x431,o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0251 : Tree := (.leaf [o23x750,o23x685])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0252 : Tree := (.split [o23x148, o23x444, o23x640, o23x730,
    o23x751, o23x36, o23x191, o23x394, o23x439,
   o23x752, o23x753, o23x236, o23x676, o23x154] q23x0f3Part0248 q23x0f3Part0249
    q23x0f3Part0250 q23x0f3Part0251)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0253 : Tree := (.leaf [o23x148, o23x750])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0254 : Tree := (.leaf [o23x148,o23x131,o23x431,o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0255 : Tree := (.leaf [o23x750,o23x431,o23x310,o23x438])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0256 : Tree := (.leaf [o23x148,o23x750,o23x310,o23x441])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0257 : Tree := (.split [o23x381, o23x521, o23x730, o23x514,
    o23x191, o23x394, o23x487, o23x752, o23x447,
   o23x755, o23x756, o23x754, o23x731] q23x0f3Part0253 q23x0f3Part0254 q23x0f3Part0255
    q23x0f3Part0256)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0258 : Tree := (.leaf [o23x751, o23x439])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0259 : Tree := (.leaf [o23x730,o23x514])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0260 : Tree := (.leaf
    [o23x381,o23x730,o23x310,o23x447,o23x441])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0261 : Tree := (.leaf [o23x514,o23x758,o23x441])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0262 : Tree := (.split [o23x148, o23x521, o23x640, o23x750,
    o23x757, o23x685, o23x394, o23x487, o23x406,
   o23x753] q23x0f3Part0258 q23x0f3Part0259 q23x0f3Part0260 q23x0f3Part0261)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0263 : Tree := (.split [o23x305, o23x672, o23x452, o23x156,
    o23x339, o23x340,
   o23x134, o23x674, o23x624, o23x437, o23x392, o23x740, o23x643, o23x627, o23x212, o23x741,
   o23x742, o23x743, o23x744, o23x745, o23x673, o23x746, o23x747, o23x237, o23x163, o23x518,
   o23x459, o23x684, o23x748, o23x371, o23x520, o23x749] q23x0f3Part0247 q23x0f3Part0252
    q23x0f3Part0257 q23x0f3Part0262)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0264 : Tree := (.leaf [o23x305, o23x148, o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0265 : Tree := (.leaf
    [o23x305,o23x45,o23x236,o23x723,o23x678])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0266 : Tree := (.leaf [o23x305,o23x723,o23x326])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0267 : Tree := (.leaf [o23x305,o23x148,o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0268 : Tree := (.split [o23x215, o23x521, o23x672,
   o23x640, o23x134, o23x347] q23x0f3Part0264 q23x0f3Part0265 q23x0f3Part0266
    q23x0f3Part0267)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0269 : Tree := (.leaf [o23x200, o23x672,
   o23x640, o23x236])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0270 : Tree := (.leaf [o23x80,o23x200,o23x98,o23x177])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0271 : Tree := (.leaf [o23x200,o23x236,o23x725,o23x366])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0272 : Tree := (.leaf [o23x305,o23x177,o23x326])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0273 : Tree := (.split [o23x215, o23x32, o23x708, o23x514,
    o23x134, o23x398, o23x723] q23x0f3Part0269 q23x0f3Part0270 q23x0f3Part0271
    q23x0f3Part0272)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0274 : Tree := (.leaf [o23x731])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0275 : Tree := (.leaf [o23x415])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0276 : Tree := (.leaf [o23x415])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0277 : Tree := (.leaf [o23x731,o23x415])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0278 : Tree := (.split
    [o23x215,o23x305,o23x32,o23x708,o23x723,o23x326] q23x0f3Part0274 q23x0f3Part0275
    q23x0f3Part0276 q23x0f3Part0277)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0279 : Tree := (.leaf [o23x215, o23x134, o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0280 : Tree := (.leaf [o23x215,o23x134,o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0281 : Tree := (.leaf [o23x215,o23x723,o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0282 : Tree := (.leaf [o23x134,o23x441,o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0283 : Tree := (.split [o23x305, o23x521, o23x672, o23x708,
    o23x514, o23x624, o23x740, o23x394, o23x347,
   o23x487, o23x323, o23x368, o23x326, o23x731, o23x520] q23x0f3Part0279 q23x0f3Part0280
    q23x0f3Part0281 q23x0f3Part0282)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0284 : Tree := (.split [o23x381, o23x452, o23x496, o23x730,
    o23x709, o23x131, o23x620, o23x431, o23x437,
   o23x191, o23x345, o23x625, o23x627, o23x439, o23x212, o23x741, o23x743, o23x752, o23x745,
   o23x628, o23x474, o23x518, o23x759, o23x760, o23x185] q23x0f3Part0268 q23x0f3Part0273
    q23x0f3Part0278 q23x0f3Part0283)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0285 : Tree := (.leaf [o23x624, o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0286 : Tree := (.leaf [o23x624,o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0287 : Tree := (.leaf [o23x386,o23x351,o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0288 : Tree := (.leaf [o23x750,o23x624,o23x754])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0289 : Tree := (.split [o23x672, o23x709, o23x338, o23x394,
    o23x745, o23x628,
   o23x518] q23x0f3Part0285 q23x0f3Part0286 q23x0f3Part0287 q23x0f3Part0288)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0290 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0291 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0292 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0293 : Tree := (.leaf [o23x348])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0294 : Tree := (.split [o23x213, o23x709, o23x337, o23x131,
    o23x386, o23x710, o23x628, o23x723, o23x518,
   o23x415] q23x0f3Part0290 q23x0f3Part0291 q23x0f3Part0292 q23x0f3Part0293)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0296 : Tree := (.leaf [o23x628,o23x58])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0297 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0298 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0299 : Tree := (.split
    [o23x709,o23x337,o23x338,o23x386,o23x342,o23x348,o23x207,o23x518] q23x0f3Part0295
    q23x0f3Part0296 q23x0f3Part0297 q23x0f3Part0298)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0300 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0301 : Tree := (.split [o23x305, o23x381, o23x521, o23x496,
    o23x730, o23x308, o23x708, o23x514, o23x431,
   o23x310, o23x761, o23x481, o23x390, o23x435, o23x438, o23x191, o23x497, o23x627, o23x347,
   o23x487, o23x439, o23x743, o23x440, o23x447, o23x323, o23x474, o23x368, o23x326, o23x441,
   o23x459, o23x731, o23x520] q23x0f3Part0289 q23x0f3Part0294 q23x0f3Part0299
    q23x0f3Part0300)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0302 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0303 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0304 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0305 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0306 : Tree := (.split [o23x750, o23x134, o23x685, o23x627,
    o23x745, o23x747, o23x749] q23x0f3Part0302 q23x0f3Part0303 q23x0f3Part0304
    q23x0f3Part0305)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0307 : Tree := (.leaf [o23x156,o23x134])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0308 : Tree := (.leaf [o23x134,o23x438])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0309 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0310 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0311 : Tree := (.split
    [o23x750,o23x308,o23x627,o23x440,o23x745,o23x754] q23x0f3Part0307 q23x0f3Part0308
    q23x0f3Part0309 q23x0f3Part0310)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0312 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0313 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0314 : Tree := (.split [o23x305, o23x381, o23x521, o23x672,
    o23x452, o23x496, o23x730, o23x338, o23x339,
   o23x514, o23x340, o23x310, o23x481, o23x623, o23x674, o23x394, o23x487, o23x743, o23x406,
   o23x447, o23x762, o23x755, o23x756, o23x368, o23x441, o23x518, o23x459, o23x731, o23x763,
   o23x520] q23x0f3Part0306 q23x0f3Part0311 q23x0f3Part0312 q23x0f3Part0313)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0315 : Tree := (.split [o23x199, o23x79, o23x126, o23x522,
    o23x242, o23x734, o23x204, o23x733, o23x430,
   o23x488, o23x432, o23x665, o23x666, o23x93, o23x483, o23x642, o23x663, o23x234, o23x399,
   o23x468, o23x703, o23x402, o23x651, o23x142, o23x713, o23x716, o23x690, o23x735, o23x180,
   o23x195, o23x736, o23x322, o23x629, o23x737, o23x562, o23x727, o23x738, o23x739, o23x633,
   o23x661, o23x374, o23x442] q23x0f3Part0263 q23x0f3Part0284 q23x0f3Part0301
    q23x0f3Part0314)
/-- Generated certificate helper. -/
noncomputable def q23x0f3Part0316 : Tree := (.split [] q23x0f3Part0072 q23x0f3Part0157
    q23x0f3Part0242 q23x0f3Part0315)

/-- Generated certificate tree. -/
noncomputable def q23x0f3 : Tree := q23x0f3Part0316
theorem okq23x0f3 : (covered 23 dirs23 (0, 1, 3) (0, -1, 0) (1, 0, 1) q23x0f3 |||
  (sunMask% [
      "400000008z96/28z12/4000002z139/4z130/200200008z129/2z344/200000002z257/4z279/4",
      "8z50/8z85/4z334/10000820004z1253/401az17/34z18/8000001300000800020000000004z42",
      "/80000111044z22/8z14/2z24/180000010121208000100004948z17/90000000180000000102z",
      "82/102cz28/58z16/2z80/10200001008z28/1z188/440082z16/1z26/100008z14/400014011z",
      "10/8z34/11089610000200000442000000300000012z12/30000005z19/4z11/1z13/1012009z1",
      "18/9z34/4z25/2z132/1000000000400100008z477/1z326/40000800008z47/44z10/8z12/4z1",
      "23/40002z372/az105/4z139/1z124/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
