/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x0f3` for the tripleq17x0face3 case. -/
noncomputable def q17x0f3Part0000 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0001 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0002 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0003 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0004 : Tree := (.leaf [o17x330])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0005 : Tree := (.leaf [o17x481,o17x330,o17x482])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0006 : Tree := (.split
    [o17x479,o17x327,o17x480,o17x355,o17x102,o17x179,o17x338] q17x0f3Part0002 q17x0f3Part0003
    q17x0f3Part0004 q17x0f3Part0005)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0007 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0008 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0009 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0010 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0011 : Tree := (.split
    [o17x479,o17x327,o17x6,o17x480,o17x355,o17x482] q17x0f3Part0007 q17x0f3Part0008
    q17x0f3Part0009 q17x0f3Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0012 : Tree := (.split [o17x2, o17x191, o17x68, o17x96,
    o17x98, o17x264, o17x471, o17x196, o17x472, o17x473,
    o17x474, o17x13, o17x475, o17x476, o17x477, o17x50, o17x188, o17x110, o17x478] q17x0f3Part0000
    q17x0f3Part0001 q17x0f3Part0006 q17x0f3Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0013 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0014 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0015 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0016 : Tree := (.leaf [o17x173,o17x487])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0017 : Tree := (.leaf [o17x13])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0018 : Tree := (.split
    [o17x32,o17x104,o17x79,o17x15,o17x49,o17x55] q17x0f3Part0014 q17x0f3Part0015
    q17x0f3Part0016 q17x0f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0019 : Tree := (.leaf [o17x15,o17x189])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0020 : Tree := (.leaf [o17x159,o17x133,o17x15,o17x49])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0021 : Tree := (.leaf [o17x159,o17x133,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0022 : Tree := (.leaf [o17x159,o17x330,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0023 : Tree := (.split [o17x357,o17x487,o17x368]
    q17x0f3Part0019 q17x0f3Part0020 q17x0f3Part0021 q17x0f3Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0024 : Tree := (.leaf [o17x327,o17x6,o17x472])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0025 : Tree := (.leaf [o17x6,o17x472])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0026 : Tree := (.leaf [o17x327,o17x330])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0027 : Tree := (.leaf [o17x327,o17x330,o17x320])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0028 : Tree := (.split
    [o17x471,o17x357,o17x473,o17x13,o17x476,o17x189] q17x0f3Part0024 q17x0f3Part0025
    q17x0f3Part0026 q17x0f3Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0029 : Tree := (.split [o17x2, o17x191, o17x68, o17x96,
    o17x152, o17x98, o17x264, o17x167, o17x355, o17x483,
   o17x474, o17x102, o17x78, o17x484, o17x50, o17x188, o17x110, o17x485, o17x486] q17x0f3Part0013
    q17x0f3Part0018 q17x0f3Part0023 q17x0f3Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0030 : Tree := (.leaf [o17x473, o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0031 : Tree := (.leaf [o17x159,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0032 : Tree := (.leaf [o17x159,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0033 : Tree := (.leaf [o17x159,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0034 : Tree := (.split [o17x2,
   o17x191, o17x38, o17x309, o17x50, o17x320] q17x0f3Part0030 q17x0f3Part0031 q17x0f3Part0032
    q17x0f3Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0039 : Tree := (.split
    [o17x159,o17x2,o17x191,o17x38,o17x309,o17x110] q17x0f3Part0035 q17x0f3Part0036
    q17x0f3Part0037 q17x0f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0040 : Tree := (.leaf [o17x2,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0041 : Tree := (.leaf [o17x30,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0042 : Tree := (.leaf [o17x30,o17x387])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0043 : Tree := (.leaf [o17x30,o17x387])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0044 : Tree := (.split
    [o17x159,o17x262,o17x309,o17x492,o17x493,o17x287] q17x0f3Part0040 q17x0f3Part0041
    q17x0f3Part0042 q17x0f3Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0045 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0046 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0047 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0048 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0049 : Tree := (.split
    [o17x159,o17x191,o17x266,o17x99,o17x494,o17x495,o17x320] q17x0f3Part0045 q17x0f3Part0046
    q17x0f3Part0047 q17x0f3Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0050 : Tree := (.split [o17x68, o17x152, o17x98, o17x327,
    o17x264, o17x330, o17x167, o17x355, o17x357, o17x489,
   o17x484, o17x107, o17x488, o17x188, o17x490, o17x179, o17x491, o17x485] q17x0f3Part0034
    q17x0f3Part0039 q17x0f3Part0044 q17x0f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0051 : Tree := (.leaf [o17x34, o17x498])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0052 : Tree := (.leaf [o17x68,o17x34])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0053 : Tree := (.leaf [o17x499])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0054 : Tree := (.leaf [o17x499])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0055 : Tree := (.split [o17x191, o17x339, o17x473, o17x482,
    o17x110] q17x0f3Part0051 q17x0f3Part0052 q17x0f3Part0053 q17x0f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0056 : Tree := (.leaf [o17x339,o17x482,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0057 : Tree := (.leaf [o17x309,o17x179])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0058 : Tree := (.leaf [o17x482,o17x179])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0059 : Tree := (.leaf [o17x339,o17x482,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0060 : Tree := (.split [o17x191,o17x68,o17x473]
    q17x0f3Part0056 q17x0f3Part0057 q17x0f3Part0058 q17x0f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0061 : Tree := (.leaf [o17x473])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0062 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0063 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0064 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0065 : Tree := (.split [o17x113,o17x339,o17x499,o17x482]
    q17x0f3Part0061 q17x0f3Part0062 q17x0f3Part0063 q17x0f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0066 : Tree := (.leaf [o17x473,o17x501,o17x110,o17x502])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0067 : Tree := (.leaf [o17x473,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0068 : Tree := (.leaf [o17x387,o17x501,o17x503,o17x374])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0069 : Tree := (.leaf [o17x387,o17x501,o17x503,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0070 : Tree := (.split
    [o17x113,o17x339,o17x499,o17x482,o17x500] q17x0f3Part0066 q17x0f3Part0067 q17x0f3Part0068
    q17x0f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0071 : Tree := (.split [o17x2, o17x479, o17x98, o17x327,
    o17x264, o17x481, o17x99, o17x329, o17x330, o17x472,
   o17x355, o17x357, o17x38, o17x13, o17x475, o17x484, o17x390, o17x496, o17x50, o17x497,
   o17x284, o17x320, o17x491] q17x0f3Part0055 q17x0f3Part0060 q17x0f3Part0065
    q17x0f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0072 : Tree := (.split [o17x172, o17x301, o17x324, o17x457,
    o17x31, o17x187, o17x100, o17x33,
    o17x458, o17x356, o17x370, o17x459, o17x460, o17x461, o17x76, o17x361, o17x332, o17x462,
    o17x463, o17x464, o17x465, o17x466, o17x467, o17x468, o17x469, o17x386, o17x470]
    q17x0f3Part0012 q17x0f3Part0029 q17x0f3Part0050 q17x0f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0073 : Tree := (.leaf [o17x30, o17x264, o17x475])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0074 : Tree := (.leaf [o17x30,o17x101])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0075 : Tree := (.leaf [o17x159,o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0076 : Tree := (.leaf [o17x159,o17x264,o17x487])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0077 : Tree := (.split [o17x2, o17x191, o17x262, o17x301,
    o17x32, o17x173,
   o17x332, o17x15, o17x49, o17x55, o17x188, o17x189] q17x0f3Part0073 q17x0f3Part0074
    q17x0f3Part0075 q17x0f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0078 : Tree := (.leaf [o17x188])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0079 : Tree := (.leaf [o17x91])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0080 : Tree := (.leaf [o17x264])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0081 : Tree := (.leaf [o17x264])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0082 : Tree := (.split
    [o17x159,o17x30,o17x262,o17x32,o17x489,o17x143] q17x0f3Part0078 q17x0f3Part0079
    q17x0f3Part0080 q17x0f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0083 : Tree := (.leaf
    [o17x159,o17x30,o17x262,o17x264,o17x489,o17x143,o17x512])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0084 : Tree := (.leaf [o17x49])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0085 : Tree := (.leaf [o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0086 : Tree := (.leaf [o17x136])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0087 : Tree := (.leaf [o17x136])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0088 : Tree := (.split
    [o17x159,o17x2,o17x262,o17x264,o17x357,o17x489,o17x332,o17x512,o17x188] q17x0f3Part0084
    q17x0f3Part0085 q17x0f3Part0086 q17x0f3Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0089 : Tree := (.split [o17x172, o17x68, o17x96, o17x457,
    o17x99, o17x33, o17x192, o17x355,
   o17x483, o17x134, o17x460, o17x38, o17x77, o17x142, o17x39, o17x78, o17x50, o17x51, o17x90,
   o17x110, o17x115, o17x63, o17x160] q17x0f3Part0077 q17x0f3Part0082 q17x0f3Part0083
    q17x0f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0090 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0091 : Tree := (.leaf [o17x55])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0092 : Tree := (.leaf [o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0093 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0094 : Tree := (.split [o17x91] q17x0f3Part0090
    q17x0f3Part0091 q17x0f3Part0092 q17x0f3Part0093)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0096 : Tree := (.leaf [o17x166])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0097 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0099 : Tree := (.split [o17x164,o17x91] q17x0f3Part0095
    q17x0f3Part0096 q17x0f3Part0097 q17x0f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0100 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0101 : Tree := (.leaf [o17x91])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0102 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0103 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0104 : Tree := (.split [o17x172] q17x0f3Part0100
    q17x0f3Part0101 q17x0f3Part0102 q17x0f3Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0105 : Tree := (.leaf [o17x172,o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0106 : Tree := (.split [o17x159, o17x30, o17x68, o17x262,
    o17x96, o17x131, o17x98, o17x161, o17x162, o17x513,
   o17x132, o17x33, o17x192, o17x135, o17x163, o17x38, o17x139, o17x141, o17x39, o17x143, o17x42,
   o17x49, o17x512, o17x90, o17x57] q17x0f3Part0094 q17x0f3Part0099 q17x0f3Part0104
    q17x0f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0107 : Tree := (.leaf [o17x68, o17x143,
   o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0108 : Tree := (.leaf
    [o17x166,o17x38,o17x143,o17x49,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0109 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0110 : Tree := (.leaf [o17x49,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0111 : Tree := (.leaf [o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0112 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0113 : Tree := (.split [o17x97,o17x493] q17x0f3Part0109
    q17x0f3Part0110 q17x0f3Part0111 q17x0f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0114 : Tree := (.leaf [o17x68,o17x493,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0115 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x131, o17x161, o17x514, o17x34, o17x139, o17x141,
   o17x78, o17x390, o17x512, o17x51, o17x164, o17x515, o17x516] q17x0f3Part0107 q17x0f3Part0108
    q17x0f3Part0113 q17x0f3Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0116 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0117 : Tree := (.leaf [o17x2,o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0118 : Tree := (.leaf [o17x161])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0119 : Tree := (.leaf [o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0120 : Tree := (.split [o17x33, o17x39, o17x332, o17x466]
    q17x0f3Part0116 q17x0f3Part0117 q17x0f3Part0118 q17x0f3Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0121 : Tree := (.leaf [o17x39,o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0122 : Tree := (.leaf [o17x39,o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0123 : Tree := (.leaf [o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0124 : Tree := (.leaf [o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0125 : Tree := (.split [o17x30,o17x161] q17x0f3Part0121
    q17x0f3Part0122 q17x0f3Part0123 q17x0f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0126 : Tree := (.leaf [o17x327,o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0127 : Tree := (.leaf [o17x471,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0128 : Tree := (.leaf [o17x327,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0129 : Tree := (.leaf [o17x327,o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0130 : Tree := (.split [o17x30,o17x161] q17x0f3Part0126
    q17x0f3Part0127 q17x0f3Part0128 q17x0f3Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0135 : Tree := (.split [o17x30,o17x327,o17x161]
    q17x0f3Part0131 q17x0f3Part0132 q17x0f3Part0133 q17x0f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0136 : Tree := (.split [o17x172, o17x159, o17x68, o17x262,
    o17x369, o17x264, o17x136, o17x460, o17x357,
   o17x489, o17x76, o17x78, o17x464, o17x512, o17x51, o17x488, o17x188, o17x490, o17x110]
    q17x0f3Part0120 q17x0f3Part0125 q17x0f3Part0130 q17x0f3Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0137 : Tree := (.split [o17x67, o17x94, o17x152, o17x504,
    o17x114, o17x133, o17x505, o17x100, o17x506, o17x137,
   o17x138, o17x155, o17x140, o17x309, o17x507, o17x363, o17x158, o17x508, o17x48, o17x107,
   o17x492, o17x206, o17x509, o17x165, o17x510, o17x108, o17x511, o17x147, o17x149, o17x150,
   o17x368, o17x386] q17x0f3Part0089 q17x0f3Part0106 q17x0f3Part0115 q17x0f3Part0136)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0142 : Tree := (.split [o17x262, o17x114, o17x98]
    q17x0f3Part0138 q17x0f3Part0139 q17x0f3Part0140 q17x0f3Part0141)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0143 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0144 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0145 : Tree := (.leaf [o17x505,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0146 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0147 : Tree := (.split [o17x262,o17x114] q17x0f3Part0143
    q17x0f3Part0144 q17x0f3Part0145 q17x0f3Part0146)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0148 : Tree := (.leaf [o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0149 : Tree := (.leaf [o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0150 : Tree := (.leaf [o17x271,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0151 : Tree := (.leaf [o17x271,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0152 : Tree := (.split [o17x262,o17x114] q17x0f3Part0148
    q17x0f3Part0149 q17x0f3Part0150 q17x0f3Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0153 : Tree := (.leaf [o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0154 : Tree := (.leaf [o17x114])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0155 : Tree := (.leaf [o17x234,o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0156 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0157 : Tree := (.split [o17x266,o17x271,o17x105,o17x523]
    q17x0f3Part0153 q17x0f3Part0154 q17x0f3Part0155 q17x0f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0158 : Tree := (.split [o17x172, o17x159, o17x30, o17x300,
    o17x152, o17x31,
   o17x519, o17x358, o17x520, o17x137, o17x307, o17x309, o17x462, o17x390, o17x492, o17x336,
   o17x521, o17x522, o17x287] q17x0f3Part0142 q17x0f3Part0147 q17x0f3Part0152
    q17x0f3Part0157)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0159 : Tree := (.leaf [o17x300, o17x462,
   o17x390])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0160 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0161 : Tree := (.leaf [o17x34])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0162 : Tree := (.leaf [o17x501,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0163 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0164 : Tree := (.split [o17x131,o17x511] q17x0f3Part0160
    q17x0f3Part0161 q17x0f3Part0162 q17x0f3Part0163)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0165 : Tree := (.leaf
    [o17x127,o17x268,o17x362,o17x336,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0166 : Tree := (.leaf [o17x300,o17x362,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0167 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x97, o17x504, o17x114, o17x265, o17x153, o17x360,
   o17x309, o17x524, o17x525, o17x522, o17x188, o17x287, o17x186] q17x0f3Part0159
    q17x0f3Part0164 q17x0f3Part0165 q17x0f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0168 : Tree := (.leaf [o17x159, o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0169 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0170 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0171 : Tree := (.leaf [o17x312])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0172 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0173 : Tree := (.split [o17x159] q17x0f3Part0169
    q17x0f3Part0170 q17x0f3Part0171 q17x0f3Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0175 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0176 : Tree := (.leaf [o17x127])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0178 : Tree := (.split [o17x312,o17x186] q17x0f3Part0174
    q17x0f3Part0175 q17x0f3Part0176 q17x0f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0179 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0180 : Tree := (.leaf [o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0181 : Tree := (.leaf [o17x279])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0182 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0183 : Tree := (.split [o17x312] q17x0f3Part0179
    q17x0f3Part0180 q17x0f3Part0181 q17x0f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0184 : Tree := (.split [o17x172, o17x30, o17x300, o17x262,
    o17x325, o17x97, o17x114, o17x327, o17x266, o17x133,
   o17x167, o17x506, o17x355, o17x268, o17x153, o17x359, o17x72, o17x360, o17x271, o17x362,
   o17x525, o17x336, o17x281, o17x522, o17x319, o17x296] q17x0f3Part0168 q17x0f3Part0173
    q17x0f3Part0178 q17x0f3Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0185 : Tree := (.leaf [o17x358])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0186 : Tree := (.leaf [o17x358])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0187 : Tree := (.leaf [o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0188 : Tree := (.leaf [o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0189 : Tree := (.split [o17x172, o17x234, o17x30, o17x31,
    o17x519,
   o17x137, o17x105, o17x390] q17x0f3Part0185 q17x0f3Part0186 q17x0f3Part0187
    q17x0f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0190 : Tree := (.leaf
    [o17x172,o17x30,o17x262,o17x31,o17x519,o17x362,o17x522])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0191 : Tree := (.leaf [o17x31])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0192 : Tree := (.leaf [o17x31])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0193 : Tree := (.leaf [o17x312])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0194 : Tree := (.leaf [o17x390])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0195 : Tree := (.split
    [o17x172,o17x30,o17x262,o17x263,o17x519,o17x362] q17x0f3Part0191 q17x0f3Part0192
    q17x0f3Part0193 q17x0f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0196 : Tree := (.leaf [o17x172, o17x31, o17x526])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0197 : Tree := (.leaf [o17x172,o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0198 : Tree := (.leaf [o17x262,o17x328])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0199 : Tree := (.leaf [o17x262,o17x31,o17x482])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0200 : Tree := (.split [o17x234, o17x67, o17x30, o17x391,
    o17x263, o17x379, o17x105, o17x247, o17x389, o17x390,
   o17x279, o17x283] q17x0f3Part0196 q17x0f3Part0197 q17x0f3Part0198 q17x0f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0201 : Tree := (.split [o17x159, o17x300, o17x325, o17x479,
    o17x132, o17x266, o17x133, o17x329, o17x268,
   o17x520, o17x103, o17x461, o17x308, o17x174, o17x271, o17x309, o17x340, o17x276, o17x375,
   o17x336, o17x284, o17x287, o17x319] q17x0f3Part0189 q17x0f3Part0190 q17x0f3Part0195
    q17x0f3Part0200)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0202 : Tree := (.split [o17x301, o17x324, o17x369, o17x161,
    o17x514, o17x513, o17x330, o17x471, o17x192,
   o17x356, o17x370, o17x357, o17x361, o17x78, o17x144, o17x363, o17x171, o17x364, o17x183,
   o17x518, o17x399, o17x508, o17x376, o17x348, o17x493, o17x509, o17x285, o17x337, o17x490,
   o17x149, o17x491, o17x374] q17x0f3Part0158 q17x0f3Part0167 q17x0f3Part0184
    q17x0f3Part0201)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0203 : Tree := (.leaf [o17x187, o17x158,
   o17x538, o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0204 : Tree := (.leaf [o17x187,o17x158,o17x538,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0205 : Tree := (.leaf [o17x539,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0206 : Tree := (.leaf [o17x539,o17x540,o17x158,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0207 : Tree := (.split [o17x113, o17x339, o17x459, o17x537,
    o17x475] q17x0f3Part0203 q17x0f3Part0204 q17x0f3Part0205 q17x0f3Part0206)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0208 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0209 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0210 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0211 : Tree := (.leaf [o17x539])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0212 : Tree := (.split [o17x113,o17x339,o17x459,o17x475]
    q17x0f3Part0208 q17x0f3Part0209 q17x0f3Part0210 q17x0f3Part0211)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0213 : Tree := (.leaf [o17x113,o17x475,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0214 : Tree := (.leaf [o17x475,o17x381])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0215 : Tree := (.leaf [o17x541,o17x78,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0216 : Tree := (.leaf [o17x113,o17x475,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0217 : Tree := (.split [o17x300,o17x391,o17x539]
    q17x0f3Part0213 q17x0f3Part0214 q17x0f3Part0215 q17x0f3Part0216)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0218 : Tree := (.leaf [o17x459])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0219 : Tree := (.leaf [o17x459])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0220 : Tree := (.leaf [o17x300,o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0221 : Tree := (.leaf [o17x542,o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0222 : Tree := (.split
    [o17x113,o17x391,o17x539,o17x475,o17x336] q17x0f3Part0218 q17x0f3Part0219 q17x0f3Part0220
    q17x0f3Part0221)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0223 : Tree := (.split [o17x234, o17x457,
   o17x31, o17x98, o17x327, o17x533, o17x132, o17x99, o17x100, o17x534, o17x329, o17x268,
   o17x240, o17x137, o17x507, o17x390, o17x494, o17x50, o17x89, o17x535, o17x482, o17x536,
   o17x188] q17x0f3Part0207 q17x0f3Part0212 q17x0f3Part0217 q17x0f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0224 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0225 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0226 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0227 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0228 : Tree := (.split [o17x172,
   o17x391, o17x33, o17x329, o17x544, o17x89, o17x497] q17x0f3Part0224 q17x0f3Part0225
    q17x0f3Part0226 q17x0f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0229 : Tree := (.leaf [o17x262,o17x187])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0230 : Tree := (.leaf [o17x262,o17x187])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0231 : Tree := (.leaf [o17x262,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0232 : Tree := (.leaf [o17x234,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0233 : Tree := (.split
    [o17x172,o17x30,o17x78,o17x51,o17x490,o17x511] q17x0f3Part0229 q17x0f3Part0230
    q17x0f3Part0231 q17x0f3Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0238 : Tree := (.split
    [o17x172,o17x234,o17x30,o17x268,o17x78,o17x336] q17x0f3Part0234 q17x0f3Part0235
    q17x0f3Part0236 q17x0f3Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0239 : Tree := (.leaf [o17x172,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0240 : Tree := (.leaf [o17x172,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0241 : Tree := (.leaf [o17x172,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0242 : Tree := (.leaf [o17x539,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0243 : Tree := (.split
    [o17x234,o17x391,o17x268,o17x78,o17x89,o17x284] q17x0f3Part0239 q17x0f3Part0240
    q17x0f3Part0241 q17x0f3Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0244 : Tree := (.split [o17x300, o17x369, o17x31, o17x98,
    o17x327, o17x162, o17x132, o17x100, o17x519, o17x137,
   o17x507, o17x543, o17x462, o17x390, o17x492, o17x381, o17x536, o17x337] q17x0f3Part0228
    q17x0f3Part0233 q17x0f3Part0238 q17x0f3Part0243)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0245 : Tree := (.leaf [o17x98, o17x100, o17x89])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0246 : Tree := (.leaf [o17x98,o17x100])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0247 : Tree := (.leaf [o17x533,o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0248 : Tree := (.leaf [o17x98,o17x533,o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0249 : Tree := (.split [o17x505, o17x240, o17x539, o17x137,
    o17x389, o17x547] q17x0f3Part0245 q17x0f3Part0246 q17x0f3Part0247 q17x0f3Part0248)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0250 : Tree := (.leaf [o17x172,o17x100,o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0251 : Tree := (.leaf [o17x172,o17x100,o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0252 : Tree := (.leaf [o17x172,o17x192,o17x247,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0253 : Tree := (.leaf [o17x247,o17x389])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0254 : Tree := (.split [o17x137,o17x144,o17x526]
    q17x0f3Part0250 q17x0f3Part0251 q17x0f3Part0252 q17x0f3Part0253)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0255 : Tree := (.leaf [o17x240])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0256 : Tree := (.leaf [o17x379,o17x526])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0257 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0258 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0259 : Tree := (.split
    [o17x263,o17x168,o17x247,o17x310,o17x279,o17x283] q17x0f3Part0255 q17x0f3Part0256
    q17x0f3Part0257 q17x0f3Part0258)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0260 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0261 : Tree := (.split [o17x234, o17x300, o17x391, o17x325,
    o17x369, o17x31, o17x327, o17x162, o17x132,
   o17x545, o17x331, o17x461, o17x309, o17x546, o17x543, o17x390, o17x336, o17x284]
    q17x0f3Part0249 q17x0f3Part0254 q17x0f3Part0259 q17x0f3Part0260)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0262 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0263 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0264 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0265 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0266 : Tree := (.split [o17x457, o17x98, o17x132, o17x235,
    o17x541, o17x475] q17x0f3Part0262 q17x0f3Part0263 q17x0f3Part0264 q17x0f3Part0265)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0267 : Tree := (.leaf [o17x235, o17x534,
   o17x475])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0268 : Tree := (.leaf [o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0269 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0270 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0271 : Tree := (.split [o17x457, o17x98, o17x132, o17x541,
    o17x331, o17x106, o17x381] q17x0f3Part0267 q17x0f3Part0268 q17x0f3Part0269
    q17x0f3Part0270)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0272 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0273 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0274 : Tree := (.split [o17x234, o17x300, o17x391, o17x325,
    o17x31, o17x327, o17x393, o17x533, o17x505,
   o17x545, o17x240, o17x539, o17x390, o17x279, o17x336, o17x548, o17x547, o17x482]
    q17x0f3Part0266 q17x0f3Part0271 q17x0f3Part0272 q17x0f3Part0273)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0275 : Tree := (.split [o17x159, o17x67, o17x94, o17x479,
    o17x264, o17x527, o17x266, o17x330, o17x387, o17x483,
   o17x499, o17x520, o17x138, o17x155, o17x307, o17x140, o17x105, o17x528, o17x529, o17x183,
   o17x477, o17x530, o17x521, o17x531, o17x532, o17x488, o17x523] q17x0f3Part0223
    q17x0f3Part0244 q17x0f3Part0261 q17x0f3Part0274)
/-- Generated certificate helper. -/
noncomputable def q17x0f3Part0276 : Tree := (.split [] q17x0f3Part0072 q17x0f3Part0137
    q17x0f3Part0202 q17x0f3Part0275)

/-- Generated certificate tree. -/
noncomputable def q17x0f3 : Tree := q17x0f3Part0276
theorem okq17x0f3 : (covered 17 dirs17 (0, 1, 3) (0, -1, 0) (1, 0, 1) q17x0f3 |||
  (sunMask% [
      "488z12/2200000005z52/2z96/401004z49/8240024z18/8z50/20001z28/1804z154/1z153/2z",
      "77/1z188/8z152/180110010002z677/1z37/1z165/8z93/2000008z110/80002z109/1042204z",
      "88/1z64/8001820004001z283/4z60/1z108/18042010008z31/1z72/2z194/242021400000008",
      "z54/40004z20/502z60/8008008z54/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
