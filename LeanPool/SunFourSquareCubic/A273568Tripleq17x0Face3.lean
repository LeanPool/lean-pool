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
noncomputable def q17x0f3_part_0000 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0001 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0002 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0003 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0004 : Tree := (.leaf [o17x330])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0005 : Tree := (.leaf [o17x481,o17x330,o17x482])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0006 : Tree := (.split
    [o17x479,o17x327,o17x480,o17x355,o17x102,o17x179,o17x338] q17x0f3_part_0002 q17x0f3_part_0003
    q17x0f3_part_0004 q17x0f3_part_0005)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0007 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0008 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0009 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0010 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0011 : Tree := (.split
    [o17x479,o17x327,o17x6,o17x480,o17x355,o17x482] q17x0f3_part_0007 q17x0f3_part_0008
    q17x0f3_part_0009 q17x0f3_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0012 : Tree := (.split [o17x2, o17x191, o17x68, o17x96,
    o17x98, o17x264, o17x471, o17x196, o17x472, o17x473,
    o17x474, o17x13, o17x475, o17x476, o17x477, o17x50, o17x188, o17x110, o17x478] q17x0f3_part_0000
    q17x0f3_part_0001 q17x0f3_part_0006 q17x0f3_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0013 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0014 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0015 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0016 : Tree := (.leaf [o17x173,o17x487])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0017 : Tree := (.leaf [o17x13])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0018 : Tree := (.split
    [o17x32,o17x104,o17x79,o17x15,o17x49,o17x55] q17x0f3_part_0014 q17x0f3_part_0015
    q17x0f3_part_0016 q17x0f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0019 : Tree := (.leaf [o17x15,o17x189])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0020 : Tree := (.leaf [o17x159,o17x133,o17x15,o17x49])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0021 : Tree := (.leaf [o17x159,o17x133,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0022 : Tree := (.leaf [o17x159,o17x330,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0023 : Tree := (.split [o17x357,o17x487,o17x368]
    q17x0f3_part_0019 q17x0f3_part_0020 q17x0f3_part_0021 q17x0f3_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0024 : Tree := (.leaf [o17x327,o17x6,o17x472])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0025 : Tree := (.leaf [o17x6,o17x472])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0026 : Tree := (.leaf [o17x327,o17x330])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0027 : Tree := (.leaf [o17x327,o17x330,o17x320])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0028 : Tree := (.split
    [o17x471,o17x357,o17x473,o17x13,o17x476,o17x189] q17x0f3_part_0024 q17x0f3_part_0025
    q17x0f3_part_0026 q17x0f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0029 : Tree := (.split [o17x2, o17x191, o17x68, o17x96,
    o17x152, o17x98, o17x264, o17x167, o17x355, o17x483,
   o17x474, o17x102, o17x78, o17x484, o17x50, o17x188, o17x110, o17x485, o17x486] q17x0f3_part_0013
    q17x0f3_part_0018 q17x0f3_part_0023 q17x0f3_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0030 : Tree := (.leaf [o17x473, o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0031 : Tree := (.leaf [o17x159,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0032 : Tree := (.leaf [o17x159,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0033 : Tree := (.leaf [o17x159,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0034 : Tree := (.split [o17x2,
   o17x191, o17x38, o17x309, o17x50, o17x320] q17x0f3_part_0030 q17x0f3_part_0031 q17x0f3_part_0032
    q17x0f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0039 : Tree := (.split
    [o17x159,o17x2,o17x191,o17x38,o17x309,o17x110] q17x0f3_part_0035 q17x0f3_part_0036
    q17x0f3_part_0037 q17x0f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0040 : Tree := (.leaf [o17x2,o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0041 : Tree := (.leaf [o17x30,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0042 : Tree := (.leaf [o17x30,o17x387])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0043 : Tree := (.leaf [o17x30,o17x387])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0044 : Tree := (.split
    [o17x159,o17x262,o17x309,o17x492,o17x493,o17x287] q17x0f3_part_0040 q17x0f3_part_0041
    q17x0f3_part_0042 q17x0f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0045 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0046 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0047 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0048 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0049 : Tree := (.split
    [o17x159,o17x191,o17x266,o17x99,o17x494,o17x495,o17x320] q17x0f3_part_0045 q17x0f3_part_0046
    q17x0f3_part_0047 q17x0f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0050 : Tree := (.split [o17x68, o17x152, o17x98, o17x327,
    o17x264, o17x330, o17x167, o17x355, o17x357, o17x489,
   o17x484, o17x107, o17x488, o17x188, o17x490, o17x179, o17x491, o17x485] q17x0f3_part_0034
    q17x0f3_part_0039 q17x0f3_part_0044 q17x0f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0051 : Tree := (.leaf [o17x34, o17x498])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0052 : Tree := (.leaf [o17x68,o17x34])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0053 : Tree := (.leaf [o17x499])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0054 : Tree := (.leaf [o17x499])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0055 : Tree := (.split [o17x191, o17x339, o17x473, o17x482,
    o17x110] q17x0f3_part_0051 q17x0f3_part_0052 q17x0f3_part_0053 q17x0f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0056 : Tree := (.leaf [o17x339,o17x482,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0057 : Tree := (.leaf [o17x309,o17x179])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0058 : Tree := (.leaf [o17x482,o17x179])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0059 : Tree := (.leaf [o17x339,o17x482,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0060 : Tree := (.split [o17x191,o17x68,o17x473]
    q17x0f3_part_0056 q17x0f3_part_0057 q17x0f3_part_0058 q17x0f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0061 : Tree := (.leaf [o17x473])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0062 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0063 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0064 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0065 : Tree := (.split [o17x113,o17x339,o17x499,o17x482]
    q17x0f3_part_0061 q17x0f3_part_0062 q17x0f3_part_0063 q17x0f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0066 : Tree := (.leaf [o17x473,o17x501,o17x110,o17x502])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0067 : Tree := (.leaf [o17x473,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0068 : Tree := (.leaf [o17x387,o17x501,o17x503,o17x374])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0069 : Tree := (.leaf [o17x387,o17x501,o17x503,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0070 : Tree := (.split
    [o17x113,o17x339,o17x499,o17x482,o17x500] q17x0f3_part_0066 q17x0f3_part_0067 q17x0f3_part_0068
    q17x0f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0071 : Tree := (.split [o17x2, o17x479, o17x98, o17x327,
    o17x264, o17x481, o17x99, o17x329, o17x330, o17x472,
   o17x355, o17x357, o17x38, o17x13, o17x475, o17x484, o17x390, o17x496, o17x50, o17x497,
   o17x284, o17x320, o17x491] q17x0f3_part_0055 q17x0f3_part_0060 q17x0f3_part_0065
    q17x0f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0072 : Tree := (.split [o17x172, o17x301, o17x324, o17x457,
    o17x31, o17x187, o17x100, o17x33,
    o17x458, o17x356, o17x370, o17x459, o17x460, o17x461, o17x76, o17x361, o17x332, o17x462,
    o17x463, o17x464, o17x465, o17x466, o17x467, o17x468, o17x469, o17x386, o17x470]
    q17x0f3_part_0012 q17x0f3_part_0029 q17x0f3_part_0050 q17x0f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0073 : Tree := (.leaf [o17x30, o17x264, o17x475])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0074 : Tree := (.leaf [o17x30,o17x101])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0075 : Tree := (.leaf [o17x159,o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0076 : Tree := (.leaf [o17x159,o17x264,o17x487])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0077 : Tree := (.split [o17x2, o17x191, o17x262, o17x301,
    o17x32, o17x173,
   o17x332, o17x15, o17x49, o17x55, o17x188, o17x189] q17x0f3_part_0073 q17x0f3_part_0074
    q17x0f3_part_0075 q17x0f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0078 : Tree := (.leaf [o17x188])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0079 : Tree := (.leaf [o17x91])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0080 : Tree := (.leaf [o17x264])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0081 : Tree := (.leaf [o17x264])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0082 : Tree := (.split
    [o17x159,o17x30,o17x262,o17x32,o17x489,o17x143] q17x0f3_part_0078 q17x0f3_part_0079
    q17x0f3_part_0080 q17x0f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0083 : Tree := (.leaf
    [o17x159,o17x30,o17x262,o17x264,o17x489,o17x143,o17x512])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0084 : Tree := (.leaf [o17x49])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0085 : Tree := (.leaf [o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0086 : Tree := (.leaf [o17x136])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0087 : Tree := (.leaf [o17x136])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0088 : Tree := (.split
    [o17x159,o17x2,o17x262,o17x264,o17x357,o17x489,o17x332,o17x512,o17x188] q17x0f3_part_0084
    q17x0f3_part_0085 q17x0f3_part_0086 q17x0f3_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0089 : Tree := (.split [o17x172, o17x68, o17x96, o17x457,
    o17x99, o17x33, o17x192, o17x355,
   o17x483, o17x134, o17x460, o17x38, o17x77, o17x142, o17x39, o17x78, o17x50, o17x51, o17x90,
   o17x110, o17x115, o17x63, o17x160] q17x0f3_part_0077 q17x0f3_part_0082 q17x0f3_part_0083
    q17x0f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0090 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0091 : Tree := (.leaf [o17x55])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0092 : Tree := (.leaf [o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0093 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0094 : Tree := (.split [o17x91] q17x0f3_part_0090
    q17x0f3_part_0091 q17x0f3_part_0092 q17x0f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0096 : Tree := (.leaf [o17x166])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0097 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0099 : Tree := (.split [o17x164,o17x91] q17x0f3_part_0095
    q17x0f3_part_0096 q17x0f3_part_0097 q17x0f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0100 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0101 : Tree := (.leaf [o17x91])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0102 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0103 : Tree := (.leaf [o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0104 : Tree := (.split [o17x172] q17x0f3_part_0100
    q17x0f3_part_0101 q17x0f3_part_0102 q17x0f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0105 : Tree := (.leaf [o17x172,o17x514])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0106 : Tree := (.split [o17x159, o17x30, o17x68, o17x262,
    o17x96, o17x131, o17x98, o17x161, o17x162, o17x513,
   o17x132, o17x33, o17x192, o17x135, o17x163, o17x38, o17x139, o17x141, o17x39, o17x143, o17x42,
   o17x49, o17x512, o17x90, o17x57] q17x0f3_part_0094 q17x0f3_part_0099 q17x0f3_part_0104
    q17x0f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0107 : Tree := (.leaf [o17x68, o17x143,
   o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0108 : Tree := (.leaf
    [o17x166,o17x38,o17x143,o17x49,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0109 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0110 : Tree := (.leaf [o17x49,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0111 : Tree := (.leaf [o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0112 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0113 : Tree := (.split [o17x97,o17x493] q17x0f3_part_0109
    q17x0f3_part_0110 q17x0f3_part_0111 q17x0f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0114 : Tree := (.leaf [o17x68,o17x493,o17x488])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0115 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x131, o17x161, o17x514, o17x34, o17x139, o17x141,
   o17x78, o17x390, o17x512, o17x51, o17x164, o17x515, o17x516] q17x0f3_part_0107 q17x0f3_part_0108
    q17x0f3_part_0113 q17x0f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0116 : Tree := (.leaf [o17x2])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0117 : Tree := (.leaf [o17x2,o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0118 : Tree := (.leaf [o17x161])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0119 : Tree := (.leaf [o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0120 : Tree := (.split [o17x33, o17x39, o17x332, o17x466]
    q17x0f3_part_0116 q17x0f3_part_0117 q17x0f3_part_0118 q17x0f3_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0121 : Tree := (.leaf [o17x39,o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0122 : Tree := (.leaf [o17x39,o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0123 : Tree := (.leaf [o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0124 : Tree := (.leaf [o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0125 : Tree := (.split [o17x30,o17x161] q17x0f3_part_0121
    q17x0f3_part_0122 q17x0f3_part_0123 q17x0f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0126 : Tree := (.leaf [o17x327,o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0127 : Tree := (.leaf [o17x471,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0128 : Tree := (.leaf [o17x327,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0129 : Tree := (.leaf [o17x327,o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0130 : Tree := (.split [o17x30,o17x161] q17x0f3_part_0126
    q17x0f3_part_0127 q17x0f3_part_0128 q17x0f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0131 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0134 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0135 : Tree := (.split [o17x30,o17x327,o17x161]
    q17x0f3_part_0131 q17x0f3_part_0132 q17x0f3_part_0133 q17x0f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0136 : Tree := (.split [o17x172, o17x159, o17x68, o17x262,
    o17x369, o17x264, o17x136, o17x460, o17x357,
   o17x489, o17x76, o17x78, o17x464, o17x512, o17x51, o17x488, o17x188, o17x490, o17x110]
    q17x0f3_part_0120 q17x0f3_part_0125 q17x0f3_part_0130 q17x0f3_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0137 : Tree := (.split [o17x67, o17x94, o17x152, o17x504,
    o17x114, o17x133, o17x505, o17x100, o17x506, o17x137,
   o17x138, o17x155, o17x140, o17x309, o17x507, o17x363, o17x158, o17x508, o17x48, o17x107,
   o17x492, o17x206, o17x509, o17x165, o17x510, o17x108, o17x511, o17x147, o17x149, o17x150,
   o17x368, o17x386] q17x0f3_part_0089 q17x0f3_part_0106 q17x0f3_part_0115 q17x0f3_part_0136)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0142 : Tree := (.split [o17x262, o17x114, o17x98]
    q17x0f3_part_0138 q17x0f3_part_0139 q17x0f3_part_0140 q17x0f3_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0143 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0144 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0145 : Tree := (.leaf [o17x505,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0146 : Tree := (.leaf [o17x98,o17x164])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0147 : Tree := (.split [o17x262,o17x114] q17x0f3_part_0143
    q17x0f3_part_0144 q17x0f3_part_0145 q17x0f3_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0148 : Tree := (.leaf [o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0149 : Tree := (.leaf [o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0150 : Tree := (.leaf [o17x271,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0151 : Tree := (.leaf [o17x271,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0152 : Tree := (.split [o17x262,o17x114] q17x0f3_part_0148
    q17x0f3_part_0149 q17x0f3_part_0150 q17x0f3_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0153 : Tree := (.leaf [o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0154 : Tree := (.leaf [o17x114])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0155 : Tree := (.leaf [o17x234,o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0156 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0157 : Tree := (.split [o17x266,o17x271,o17x105,o17x523]
    q17x0f3_part_0153 q17x0f3_part_0154 q17x0f3_part_0155 q17x0f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0158 : Tree := (.split [o17x172, o17x159, o17x30, o17x300,
    o17x152, o17x31,
   o17x519, o17x358, o17x520, o17x137, o17x307, o17x309, o17x462, o17x390, o17x492, o17x336,
   o17x521, o17x522, o17x287] q17x0f3_part_0142 q17x0f3_part_0147 q17x0f3_part_0152
    q17x0f3_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0159 : Tree := (.leaf [o17x300, o17x462,
   o17x390])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0160 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0161 : Tree := (.leaf [o17x34])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0162 : Tree := (.leaf [o17x501,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0163 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0164 : Tree := (.split [o17x131,o17x511] q17x0f3_part_0160
    q17x0f3_part_0161 q17x0f3_part_0162 q17x0f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0165 : Tree := (.leaf
    [o17x127,o17x268,o17x362,o17x336,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0166 : Tree := (.leaf [o17x300,o17x362,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0167 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x97, o17x504, o17x114, o17x265, o17x153, o17x360,
   o17x309, o17x524, o17x525, o17x522, o17x188, o17x287, o17x186] q17x0f3_part_0159
    q17x0f3_part_0164 q17x0f3_part_0165 q17x0f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0168 : Tree := (.leaf [o17x159, o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0169 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0170 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0171 : Tree := (.leaf [o17x312])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0172 : Tree := (.leaf [o17x504])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0173 : Tree := (.split [o17x159] q17x0f3_part_0169
    q17x0f3_part_0170 q17x0f3_part_0171 q17x0f3_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0175 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0176 : Tree := (.leaf [o17x127])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0178 : Tree := (.split [o17x312,o17x186] q17x0f3_part_0174
    q17x0f3_part_0175 q17x0f3_part_0176 q17x0f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0179 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0180 : Tree := (.leaf [o17x186])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0181 : Tree := (.leaf [o17x279])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0182 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0183 : Tree := (.split [o17x312] q17x0f3_part_0179
    q17x0f3_part_0180 q17x0f3_part_0181 q17x0f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0184 : Tree := (.split [o17x172, o17x30, o17x300, o17x262,
    o17x325, o17x97, o17x114, o17x327, o17x266, o17x133,
   o17x167, o17x506, o17x355, o17x268, o17x153, o17x359, o17x72, o17x360, o17x271, o17x362,
   o17x525, o17x336, o17x281, o17x522, o17x319, o17x296] q17x0f3_part_0168 q17x0f3_part_0173
    q17x0f3_part_0178 q17x0f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0185 : Tree := (.leaf [o17x358])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0186 : Tree := (.leaf [o17x358])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0187 : Tree := (.leaf [o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0188 : Tree := (.leaf [o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0189 : Tree := (.split [o17x172, o17x234, o17x30, o17x31,
    o17x519,
   o17x137, o17x105, o17x390] q17x0f3_part_0185 q17x0f3_part_0186 q17x0f3_part_0187
    q17x0f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0190 : Tree := (.leaf
    [o17x172,o17x30,o17x262,o17x31,o17x519,o17x362,o17x522])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0191 : Tree := (.leaf [o17x31])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0192 : Tree := (.leaf [o17x31])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0193 : Tree := (.leaf [o17x312])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0194 : Tree := (.leaf [o17x390])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0195 : Tree := (.split
    [o17x172,o17x30,o17x262,o17x263,o17x519,o17x362] q17x0f3_part_0191 q17x0f3_part_0192
    q17x0f3_part_0193 q17x0f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0196 : Tree := (.leaf [o17x172, o17x31, o17x526])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0197 : Tree := (.leaf [o17x172,o17x262])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0198 : Tree := (.leaf [o17x262,o17x328])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0199 : Tree := (.leaf [o17x262,o17x31,o17x482])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0200 : Tree := (.split [o17x234, o17x67, o17x30, o17x391,
    o17x263, o17x379, o17x105, o17x247, o17x389, o17x390,
   o17x279, o17x283] q17x0f3_part_0196 q17x0f3_part_0197 q17x0f3_part_0198 q17x0f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0201 : Tree := (.split [o17x159, o17x300, o17x325, o17x479,
    o17x132, o17x266, o17x133, o17x329, o17x268,
   o17x520, o17x103, o17x461, o17x308, o17x174, o17x271, o17x309, o17x340, o17x276, o17x375,
   o17x336, o17x284, o17x287, o17x319] q17x0f3_part_0189 q17x0f3_part_0190 q17x0f3_part_0195
    q17x0f3_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0202 : Tree := (.split [o17x301, o17x324, o17x369, o17x161,
    o17x514, o17x513, o17x330, o17x471, o17x192,
   o17x356, o17x370, o17x357, o17x361, o17x78, o17x144, o17x363, o17x171, o17x364, o17x183,
   o17x518, o17x399, o17x508, o17x376, o17x348, o17x493, o17x509, o17x285, o17x337, o17x490,
   o17x149, o17x491, o17x374] q17x0f3_part_0158 q17x0f3_part_0167 q17x0f3_part_0184
    q17x0f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0203 : Tree := (.leaf [o17x187, o17x158,
   o17x538, o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0204 : Tree := (.leaf [o17x187,o17x158,o17x538,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0205 : Tree := (.leaf [o17x539,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0206 : Tree := (.leaf [o17x539,o17x540,o17x158,o17x517])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0207 : Tree := (.split [o17x113, o17x339, o17x459, o17x537,
    o17x475] q17x0f3_part_0203 q17x0f3_part_0204 q17x0f3_part_0205 q17x0f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0208 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0209 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0210 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0211 : Tree := (.leaf [o17x539])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0212 : Tree := (.split [o17x113,o17x339,o17x459,o17x475]
    q17x0f3_part_0208 q17x0f3_part_0209 q17x0f3_part_0210 q17x0f3_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0213 : Tree := (.leaf [o17x113,o17x475,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0214 : Tree := (.leaf [o17x475,o17x381])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0215 : Tree := (.leaf [o17x541,o17x78,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0216 : Tree := (.leaf [o17x113,o17x475,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0217 : Tree := (.split [o17x300,o17x391,o17x539]
    q17x0f3_part_0213 q17x0f3_part_0214 q17x0f3_part_0215 q17x0f3_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0218 : Tree := (.leaf [o17x459])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0219 : Tree := (.leaf [o17x459])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0220 : Tree := (.leaf [o17x300,o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0221 : Tree := (.leaf [o17x542,o17x265])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0222 : Tree := (.split
    [o17x113,o17x391,o17x539,o17x475,o17x336] q17x0f3_part_0218 q17x0f3_part_0219 q17x0f3_part_0220
    q17x0f3_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0223 : Tree := (.split [o17x234, o17x457,
   o17x31, o17x98, o17x327, o17x533, o17x132, o17x99, o17x100, o17x534, o17x329, o17x268,
   o17x240, o17x137, o17x507, o17x390, o17x494, o17x50, o17x89, o17x535, o17x482, o17x536,
   o17x188] q17x0f3_part_0207 q17x0f3_part_0212 q17x0f3_part_0217 q17x0f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0224 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0225 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0226 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0227 : Tree := (.leaf [o17x234])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0228 : Tree := (.split [o17x172,
   o17x391, o17x33, o17x329, o17x544, o17x89, o17x497] q17x0f3_part_0224 q17x0f3_part_0225
    q17x0f3_part_0226 q17x0f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0229 : Tree := (.leaf [o17x262,o17x187])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0230 : Tree := (.leaf [o17x262,o17x187])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0231 : Tree := (.leaf [o17x262,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0232 : Tree := (.leaf [o17x234,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0233 : Tree := (.split
    [o17x172,o17x30,o17x78,o17x51,o17x490,o17x511] q17x0f3_part_0229 q17x0f3_part_0230
    q17x0f3_part_0231 q17x0f3_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0235 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0237 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0238 : Tree := (.split
    [o17x172,o17x234,o17x30,o17x268,o17x78,o17x336] q17x0f3_part_0234 q17x0f3_part_0235
    q17x0f3_part_0236 q17x0f3_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0239 : Tree := (.leaf [o17x172,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0240 : Tree := (.leaf [o17x172,o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0241 : Tree := (.leaf [o17x172,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0242 : Tree := (.leaf [o17x539,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0243 : Tree := (.split
    [o17x234,o17x391,o17x268,o17x78,o17x89,o17x284] q17x0f3_part_0239 q17x0f3_part_0240
    q17x0f3_part_0241 q17x0f3_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0244 : Tree := (.split [o17x300, o17x369, o17x31, o17x98,
    o17x327, o17x162, o17x132, o17x100, o17x519, o17x137,
   o17x507, o17x543, o17x462, o17x390, o17x492, o17x381, o17x536, o17x337] q17x0f3_part_0228
    q17x0f3_part_0233 q17x0f3_part_0238 q17x0f3_part_0243)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0245 : Tree := (.leaf [o17x98, o17x100, o17x89])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0246 : Tree := (.leaf [o17x98,o17x100])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0247 : Tree := (.leaf [o17x533,o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0248 : Tree := (.leaf [o17x98,o17x533,o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0249 : Tree := (.split [o17x505, o17x240, o17x539, o17x137,
    o17x389, o17x547] q17x0f3_part_0245 q17x0f3_part_0246 q17x0f3_part_0247 q17x0f3_part_0248)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0250 : Tree := (.leaf [o17x172,o17x100,o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0251 : Tree := (.leaf [o17x172,o17x100,o17x462])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0252 : Tree := (.leaf [o17x172,o17x192,o17x247,o17x283])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0253 : Tree := (.leaf [o17x247,o17x389])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0254 : Tree := (.split [o17x137,o17x144,o17x526]
    q17x0f3_part_0250 q17x0f3_part_0251 q17x0f3_part_0252 q17x0f3_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0255 : Tree := (.leaf [o17x240])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0256 : Tree := (.leaf [o17x379,o17x526])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0257 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0258 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0259 : Tree := (.split
    [o17x263,o17x168,o17x247,o17x310,o17x279,o17x283] q17x0f3_part_0255 q17x0f3_part_0256
    q17x0f3_part_0257 q17x0f3_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0260 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0261 : Tree := (.split [o17x234, o17x300, o17x391, o17x325,
    o17x369, o17x31, o17x327, o17x162, o17x132,
   o17x545, o17x331, o17x461, o17x309, o17x546, o17x543, o17x390, o17x336, o17x284]
    q17x0f3_part_0249 q17x0f3_part_0254 q17x0f3_part_0259 q17x0f3_part_0260)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0262 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0263 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0264 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0265 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0266 : Tree := (.split [o17x457, o17x98, o17x132, o17x235,
    o17x541, o17x475] q17x0f3_part_0262 q17x0f3_part_0263 q17x0f3_part_0264 q17x0f3_part_0265)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0267 : Tree := (.leaf [o17x235, o17x534,
   o17x475])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0268 : Tree := (.leaf [o17x235])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0269 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0270 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0271 : Tree := (.split [o17x457, o17x98, o17x132, o17x541,
    o17x331, o17x106, o17x381] q17x0f3_part_0267 q17x0f3_part_0268 q17x0f3_part_0269
    q17x0f3_part_0270)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0272 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0273 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0274 : Tree := (.split [o17x234, o17x300, o17x391, o17x325,
    o17x31, o17x327, o17x393, o17x533, o17x505,
   o17x545, o17x240, o17x539, o17x390, o17x279, o17x336, o17x548, o17x547, o17x482]
    q17x0f3_part_0266 q17x0f3_part_0271 q17x0f3_part_0272 q17x0f3_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0275 : Tree := (.split [o17x159, o17x67, o17x94, o17x479,
    o17x264, o17x527, o17x266, o17x330, o17x387, o17x483,
   o17x499, o17x520, o17x138, o17x155, o17x307, o17x140, o17x105, o17x528, o17x529, o17x183,
   o17x477, o17x530, o17x521, o17x531, o17x532, o17x488, o17x523] q17x0f3_part_0223
    q17x0f3_part_0244 q17x0f3_part_0261 q17x0f3_part_0274)
/-- Generated certificate helper. -/
noncomputable def q17x0f3_part_0276 : Tree := (.split [] q17x0f3_part_0072 q17x0f3_part_0137
    q17x0f3_part_0202 q17x0f3_part_0275)

/-- Generated certificate tree. -/
noncomputable def q17x0f3 : Tree := q17x0f3_part_0276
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
