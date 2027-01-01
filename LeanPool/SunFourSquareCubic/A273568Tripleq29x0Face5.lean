/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x0f5` for the tripleq29x0face5 case. -/
noncomputable def q29x0f5_part_0000 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0001 : Tree := (.leaf [o29x354,o29x355])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0002 : Tree := (.leaf [o29x351])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0003 : Tree := (.leaf [o29x354,o29x355])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0004 : Tree := (.leaf [o29x354])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0005 : Tree := (.split
    [o29x1,o29x302,o29x150,o29x303,o29x113,o29x16,o29x59] q29x0f5_part_0001 q29x0f5_part_0002
    q29x0f5_part_0003 q29x0f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0006 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0007 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0008 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0009 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0010 : Tree := (.split [o29x595, o29x691, o29x354, o29x693,
    o29x695, o29x696, o29x713, o29x16, o29x701,
   o29x436, o29x708] q29x0f5_part_0006 q29x0f5_part_0007 q29x0f5_part_0008 q29x0f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0011 : Tree := (.leaf [o29x302,
   o29x150, o29x691, o29x59])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0012 : Tree := (.leaf [o29x302,o29x200,o29x150,o29x59])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0013 : Tree := (.leaf
    [o29x200,o29x691,o29x1138,o29x693,o29x696])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0014 : Tree := (.leaf
    [o29x200,o29x150,o29x109,o29x1138,o29x233,o29x355])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0015 : Tree := (.split [o29x105, o29x343, o29x113, o29x354,
    o29x713, o29x436, o29x221] q29x0f5_part_0011 q29x0f5_part_0012 q29x0f5_part_0013
    q29x0f5_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0016 : Tree := (.split [o29x650, o29x6, o29x1136, o29x9,
    o29x181, o29x258, o29x344, o29x345, o29x321, o29x54,
    o29x157, o29x125, o29x160, o29x192, o29x1137, o29x19, o29x25, o29x26, o29x325, o29x27,
    o29x341, o29x352, o29x347, o29x29, o29x266, o29x34, o29x265, o29x709, o29x719, o29x337,
    o29x338, o29x267, o29x102] q29x0f5_part_0000 q29x0f5_part_0005 q29x0f5_part_0010
    q29x0f5_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0017 : Tree := (.leaf [o29x16])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0019 : Tree := (.leaf [o29x200,o29x637])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0020 : Tree := (.leaf [o29x200,o29x637])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0021 : Tree := (.split [o29x302, o29x303, o29x6, o29x321,
    o29x59, o29x306, o29x351, o29x338] q29x0f5_part_0017 q29x0f5_part_0018 q29x0f5_part_0019
    q29x0f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0022 : Tree := (.leaf [o29x302,o29x6,o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0023 : Tree := (.leaf [o29x103])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0024 : Tree := (.leaf [o29x6,o29x233,o29x637,o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0025 : Tree := (.leaf [o29x233,o29x637,o29x662])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0026 : Tree := (.split
    [o29x200,o29x201,o29x59,o29x306,o29x351,o29x263] q29x0f5_part_0022 q29x0f5_part_0023
    q29x0f5_part_0024 q29x0f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0027 : Tree := (.leaf [o29x713, o29x59,
   o29x27, o29x29, o29x708])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0028 : Tree := (.leaf [o29x201,o29x59,o29x351])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0029 : Tree := (.leaf [o29x1138,o29x713,o29x549,o29x27])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0030 : Tree := (.leaf [o29x713,o29x708,o29x551])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0031 : Tree := (.split [o29x200, o29x6, o29x233, o29x321,
    o29x637, o29x306, o29x338] q29x0f5_part_0027 q29x0f5_part_0028 q29x0f5_part_0029
    q29x0f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0032 : Tree := (.leaf [o29x59, o29x306, o29x351,
   o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0033 : Tree := (.leaf [o29x151,o29x247,o29x59,o29x306])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0034 : Tree := (.leaf [o29x306,o29x351,o29x662,o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0035 : Tree := (.leaf [o29x151,o29x247])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0036 : Tree := (.split [o29x200, o29x201, o29x233, o29x637,
    o29x263, o29x551] q29x0f5_part_0032 q29x0f5_part_0033 q29x0f5_part_0034 q29x0f5_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0037 : Tree := (.split [o29x105, o29x150, o29x650, o29x109,
    o29x343, o29x113, o29x44, o29x9, o29x181, o29x258,
   o29x344, o29x345, o29x120, o29x54, o29x157, o29x56, o29x160, o29x192, o29x238, o29x65, o29x25,
   o29x26, o29x325, o29x261, o29x1139, o29x709, o29x220, o29x221, o29x337, o29x144, o29x267,
   o29x102] q29x0f5_part_0021 q29x0f5_part_0026 q29x0f5_part_0031 q29x0f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0039 : Tree := (.leaf [o29x434])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0040 : Tree := (.leaf [o29x434])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0041 : Tree := (.leaf [o29x434])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0042 : Tree := (.split [o29x595, o29x6,
   o29x691, o29x327, o29x693, o29x696, o29x701, o29x27, o29x708] q29x0f5_part_0038 q29x0f5_part_0039
    q29x0f5_part_0040 q29x0f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0043 : Tree := (.leaf [o29x595,
   o29x691, o29x696, o29x125])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0044 : Tree := (.leaf
    [o29x105,o29x150,o29x125,o29x341,o29x34])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0045 : Tree := (.leaf [o29x595,o29x691,o29x327,o29x696])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0046 : Tree := (.leaf [o29x858,o29x243,o29x648,o29x1142])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0047 : Tree := (.split [o29x650, o29x475, o29x690, o29x27,
    o29x434, o29x1141, o29x267] q29x0f5_part_0043 q29x0f5_part_0044 q29x0f5_part_0045
    q29x0f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0048 : Tree := (.leaf [o29x701, o29x27])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0049 : Tree := (.leaf [o29x27])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0050 : Tree := (.leaf [o29x701,o29x27,o29x406])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0052 : Tree := (.split [o29x595, o29x690, o29x691, o29x327,
    o29x693, o29x696, o29x434, o29x655] q29x0f5_part_0048 q29x0f5_part_0049 q29x0f5_part_0050
    q29x0f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0053 : Tree := (.leaf [o29x595, o29x690, o29x691, o29x27,
    o29x655])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0054 : Tree := (.leaf [o29x475,o29x690,o29x1141])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0055 : Tree := (.leaf
    [o29x595,o29x150,o29x690,o29x691,o29x655])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0056 : Tree := (.leaf
    [o29x595,o29x150,o29x556,o29x655,o29x1145])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0057 : Tree := (.split [o29x411, o29x650, o29x1143, o29x583,
    o29x434, o29x648, o29x1142, o29x1144] q29x0f5_part_0053 q29x0f5_part_0054 q29x0f5_part_0055
    q29x0f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0058 : Tree := (.split [o29x200, o29x343, o29x540, o29x354,
    o29x1138, o29x1136, o29x258, o29x344, o29x489,
   o29x713, o29x321, o29x192, o29x549, o29x429, o29x19, o29x325, o29x757, o29x347, o29x436,
   o29x1140, o29x718, o29x709, o29x662, o29x221, o29x719, o29x338] q29x0f5_part_0042
    q29x0f5_part_0047 q29x0f5_part_0052 q29x0f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0059 : Tree := (.leaf [o29x105, o29x6, o29x125, o29x549,
   o29x27, o29x220])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0060 : Tree := (.leaf
    [o29x105,o29x120,o29x125,o29x27,o29x220])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0061 : Tree := (.leaf
    [o29x690,o29x549,o29x27,o29x1140,o29x718])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0062 : Tree := (.leaf [o29x105,o29x549,o29x662,o29x220])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0063 : Tree := (.split [o29x150, o29x858, o29x1138, o29x1136,
    o29x489, o29x345, o29x713, o29x321,
   o29x192, o29x19, o29x65, o29x436, o29x709, o29x338] q29x0f5_part_0059 q29x0f5_part_0060
    q29x0f5_part_0061 q29x0f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0064 : Tree := (.leaf [o29x105, o29x1138, o29x489, o29x713,
    o29x26, o29x306, o29x261, o29x263,
   o29x709, o29x338, o29x144])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0065 : Tree := (.leaf
    [o29x149,o29x244,o29x1143,o29x207,o29x25,o29x261,o29x709,o29x144])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0066 : Tree := (.leaf [o29x244,o29x1138,o29x489,o29x709])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0067 : Tree := (.leaf
    [o29x149,o29x244,o29x299,o29x1138,o29x1143,o29x207,o29x1146])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0068 : Tree := (.split [o29x201, o29x150, o29x858, o29x9,
    o29x345, o29x120, o29x192, o29x65, o29x1139, o29x662,
   o29x220] q29x0f5_part_0064 q29x0f5_part_0065 q29x0f5_part_0066 q29x0f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0069 : Tree := (.leaf [o29x411, o29x321,
   o29x65, o29x1140, o29x1145])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0070 : Tree := (.leaf [o29x595,o29x150,o29x321,o29x220])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0071 : Tree := (.leaf
    [o29x595,o29x411,o29x150,o29x556,o29x321])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0072 : Tree := (.leaf [o29x595,o29x411,o29x150,o29x299])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0073 : Tree := (.split [o29x858, o29x1138, o29x1136, o29x489,
    o29x713, o29x192, o29x549, o29x434, o29x436,
   o29x1139, o29x1141, o29x718, o29x655, o29x709, o29x662, o29x338] q29x0f5_part_0069
    q29x0f5_part_0070 q29x0f5_part_0071 q29x0f5_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0074 : Tree := (.leaf [o29x201, o29x192, o29x1139])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0075 : Tree := (.leaf
    [o29x201,o29x120,o29x1146,o29x192,o29x1139])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0076 : Tree := (.leaf
    [o29x1146,o29x192,o29x549,o29x562,o29x1139])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0077 : Tree := (.leaf
    [o29x555,o29x201,o29x882,o29x1146,o29x562])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0078 : Tree := (.split [o29x595, o29x149, o29x150, o29x244,
    o29x299, o29x655, o29x662, o29x220] q29x0f5_part_0074 q29x0f5_part_0075 q29x0f5_part_0076
    q29x0f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0079 : Tree := (.split [o29x200, o29x650, o29x475, o29x110,
    o29x343, o29x416, o29x258, o29x182, o29x208,
   o29x160, o29x324, o29x1137, o29x429, o29x637, o29x325, o29x670, o29x313, o29x136, o29x243,
   o29x267] q29x0f5_part_0063 q29x0f5_part_0068 q29x0f5_part_0073 q29x0f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0080 : Tree := (.split [o29x254, o29x554, o29x198, o29x339,
    o29x331, o29x319, o29x320, o29x42,
    o29x269, o29x108, o29x474, o29x199, o29x203, o29x152, o29x692, o29x340, o29x484, o29x712,
    o29x759, o29x279, o29x560, o29x367, o29x548, o29x58, o29x237, o29x1129, o29x1130, o29x561,
    o29x333, o29x1131, o29x563, o29x346, o29x129, o29x334, o29x717, o29x72, o29x1132, o29x1133,
    o29x1134, o29x197, o29x270, o29x218, o29x1135, o29x264, o29x672, o29x676, o29x710]
    q29x0f5_part_0016 q29x0f5_part_0037 q29x0f5_part_0058 q29x0f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0081 : Tree := (.leaf [o29x339, o29x331, o29x709])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0082 : Tree := (.leaf [o29x93,o29x271])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0083 : Tree := (.leaf [o29x339,o29x331,o29x709])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0084 : Tree := (.leaf [o29x271])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0085 : Tree := (.split [o29x554, o29x104, o29x148, o29x105,
    o29x41, o29x269, o29x474, o29x559, o29x12, o29x59,
   o29x192, o29x64, o29x637] q29x0f5_part_0081 q29x0f5_part_0082 q29x0f5_part_0083
    q29x0f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0086 : Tree := (.leaf [o29x105, o29x637,
   o29x215])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0087 : Tree := (.leaf [o29x215])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0088 : Tree := (.leaf
    [o29x559,o29x637,o29x670,o29x1155,o29x1156])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0089 : Tree := (.leaf
    [o29x637,o29x670,o29x1155,o29x245,o29x215])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0090 : Tree := (.split [o29x104, o29x148, o29x41, o29x246,
    o29x118, o29x51, o29x1063, o29x1154, o29x12, o29x59,
   o29x876, o29x64, o29x170, o29x90, o29x219, o29x264, o29x271] q29x0f5_part_0086 q29x0f5_part_0087
    q29x0f5_part_0088 q29x0f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0091 : Tree := (.leaf [o29x105, o29x331, o29x64, o29x626,
    o29x709])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0092 : Tree := (.leaf [o29x104,o29x1159,o29x886])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0093 : Tree := (.leaf [o29x331,o29x244,o29x340,o29x709])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0094 : Tree := (.leaf [o29x299,o29x340,o29x886,o29x1078])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0095 : Tree := (.split [o29x554, o29x148, o29x339, o29x319,
    o29x269, o29x474, o29x199, o29x475, o29x559,
   o29x637, o29x1157, o29x1158, o29x264] q29x0f5_part_0091 q29x0f5_part_0092 q29x0f5_part_0093
    q29x0f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0096 : Tree := (.leaf [o29x554, o29x1159, o29x118, o29x1156,
    o29x264])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0097 : Tree := (.leaf [o29x235,o29x118,o29x62])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0098 : Tree := (.leaf
    [o29x554,o29x339,o29x1159,o29x1156,o29x1158,o29x264])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0099 : Tree := (.leaf [o29x235,o29x118])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0100 : Tree := (.split [o29x104, o29x148, o29x319, o29x475,
    o29x299, o29x246, o29x518, o29x51, o29x559,
   o29x886, o29x548, o29x1146, o29x64, o29x637, o29x670, o29x1160, o29x1155, o29x271]
    q29x0f5_part_0096 q29x0f5_part_0097 q29x0f5_part_0098 q29x0f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0101 : Tree := (.split [o29x254, o29x198, o29x320, o29x42,
    o29x650, o29x108, o29x151, o29x343, o29x268, o29x113,
   o29x188, o29x48, o29x258, o29x205, o29x155, o29x247, o29x207, o29x345, o29x120, o29x210,
   o29x1129, o29x126, o29x61, o29x325, o29x561, o29x333, o29x261, o29x129, o29x577, o29x83,
   o29x197, o29x89, o29x91, o29x270, o29x218, o29x139, o29x222, o29x267, o29x102] q29x0f5_part_0085
    q29x0f5_part_0090 q29x0f5_part_0095 q29x0f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0102 : Tree := (.leaf [o29x198])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0103 : Tree := (.leaf [o29x153,o29x245])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0104 : Tree := (.leaf [o29x198])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0105 : Tree := (.leaf [o29x153,o29x625,o29x1160])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0106 : Tree := (.split [o29x254, o29x235, o29x268,
   o29x518, o29x62, o29x68, o29x215, o29x90, o29x91] q29x0f5_part_0102 q29x0f5_part_0103
    q29x0f5_part_0104 q29x0f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0107 : Tree := (.leaf [o29x41, o29x115, o29x518, o29x166,
    o29x38])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0108 : Tree := (.leaf [o29x105,o29x41,o29x115,o29x38])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0109 : Tree := (.leaf
    [o29x518,o29x166,o29x1160,o29x829,o29x90])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0110 : Tree := (.leaf [o29x105,o29x518,o29x829])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0111 : Tree := (.split [o29x235, o29x236, o29x4, o29x153,
    o29x223, o29x832, o29x51, o29x229, o29x618, o29x245,
   o29x138, o29x232, o29x91] q29x0f5_part_0107 q29x0f5_part_0108 q29x0f5_part_0109
    q29x0f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0112 : Tree := (.leaf [o29x198, o29x268, o29x637, o29x670,
    o29x91])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0113 : Tree := (.leaf [o29x268,o29x153,o29x62,o29x91])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0114 : Tree := (.leaf
    [o29x198,o29x268,o29x597,o29x637,o29x91])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0115 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0116 : Tree := (.split [o29x254, o29x235, o29x518, o29x1162,
    o29x625, o29x729, o29x1160, o29x1155] q29x0f5_part_0112 q29x0f5_part_0113 q29x0f5_part_0114
    q29x0f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0117 : Tree := (.leaf [o29x832, o29x1162, o29x755])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0118 : Tree := (.leaf [o29x255,o29x832])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0119 : Tree := (.leaf [o29x255,o29x475,o29x755,o29x440])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0120 : Tree := (.leaf [o29x255,o29x411,o29x832,o29x684])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0121 : Tree := (.split [o29x235, o29x236, o29x153, o29x223,
    o29x518, o29x625, o29x62, o29x229, o29x618,
   o29x1160, o29x215, o29x829, o29x138, o29x232] q29x0f5_part_0117 q29x0f5_part_0118
    q29x0f5_part_0119 q29x0f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0122 : Tree := (.split [o29x104, o29x148, o29x40, o29x42,
    o29x244, o29x108, o29x299, o29x151, o29x343, o29x113,
   o29x45, o29x46, o29x47, o29x50, o29x1159, o29x258, o29x205, o29x246, o29x118, o29x206,
   o29x155, o29x247, o29x207, o29x886, o29x345, o29x120, o29x54, o29x259, o29x209, o29x210,
   o29x876, o29x61, o29x211, o29x64, o29x213, o29x69, o29x70, o29x1161, o29x250, o29x251,
   o29x165, o29x847, o29x131, o29x133, o29x175, o29x902, o29x83, o29x804, o29x88, o29x89,
   o29x217, o29x219, o29x570, o29x271, o29x222, o29x102] q29x0f5_part_0106 q29x0f5_part_0111
    q29x0f5_part_0116 q29x0f5_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0123 : Tree := (.leaf [o29x148, o29x331, o29x151])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0124 : Tree := (.leaf [o29x148,o29x151,o29x264])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0125 : Tree := (.leaf [o29x331,o29x882,o29x1139])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0126 : Tree := (.leaf [o29x148,o29x151,o29x597,o29x1166])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0127 : Tree := (.split [o29x339,
   o29x42, o29x269, o29x108, o29x474, o29x199, o29x340, o29x258, o29x207, o29x345, o29x1129,
   o29x561, o29x129, o29x1158, o29x91, o29x267, o29x102] q29x0f5_part_0123 q29x0f5_part_0124
    q29x0f5_part_0125 q29x0f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0128 : Tree := (.leaf [o29x339, o29x199, o29x268, o29x340,
    o29x1078,
   o29x1156, o29x1158, o29x91])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0129 : Tree := (.leaf [o29x235,o29x104,o29x268])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0130 : Tree := (.leaf
    [o29x235,o29x236,o29x268,o29x1158,o29x1167])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0131 : Tree := (.leaf [o29x255,o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0132 : Tree := (.split [o29x148, o29x108, o29x151, o29x258,
    o29x597, o29x207, o29x345, o29x1129, o29x126,
   o29x803, o29x89, o29x267, o29x102] q29x0f5_part_0128 q29x0f5_part_0129 q29x0f5_part_0130
    q29x0f5_part_0131)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0133 : Tree := (.leaf [o29x42, o29x207, o29x1139])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0134 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0135 : Tree := (.leaf [o29x557,o29x606])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0136 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0137 : Tree := (.split [o29x595, o29x555, o29x269, o29x474,
    o29x199, o29x340, o29x882, o29x1129, o29x1137,
   o29x561, o29x267] q29x0f5_part_0133 q29x0f5_part_0134 q29x0f5_part_0135 q29x0f5_part_0136)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0138 : Tree := (.leaf [o29x255,o29x595])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0139 : Tree := (.split [o29x254, o29x554, o29x198, o29x319,
    o29x320, o29x650, o29x244, o29x475, o29x299,
   o29x343, o29x246, o29x518, o29x1162, o29x155, o29x559, o29x247, o29x886, o29x120, o29x548,
   o29x1146, o29x755, o29x210, o29x590, o29x21, o29x637, o29x333, o29x1163, o29x670, o29x1164,
   o29x1155, o29x83, o29x895, o29x271, o29x315, o29x1165, o29x758, o29x350] q29x0f5_part_0127
    q29x0f5_part_0132 q29x0f5_part_0137 q29x0f5_part_0138)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0140 : Tree := (.leaf [o29x254])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0142 : Tree := (.leaf [o29x254])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0143 : Tree := (.leaf [o29x440])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0144 : Tree := (.split [o29x650, o29x1167] q29x0f5_part_0140
    q29x0f5_part_0141 q29x0f5_part_0142 q29x0f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0145 : Tree := (.leaf [o29x650])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0146 : Tree := (.leaf [o29x50,o29x486,o29x124,o29x138])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0147 : Tree := (.leaf [o29x486,o29x323])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0148 : Tree := (.leaf [o29x486,o29x124,o29x880,o29x294])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0149 : Tree := (.split [o29x411,o29x440,o29x629]
    q29x0f5_part_0145 q29x0f5_part_0146 q29x0f5_part_0147 q29x0f5_part_0148)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0150 : Tree := (.leaf [o29x254])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0151 : Tree := (.leaf [o29x440])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0152 : Tree := (.leaf [o29x254])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0153 : Tree := (.leaf [o29x440])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0154 : Tree := (.split [o29x650,o29x739,o29x1167,o29x330]
    q29x0f5_part_0150 q29x0f5_part_0151 q29x0f5_part_0152 q29x0f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0156 : Tree := (.leaf [o29x124])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0158 : Tree := (.leaf [o29x124])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0159 : Tree := (.split
    [o29x411,o29x486,o29x739,o29x440,o29x880,o29x537,o29x629] q29x0f5_part_0155 q29x0f5_part_0156
    q29x0f5_part_0157 q29x0f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0160 : Tree := (.split [o29x255, o29x235, o29x40, o29x236,
    o29x555, o29x320, o29x475, o29x299, o29x557, o29x45,
   o29x518, o29x155, o29x684, o29x597, o29x54, o29x259, o29x548, o29x1146, o29x755, o29x590,
   o29x902, o29x1160, o29x456, o29x88, o29x829] q29x0f5_part_0144 q29x0f5_part_0149
    q29x0f5_part_0154 q29x0f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0161 : Tree := (.split [o29x200, o29x201, o29x149, o29x150,
    o29x202, o29x186, o29x110, o29x545, o29x830,
   o29x1147, o29x9, o29x189, o29x1143, o29x257, o29x694, o29x182, o29x722, o29x765, o29x820,
   o29x208, o29x233, o29x123, o29x362, o29x363, o29x1148, o29x157, o29x191, o29x750, o29x1149,
   o29x194, o29x733, o29x159, o29x697, o29x174, o29x237, o29x248, o29x238, o29x161, o29x1150,
   o29x249, o29x65, o29x1151, o29x616, o29x862, o29x1152, o29x163, o29x878, o29x239, o29x74,
   o29x169, o29x900, o29x1153, o29x312, o29x176, o29x243, o29x662, o29x220, o29x221]
    q29x0f5_part_0101 q29x0f5_part_0122 q29x0f5_part_0139 q29x0f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0162 : Tree := (.leaf [o29x24, o29x398, o29x745])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0164 : Tree := (.leaf [o29x398,o29x745])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0165 : Tree := (.leaf [o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0166 : Tree := (.split [o29x254, o29x657, o29x721, o29x735,
   o29x736, o29x695, o29x325, o29x97] q29x0f5_part_0162 q29x0f5_part_0163 q29x0f5_part_0164
    q29x0f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0167 : Tree := (.leaf [o29x254, o29x320, o29x735, o29x736,
    o29x325])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0168 : Tree := (.leaf
    [o29x254,o29x320,o29x203,o29x325,o29x1178])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0169 : Tree := (.leaf
    [o29x254,o29x735,o29x736,o29x325,o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0170 : Tree := (.leaf [o29x110,o29x736,o29x1179])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0171 : Tree := (.split [o29x319, o29x42, o29x1147, o29x237,
    o29x306, o29x1176, o29x1177, o29x97] q29x0f5_part_0167 q29x0f5_part_0168 q29x0f5_part_0169
    q29x0f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0172 : Tree := (.leaf [o29x97])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0173 : Tree := (.leaf [o29x97])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0175 : Tree := (.leaf [o29x97])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0176 : Tree := (.split [o29x254, o29x657, o29x721, o29x735,
    o29x379, o29x695, o29x740, o29x398, o29x745] q29x0f5_part_0172 q29x0f5_part_0173
    q29x0f5_part_0174 q29x0f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0177 : Tree := (.leaf [o29x254,
   o29x657, o29x735, o29x695])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0178 : Tree := (.leaf [o29x885,o29x306,o29x1177,o29x586])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0179 : Tree := (.leaf [o29x254,o29x735,o29x695,o29x491])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0180 : Tree := (.leaf
    [o29x472,o29x320,o29x491,o29x391,o29x667])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0181 : Tree := (.split [o29x319, o29x110, o29x736, o29x606,
    o29x1179, o29x398, o29x97] q29x0f5_part_0177 q29x0f5_part_0178 q29x0f5_part_0179
    q29x0f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0182 : Tree := (.split [o29x554,
   o29x354, o29x188, o29x1173, o29x1174, o29x340, o29x181, o29x258, o29x712, o29x653, o29x121,
   o29x192, o29x549, o29x388, o29x60, o29x742, o29x561, o29x333, o29x757, o29x756, o29x347,
   o29x1175, o29x655, o29x719, o29x338, o29x99] q29x0f5_part_0166 q29x0f5_part_0171
    q29x0f5_part_0176 q29x0f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0183 : Tree := (.leaf [o29x254,
   o29x320, o29x42, o29x203, o29x653])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0184 : Tree := (.leaf [o29x254,o29x320,o29x42,o29x186])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0185 : Tree := (.leaf
    [o29x42,o29x653,o29x1178,o29x1175,o29x464])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0186 : Tree := (.leaf [o29x254,o29x320,o29x653,o29x562])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0187 : Tree := (.split [o29x1173, o29x1174, o29x885, o29x712,
    o29x121, o29x192, o29x549, o29x325,
   o29x742, o29x333, o29x756, o29x347, o29x1179, o29x97, o29x99, o29x1180] q29x0f5_part_0183
    q29x0f5_part_0184 q29x0f5_part_0185 q29x0f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0188 : Tree := (.leaf [o29x1149, o29x192, o29x549, o29x220,
    o29x1180])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0189 : Tree := (.leaf
    [o29x555,o29x201,o29x820,o29x1149,o29x220])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0190 : Tree := (.leaf [o29x555,o29x549,o29x1180])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0191 : Tree := (.leaf
    [o29x555,o29x488,o29x1149,o29x549,o29x1180])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0192 : Tree := (.split [o29x254, o29x149, o29x320, o29x244,
    o29x186, o29x325, o29x562, o29x333] q29x0f5_part_0188 q29x0f5_part_0189 q29x0f5_part_0190
    q29x0f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0193 : Tree := (.leaf [o29x736, o29x192, o29x756, o29x1175,
   o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0194 : Tree := (.leaf [o29x472,o29x192,o29x562,o29x333])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0195 : Tree := (.leaf
    [o29x472,o29x379,o29x491,o29x192,o29x562,o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0196 : Tree := (.leaf
    [o29x472,o29x488,o29x491,o29x562,o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0197 : Tree := (.split [o29x320, o29x1173, o29x1174, o29x885,
    o29x669, o29x712, o29x653, o29x121, o29x549,
   o29x388, o29x742, o29x347, o29x464, o29x99] q29x0f5_part_0193 q29x0f5_part_0194 q29x0f5_part_0195
    q29x0f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0198 : Tree := (.leaf [o29x149, o29x1174, o29x121, o29x742])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0199 : Tree := (.leaf
    [o29x149,o29x244,o29x186,o29x1174,o29x1147,o29x278,o29x1149])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0200 : Tree := (.leaf [o29x472, o29x1174, o29x712, o29x121,
    o29x742, o29x347, o29x499, o29x601, o29x648,
   o29x404, o29x605])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0201 : Tree := (.leaf
    [o29x149,o29x244,o29x1147,o29x278,o29x742,o29x499,o29x405,o29x605])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0202 : Tree := (.split [o29x555, o29x320, o29x375, o29x885,
    o29x669, o29x488, o29x549, o29x562, o29x333,
   o29x464, o29x1180] q29x0f5_part_0198 q29x0f5_part_0199 q29x0f5_part_0200 q29x0f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0203 : Tree := (.split [o29x554, o29x319, o29x475, o29x110,
    o29x354, o29x47, o29x340, o29x559, o29x158,
   o29x520, o29x654, o29x1129, o29x60, o29x1130, o29x586, o29x606, o29x643, o29x655, o29x315,
   o29x350] q29x0f5_part_0187 q29x0f5_part_0192 q29x0f5_part_0197 q29x0f5_part_0202)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0204 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0205 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0206 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0207 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0208 : Tree := (.split [o29x254, o29x721, o29x340, o29x735,
    o29x258,
   o29x383, o29x712, o29x695, o29x696, o29x740, o29x99] q29x0f5_part_0204 q29x0f5_part_0205
    q29x0f5_part_0206 q29x0f5_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0209 : Tree := (.leaf [o29x554, o29x721,
   o29x1174, o29x735, o29x695])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0210 : Tree := (.leaf
    [o29x554,o29x320,o29x476,o29x1174,o29x581,o29x675])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0211 : Tree := (.leaf [o29x632,o29x320,o29x735,o29x427])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0212 : Tree := (.leaf [o29x632,o29x320,o29x427])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0213 : Tree := (.split [o29x472, o29x340, o29x258, o29x482,
    o29x712, o29x561, o29x99] q29x0f5_part_0209 q29x0f5_part_0210 q29x0f5_part_0211
    q29x0f5_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0214 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0215 : Tree := (.leaf [o29x258,o29x675])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0216 : Tree := (.leaf [o29x258])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0217 : Tree := (.leaf [o29x258,o29x675])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0218 : Tree := (.leaf [o29x674])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0219 : Tree := (.split
    [o29x371,o29x632,o29x320,o29x633,o29x482,o29x383,o29x427] q29x0f5_part_0215 q29x0f5_part_0216
    q29x0f5_part_0217 q29x0f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0220 : Tree := (.split [o29x319, o29x540, o29x354, o29x188,
    o29x1173, o29x375, o29x379, o29x518, o29x420,
   o29x669, o29x653, o29x491, o29x520, o29x549, o29x1129, o29x388, o29x665, o29x742, o29x757,
   o29x600, o29x347, o29x638, o29x606, o29x438, o29x502, o29x391, o29x676, o29x398, o29x655,
   o29x667, o29x404, o29x405, o29x407] q29x0f5_part_0208 q29x0f5_part_0213 q29x0f5_part_0214
    q29x0f5_part_0219)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0221 : Tree := (.leaf [o29x1174, o29x712, o29x192, o29x398])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0222 : Tree := (.leaf [o29x712,o29x740,o29x195])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0223 : Tree := (.leaf
    [o29x712,o29x427,o29x740,o29x398,o29x407])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0224 : Tree := (.leaf [o29x555,o29x427,o29x674])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0225 : Tree := (.split [o29x554, o29x379, o29x653, o29x581,
    o29x347, o29x648,
   o29x315] q29x0f5_part_0221 q29x0f5_part_0222 q29x0f5_part_0223 q29x0f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0226 : Tree := (.leaf [o29x333, o29x347,
   o29x648, o29x674])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0227 : Tree := (.leaf [o29x514,o29x588])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0228 : Tree := (.leaf [o29x427,o29x347,o29x648,o29x674])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0229 : Tree := (.leaf [o29x514,o29x588,o29x427,o29x648])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0230 : Tree := (.split [o29x554, o29x555, o29x581, o29x195,
    o29x601, o29x315] q29x0f5_part_0226 q29x0f5_part_0227 q29x0f5_part_0228 q29x0f5_part_0229)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0231 : Tree := (.leaf [o29x554, o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0232 : Tree := (.leaf [o29x554,o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0233 : Tree := (.leaf [o29x383])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0235 : Tree := (.split [o29x632, o29x633, o29x379, o29x653,
    o29x427, o29x347, o29x648, o29x674] q29x0f5_part_0231 q29x0f5_part_0232 q29x0f5_part_0233
    q29x0f5_part_0234)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0236 : Tree := (.leaf [o29x379, o29x581,
   o29x347, o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0237 : Tree := (.leaf [o29x581,o29x333,o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0238 : Tree := (.leaf [o29x632,o29x379,o29x347])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0239 : Tree := (.leaf [o29x470])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0240 : Tree := (.split [o29x554, o29x555, o29x427, o29x601,
    o29x648, o29x674] q29x0f5_part_0236 q29x0f5_part_0237 q29x0f5_part_0238 q29x0f5_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0241 : Tree := (.split [o29x472, o29x319, o29x320, o29x476,
    o29x540, o29x354, o29x188, o29x375, o29x340,
   o29x418, o29x482, o29x518, o29x420, o29x669, o29x488, o29x426, o29x520, o29x549, o29x584,
   o29x665, o29x742, o29x561, o29x562, o29x499, o29x606, o29x438, o29x655, o29x404, o29x405,
   o29x464, o29x605, o29x1180] q29x0f5_part_0225 q29x0f5_part_0230 q29x0f5_part_0235
    q29x0f5_part_0240)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0242 : Tree := (.split [o29x595, o29x553, o29x666, o29x356,
    o29x200, o29x411, o29x150, o29x650, o29x269,
   o29x108, o29x474, o29x199, o29x556, o29x343, o29x515, o29x737, o29x206, o29x688, o29x722,
   o29x613, o29x713, o29x123, o29x191, o29x428, o29x583, o29x1137, o29x743, o29x607, o29x563,
   o29x599, o29x1168, o29x346, o29x352, o29x1132, o29x552, o29x1169, o29x1170, o29x218, o29x672,
   o29x1171, o29x662, o29x221, o29x1172, o29x511, o29x664, o29x758, o29x469] q29x0f5_part_0182
    q29x0f5_part_0203 q29x0f5_part_0220 q29x0f5_part_0241)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0243 : Tree := (.leaf [o29x202, o29x267])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0244 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0245 : Tree := (.leaf [o29x411,o29x278,o29x1180])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0246 : Tree := (.leaf [o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0247 : Tree := (.split [o29x254, o29x201,
   o29x269, o29x108, o29x199, o29x343, o29x820, o29x1129, o29x1137, o29x606, o29x221]
    q29x0f5_part_0243 q29x0f5_part_0244 q29x0f5_part_0245 q29x0f5_part_0246)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0248 : Tree := (.leaf [o29x255,o29x254])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0249 : Tree := (.leaf [o29x356,
   o29x820, o29x1180])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0250 : Tree := (.leaf [o29x513,o29x514,o29x259,o29x1188])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0251 : Tree := (.leaf [o29x356,o29x513,o29x514])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0252 : Tree := (.leaf [o29x513,o29x514,o29x599])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0253 : Tree := (.split [o29x666, o29x411, o29x269, o29x108,
    o29x474, o29x199, o29x343, o29x354, o29x669,
   o29x278, o29x1137, o29x606, o29x438, o29x1187, o29x453, o29x221, o29x511] q29x0f5_part_0249
    q29x0f5_part_0250 q29x0f5_part_0251 q29x0f5_part_0252)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0254 : Tree := (.leaf [o29x255, o29x40, o29x196, o29x1187,
    o29x1189])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0255 : Tree := (.leaf [o29x255,o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0256 : Tree := (.leaf
    [o29x666,o29x269,o29x343,o29x196,o29x1190,o29x1187,o29x453,o29x1126])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0257 : Tree := (.leaf [o29x255,o29x40,o29x196])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0258 : Tree := (.split [o29x513, o29x474, o29x514, o29x354,
    o29x669, o29x278, o29x259, o29x492, o29x1137,
   o29x606, o29x438, o29x927, o29x451] q29x0f5_part_0254 q29x0f5_part_0255 q29x0f5_part_0256
    q29x0f5_part_0257)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0259 : Tree := (.split [o29x595, o29x553, o29x200, o29x149,
    o29x319, o29x150, o29x650, o29x186, o29x110, o29x340,
   o29x859, o29x488, o29x588, o29x208, o29x589, o29x519, o29x1148, o29x157, o29x191, o29x1149,
   o29x733, o29x281, o29x248, o29x608, o29x637, o29x862, o29x1152, o29x717, o29x670, o29x239,
   o29x1184, o29x1185, o29x662, o29x403, o29x315, o29x1186, o29x350] q29x0f5_part_0247
    q29x0f5_part_0248 q29x0f5_part_0253 q29x0f5_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0260 : Tree := (.leaf [o29x595])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0261 : Tree := (.leaf [o29x88])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0262 : Tree := (.leaf [o29x595])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0263 : Tree := (.leaf [o29x88])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0264 : Tree := (.split [o29x319, o29x697, o29x1189,
   o29x660] q29x0f5_part_0260 q29x0f5_part_0261 q29x0f5_part_0262 q29x0f5_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0265 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0266 : Tree := (.leaf [o29x486])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0267 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0268 : Tree := (.leaf [o29x486])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0269 : Tree := (.split
    [o29x42,o29x124,o29x697,o29x293,o29x902,o29x88,o29x176] q29x0f5_part_0265 q29x0f5_part_0266
    q29x0f5_part_0267 q29x0f5_part_0268)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0270 : Tree := (.leaf [o29x595])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0271 : Tree := (.leaf [o29x88])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0272 : Tree := (.leaf [o29x595])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0273 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0274 : Tree := (.split [o29x319,o29x1189] q29x0f5_part_0270
    q29x0f5_part_0271 q29x0f5_part_0272 q29x0f5_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0275 : Tree := (.leaf [o29x651,o29x124])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0276 : Tree := (.leaf [o29x486,o29x124,o29x902,o29x232])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0277 : Tree := (.leaf [o29x319])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0278 : Tree := (.leaf [o29x412,o29x486,o29x124,o29x505])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0279 : Tree := (.split [o29x42,o29x293,o29x88]
    q29x0f5_part_0275 q29x0f5_part_0276 q29x0f5_part_0277 q29x0f5_part_0278)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0280 : Tree := (.split [o29x255, o29x235, o29x40, o29x236,
    o29x201, o29x150, o29x202, o29x186, o29x110,
   o29x415, o29x420, o29x597, o29x363, o29x519, o29x157, o29x259, o29x191, o29x1149, o29x733,
   o29x248, o29x440, o29x879, o29x1191, o29x880, o29x74] q29x0f5_part_0264 q29x0f5_part_0269
    q29x0f5_part_0274 q29x0f5_part_0279)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0281 : Tree := (.leaf [o29x356, o29x149, o29x343, o29x742])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0282 : Tree := (.leaf [o29x186,o29x343,o29x859,o29x1126])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0283 : Tree := (.leaf
    [o29x472,o29x356,o29x742,o29x1126,o29x297])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0284 : Tree := (.leaf [o29x473,o29x1193,o29x859])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0285 : Tree := (.split [o29x666, o29x200, o29x513, o29x650,
    o29x269, o29x108, o29x199, o29x110, o29x385,
   o29x599, o29x1187, o29x1192, o29x315] q29x0f5_part_0281 q29x0f5_part_0282 q29x0f5_part_0283
    q29x0f5_part_0284)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0286 : Tree := (.leaf [o29x666,
   o29x200, o29x1193, o29x599, o29x1190, o29x1187])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0287 : Tree := (.leaf [o29x255,o29x490])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0288 : Tree := (.leaf
    [o29x200,o29x1193,o29x490,o29x599,o29x1190])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0289 : Tree := (.leaf [o29x255,o29x490,o29x466])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0290 : Tree := (.split [o29x473, o29x513, o29x650, o29x186,
    o29x110, o29x859, o29x208, o29x589, o29x423,
   o29x191, o29x1149, o29x608, o29x1191, o29x1185, o29x463, o29x315, o29x350] q29x0f5_part_0286
    q29x0f5_part_0287 q29x0f5_part_0288 q29x0f5_part_0289)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0291 : Tree := (.leaf [o29x666, o29x356, o29x742])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0292 : Tree := (.leaf [o29x608])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0293 : Tree := (.leaf [o29x666,o29x356,o29x742])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0294 : Tree := (.leaf [o29x430,o29x608])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0295 : Tree := (.split [o29x472, o29x473, o29x200, o29x513,
    o29x410, o29x108, o29x199, o29x385, o29x208,
   o29x427, o29x549, o29x452, o29x315] q29x0f5_part_0291 q29x0f5_part_0292 q29x0f5_part_0293
    q29x0f5_part_0294)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0296 : Tree := (.leaf [o29x208,
   o29x1190, o29x1185, o29x315, o29x350])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0297 : Tree := (.leaf
    [o29x568,o29x587,o29x1185,o29x315,o29x350])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0298 : Tree := (.leaf [o29x472,o29x568,o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0299 : Tree := (.leaf [o29x568])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0300 : Tree := (.split [o29x473, o29x513, o29x410, o29x1194,
    o29x385, o29x490, o29x589, o29x423, o29x1120,
   o29x427, o29x608, o29x599, o29x565, o29x522, o29x452, o29x463, o29x904] q29x0f5_part_0296
    q29x0f5_part_0297 q29x0f5_part_0298 q29x0f5_part_0299)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0301 : Tree := (.split [o29x595, o29x553, o29x319, o29x411,
    o29x150, o29x474, o29x514, o29x354, o29x154,
   o29x414, o29x340, o29x196, o29x482, o29x344, o29x669, o29x488, o29x588, o29x278, o29x519,
   o29x281, o29x492, o29x1137, o29x495, o29x607, o29x563, o29x566, o29x606, o29x438, o29x552,
   o29x239, o29x231, o29x451, o29x453, o29x655, o29x662, o29x221, o29x298, o29x605, o29x511]
    q29x0f5_part_0285 q29x0f5_part_0290 q29x0f5_part_0295 q29x0f5_part_0300)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0302 : Tree := (.leaf [o29x553, o29x196, o29x259,
   o29x453, o29x315])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0303 : Tree := (.leaf [o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0304 : Tree := (.leaf
    [o29x553,o29x196,o29x453,o29x315,o29x350])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0305 : Tree := (.leaf [o29x196,o29x516,o29x453,o29x466])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0306 : Tree := (.split [o29x255, o29x595,
   o29x292, o29x1148, o29x157, o29x1191, o29x1185, o29x752] q29x0f5_part_0302 q29x0f5_part_0303
    q29x0f5_part_0304 q29x0f5_part_0305)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0307 : Tree := (.leaf [o29x235, o29x110, o29x733, o29x88])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0308 : Tree := (.leaf [o29x235,o29x42,o29x844,o29x363])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0309 : Tree := (.leaf [o29x844,o29x1148,o29x733])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0310 : Tree := (.leaf [o29x235,o29x844])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0311 : Tree := (.split [o29x255, o29x40, o29x573, o29x516,
    o29x292, o29x157, o29x879, o29x568, o29x1191,
   o29x505, o29x294, o29x285, o29x578, o29x466] q29x0f5_part_0307 q29x0f5_part_0308
    q29x0f5_part_0309 q29x0f5_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0312 : Tree := (.leaf [o29x553])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0313 : Tree := (.leaf [o29x516,o29x292,o29x1191])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0314 : Tree := (.leaf [o29x553])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0315 : Tree := (.leaf [o29x516,o29x587])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0316 : Tree := (.split [o29x255, o29x595, o29x196, o29x157,
    o29x568, o29x452, o29x453, o29x461, o29x466] q29x0f5_part_0312 q29x0f5_part_0313
    q29x0f5_part_0314 q29x0f5_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0317 : Tree := (.leaf [o29x157, o29x879, o29x1191, o29x452,
   o29x523])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0318 : Tree := (.leaf [o29x472,o29x157,o29x879])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0319 : Tree := (.leaf
    [o29x410,o29x478,o29x157,o29x395,o29x523])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0320 : Tree := (.leaf [o29x472,o29x410,o29x478,o29x395])
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0321 : Tree := (.split [o29x255, o29x40, o29x374, o29x573,
    o29x516, o29x844, o29x423, o29x568, o29x587,
   o29x505, o29x453, o29x294, o29x285, o29x578] q29x0f5_part_0317 q29x0f5_part_0318
    q29x0f5_part_0319 q29x0f5_part_0320)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0322 : Tree := (.split [o29x236, o29x473, o29x513, o29x149,
    o29x411, o29x474, o29x186, o29x514, o29x1193,
   o29x354, o29x154, o29x412, o29x415, o29x416, o29x417, o29x340, o29x482, o29x420, o29x597,
   o29x669, o29x859, o29x488, o29x588, o29x278, o29x490, o29x589, o29x560, o29x519, o29x280,
   o29x281, o29x608, o29x564, o29x214, o29x565, o29x566, o29x438, o29x440, o29x845, o29x937,
   o29x503, o29x239, o29x880, o29x451, o29x506, o29x524, o29x592, o29x593, o29x509, o29x538,
   o29x460, o29x463, o29x572, o29x904, o29x298, o29x1195, o29x468] q29x0f5_part_0306
    q29x0f5_part_0311 q29x0f5_part_0316 q29x0f5_part_0321)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0323 : Tree := (.split [o29x554, o29x555, o29x320, o29x244,
    o29x475, o29x299, o29x557, o29x596, o29x375,
   o29x546, o29x1147, o29x941, o29x1143, o29x190, o29x683, o29x484, o29x518, o29x1162, o29x684,
   o29x882, o29x559, o29x581, o29x759, o29x834, o29x738, o29x158, o29x548, o29x1146, o29x714,
   o29x194, o29x755, o29x159, o29x739, o29x583, o29x534, o29x590, o29x584, o29x521, o29x561,
   o29x562, o29x333, o29x586, o29x1181, o29x642, o29x883, o29x537, o29x456, o29x83, o29x527,
   o29x1182, o29x288, o29x895, o29x464, o29x1183, o29x594, o29x1165, o29x905, o29x529]
    q29x0f5_part_0259 q29x0f5_part_0280 q29x0f5_part_0301 q29x0f5_part_0322)
/-- Generated certificate helper. -/
noncomputable def q29x0f5_part_0324 : Tree := (.split [] q29x0f5_part_0080 q29x0f5_part_0161
    q29x0f5_part_0242 q29x0f5_part_0323)

/-- Generated certificate tree. -/
noncomputable def q29x0f5 : Tree := q29x0f5_part_0324
theorem okq29x0f5 : (covered 29 dirs29 (0, 1, 3) (0, 0, -1) (1, 1, 0) q29x0f5 |||
  (sunMask% [
      "8z287/10408z14/200204z30/24z24/83000000080001020600000040001082z61/cz11/c00000",
      "0820000000020008z208/8z15/20000400000040000018z77/1002z66/21z36/8z19/400082080",
      "010000004z68/4z102/4z36/111z52/22z14/880000000002z81/404z13/1z280/8z258/21z38/",
      "2000018800102z15/10ez55/100000020004z228/102401z21/1z33/8z293/41z56/8z157/4z20",
      "6/1z59/4z458/2z19/1z17/3z13/202z38/800000001z109/12408a18z14/40c00410008z12/cz",
      "10/808a08000000004z14/10a0800000000820004000040000001z16/10008z24/1001z14/8z14",
      "/2001z10/4000000008z69/8z10/8z28/880c004z14/9042160000010000000440160000080000",
      "00040400000001z15/5800400000000010000000c200008008z19/4000002z13/2001z34/10008",
      "0000000002000000004z221/c004z16/6002z23/800004z26/881840c0000000001000000002z3",
      "44/108z42/1z26/8000012z19/2000140008028z39/4z35/2z784/801z22/2z35/8048z41/4410",
      "0040020008z23/2z28/1z46/400004z53/1002z10/105000000008z145/1z141/1z217/4z52/40",
      "00280400808z44/c28z37/200000001z277/41z38/4z235/1049z45/4z24/1z221/42z136/4000",
      "00c0000010000004z76/10008z24/4208000006z50/820000018000000400000001z59/1z134/4",
      "z34/4404z69/888z10/20000000800001000014z16/200az13/10008z32/400000000414000000",
      "000500000001az150/801z29/8z34/180100000010000002008z56/1z327/8z330/22z11/8z12/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
