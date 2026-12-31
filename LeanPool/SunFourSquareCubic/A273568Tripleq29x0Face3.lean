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


/-- Subdivision tree `q29x0f3` for the tripleq29x0face3 case. -/
noncomputable def q29x0f3_part_0000 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0001 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0002 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0003 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0004 : Tree := (.leaf [o29x557,o29x811,o29x812])
noncomputable def q29x0f3_part_0005 : Tree := (.leaf [o29x557,o29x811,o29x813,o29x15])
noncomputable def q29x0f3_part_0006 : Tree := (.split
    [o29x256,o29x257,o29x292,o29x233,o29x809,o29x810,o29x243] q29x0f3_part_0002 q29x0f3_part_0003
    q29x0f3_part_0004 q29x0f3_part_0005)
noncomputable def q29x0f3_part_0007 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0008 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0009 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0010 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0011 : Tree := (.split
    [o29x814,o29x811,o29x15,o29x809,o29x810,o29x815,o29x816] q29x0f3_part_0007 q29x0f3_part_0008
    q29x0f3_part_0009 q29x0f3_part_0010)
noncomputable def q29x0f3_part_0012 : Tree := (.split [o29x2, o29x291, o29x105, o29x41,
    o29x790, o29x791, o29x109,
    o29x151, o29x7, o29x792, o29x532, o29x793, o29x115, o29x275, o29x172, o29x794, o29x795,
    o29x796, o29x797, o29x798, o29x799, o29x329, o29x305, o29x614, o29x124, o29x800, o29x161,
    o29x801, o29x802, o29x803, o29x804, o29x805, o29x806, o29x314, o29x217, o29x807, o29x808,
    o29x146] q29x0f3_part_0000 q29x0f3_part_0001 q29x0f3_part_0006 q29x0f3_part_0011)
noncomputable def q29x0f3_part_0013 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0014 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0015 : Tree := (.leaf [o29x39])
noncomputable def q29x0f3_part_0016 : Tree := (.leaf [o29x189,o29x588,o29x824])
noncomputable def q29x0f3_part_0017 : Tree := (.leaf
    [o29x588,o29x824,o29x806,o29x825,o29x826])
noncomputable def q29x0f3_part_0018 : Tree := (.split [o29x42, o29x7, o29x822, o29x276,
    o29x797, o29x158, o29x80, o29x812, o29x136, o29x88,
   o29x38, o29x91, o29x823, o29x288] q29x0f3_part_0014 q29x0f3_part_0015 q29x0f3_part_0016
    q29x0f3_part_0017)
noncomputable def q29x0f3_part_0019 : Tree := (.leaf [o29x797, o29x800, o29x828, o29x802,
    o29x80, o29x88, o29x38])
noncomputable def q29x0f3_part_0020 : Tree := (.leaf [o29x235,o29x80,o29x38])
noncomputable def q29x0f3_part_0021 : Tree := (.leaf [o29x235,o29x80,o29x829])
noncomputable def q29x0f3_part_0022 : Tree := (.leaf [o29x235,o29x802,o29x80])
noncomputable def q29x0f3_part_0023 : Tree := (.split [o29x42, o29x202, o29x7, o29x189,
    o29x588, o29x158, o29x827, o29x824, o29x812, o29x288] q29x0f3_part_0019 q29x0f3_part_0020
    q29x0f3_part_0021 q29x0f3_part_0022)
noncomputable def q29x0f3_part_0024 : Tree := (.leaf [o29x614, o29x810, o29x288])
noncomputable def q29x0f3_part_0025 : Tree := (.leaf [o29x80,o29x288])
noncomputable def q29x0f3_part_0026 : Tree := (.leaf [o29x614,o29x810,o29x288])
noncomputable def q29x0f3_part_0027 : Tree := (.leaf [o29x614,o29x810])
noncomputable def q29x0f3_part_0028 : Tree := (.split [o29x790, o29x202, o29x7, o29x830,
    o29x797, o29x588, o29x800, o29x828, o29x802, o29x812,
   o29x806, o29x38, o29x807] q29x0f3_part_0024 q29x0f3_part_0025 q29x0f3_part_0026
    q29x0f3_part_0027)
noncomputable def q29x0f3_part_0029 : Tree := (.split [o29x2, o29x291, o29x105, o29x256,
    o29x41, o29x149, o29x4, o29x151, o29x792, o29x532,
   o29x817, o29x818, o29x48, o29x115, o29x275, o29x172, o29x819, o29x257, o29x820, o29x226,
   o29x292, o29x233, o29x55, o29x124, o29x161, o29x74, o29x803, o29x821, o29x314, o29x285,
   o29x232, o29x243, o29x217, o29x808, o29x146] q29x0f3_part_0013 q29x0f3_part_0018
    q29x0f3_part_0023 q29x0f3_part_0028)
noncomputable def q29x0f3_part_0030 : Tree := (.leaf [o29x7, o29x161])
noncomputable def q29x0f3_part_0031 : Tree := (.leaf [o29x235,o29x7,o29x830])
noncomputable def q29x0f3_part_0032 : Tree := (.leaf [o29x235,o29x824])
noncomputable def q29x0f3_part_0033 : Tree := (.leaf [o29x235,o29x7])
noncomputable def q29x0f3_part_0034 : Tree := (.split [o29x2, o29x291, o29x41, o29x790,
   o29x791, o29x4, o29x151, o29x792, o29x115, o29x257, o29x797, o29x226, o29x614, o29x800,
   o29x802, o29x803, o29x314] q29x0f3_part_0030 q29x0f3_part_0031 q29x0f3_part_0032
    q29x0f3_part_0033)
noncomputable def q29x0f3_part_0035 : Tree := (.leaf [o29x7])
noncomputable def q29x0f3_part_0036 : Tree := (.leaf [o29x299])
noncomputable def q29x0f3_part_0037 : Tree := (.leaf [o29x299,o29x838])
noncomputable def q29x0f3_part_0038 : Tree := (.leaf [o29x299,o29x802])
noncomputable def q29x0f3_part_0039 : Tree := (.split [o29x235, o29x2, o29x291, o29x42,
    o29x4, o29x151, o29x115, o29x800, o29x827, o29x824,
   o29x314, o29x285, o29x631] q29x0f3_part_0035 q29x0f3_part_0036 q29x0f3_part_0037
    q29x0f3_part_0038)
noncomputable def q29x0f3_part_0040 : Tree := (.leaf [o29x2,
   o29x42, o29x800])
noncomputable def q29x0f3_part_0041 : Tree := (.leaf
    [o29x40,o29x42,o29x843,o29x259,o29x800])
noncomputable def q29x0f3_part_0042 : Tree := (.leaf [o29x40,o29x472,o29x843])
noncomputable def q29x0f3_part_0043 : Tree := (.leaf [o29x40,o29x800,o29x582])
noncomputable def q29x0f3_part_0044 : Tree := (.split [o29x235, o29x236, o29x186, o29x299,
    o29x414, o29x614, o29x424, o29x56, o29x426,
   o29x827, o29x802, o29x839, o29x840, o29x841, o29x824, o29x842, o29x88, o29x631] q29x0f3_part_0040
    q29x0f3_part_0041 q29x0f3_part_0042 q29x0f3_part_0043)
noncomputable def q29x0f3_part_0045 : Tree := (.leaf [o29x2, o29x531, o29x4, o29x115])
noncomputable def q29x0f3_part_0046 : Tree := (.leaf [o29x2,o29x4,o29x115,o29x844,o29x824])
noncomputable def q29x0f3_part_0047 : Tree := (.leaf [o29x2,o29x844,o29x582])
noncomputable def q29x0f3_part_0048 : Tree := (.leaf [o29x2,o29x531,o29x115,o29x582])
noncomputable def q29x0f3_part_0049 : Tree := (.split [o29x235, o29x291, o29x149, o29x414,
    o29x843, o29x614, o29x424, o29x800, o29x619,
   o29x802, o29x840, o29x841, o29x842, o29x631] q29x0f3_part_0045 q29x0f3_part_0046
    q29x0f3_part_0047 q29x0f3_part_0048)
noncomputable def q29x0f3_part_0050 : Tree := (.split [o29x105, o29x256, o29x202, o29x557,
    o29x532, o29x817, o29x48, o29x275, o29x172,
   o29x831, o29x832, o29x813, o29x11, o29x833, o29x820, o29x588, o29x292, o29x233, o29x834,
   o29x322, o29x124, o29x835, o29x836, o29x806, o29x829, o29x837, o29x301, o29x810, o29x232,
   o29x243, o29x217, o29x461, o29x807, o29x808] q29x0f3_part_0034 q29x0f3_part_0039
    q29x0f3_part_0044 q29x0f3_part_0049)
noncomputable def q29x0f3_part_0051 : Tree := (.leaf [o29x856, o29x15, o29x124, o29x804])
noncomputable def q29x0f3_part_0052 : Tree := (.leaf
    [o29x105,o29x256,o29x233,o29x124,o29x804])
noncomputable def q29x0f3_part_0053 : Tree := (.leaf
    [o29x256,o29x557,o29x843,o29x856,o29x124,o29x461])
noncomputable def q29x0f3_part_0054 : Tree := (.leaf [o29x256,o29x843,o29x856,o29x461])
noncomputable def q29x0f3_part_0055 : Tree := (.split [o29x291, o29x531, o29x7,
   o29x852, o29x305, o29x853, o29x127, o29x801, o29x809, o29x854, o29x79, o29x855, o29x217,
   o29x296] q29x0f3_part_0051 q29x0f3_part_0052 q29x0f3_part_0053 q29x0f3_part_0054)
noncomputable def q29x0f3_part_0056 : Tree := (.leaf [o29x531, o29x293, o29x809, o29x243])
noncomputable def q29x0f3_part_0057 : Tree := (.leaf [o29x809,o29x829,o29x243])
noncomputable def q29x0f3_part_0058 : Tree := (.leaf
    [o29x531,o29x843,o29x293,o29x838,o29x243])
noncomputable def q29x0f3_part_0059 : Tree := (.leaf
    [o29x531,o29x843,o29x293,o29x809,o29x838])
noncomputable def q29x0f3_part_0060 : Tree := (.split [o29x291, o29x105, o29x256, o29x557,
    o29x7, o29x48, o29x813, o29x233, o29x305, o29x124,
   o29x127, o29x801, o29x314, o29x217] q29x0f3_part_0056 q29x0f3_part_0057 q29x0f3_part_0058
    q29x0f3_part_0059)
noncomputable def q29x0f3_part_0061 : Tree := (.leaf [o29x7, o29x305, o29x124, o29x801,
   o29x809, o29x79])
noncomputable def q29x0f3_part_0062 : Tree := (.leaf [o29x235,o29x105,o29x305])
noncomputable def q29x0f3_part_0063 : Tree := (.leaf
    [o29x235,o29x414,o29x48,o29x486,o29x124,o29x582,o29x79])
noncomputable def q29x0f3_part_0064 : Tree := (.leaf [o29x235,o29x478,o29x582])
noncomputable def q29x0f3_part_0065 : Tree := (.split [o29x171, o29x531, o29x555, o29x557,
    o29x843, o29x856, o29x834, o29x424, o29x293,
   o29x838, o29x217, o29x296, o29x461, o29x178] q29x0f3_part_0061 q29x0f3_part_0062
    q29x0f3_part_0063 q29x0f3_part_0064)
noncomputable def q29x0f3_part_0066 : Tree := (.leaf [o29x7, o29x305, o29x809, o29x79,
    o29x217])
noncomputable def q29x0f3_part_0067 : Tree := (.leaf
    [o29x557,o29x7,o29x305,o29x809,o29x79,o29x217,o29x296])
noncomputable def q29x0f3_part_0068 : Tree := (.leaf [o29x410,o29x557,o29x857])
noncomputable def q29x0f3_part_0069 : Tree := (.leaf [o29x410,o29x7,o29x809,o29x857])
noncomputable def q29x0f3_part_0070 : Tree := (.split [o29x171, o29x531, o29x555, o29x478,
    o29x843, o29x856, o29x834, o29x424, o29x293,
   o29x582, o29x838, o29x461] q29x0f3_part_0066 q29x0f3_part_0067 q29x0f3_part_0068
    q29x0f3_part_0069)
noncomputable def q29x0f3_part_0071 : Tree := (.split [o29x2, o29x41, o29x790, o29x791,
    o29x202, o29x792, o29x115, o29x275, o29x811, o29x794,
   o29x795, o29x558, o29x517, o29x796, o29x797, o29x833, o29x820, o29x799, o29x614, o29x800,
   o29x845, o29x568, o29x31, o29x846, o29x847, o29x802, o29x569, o29x848, o29x803, o29x806,
   o29x849, o29x850, o29x851, o29x810, o29x808, o29x816] q29x0f3_part_0055 q29x0f3_part_0060
    q29x0f3_part_0065 q29x0f3_part_0070)
noncomputable def q29x0f3_part_0072 : Tree := (.split [o29x255, o29x473, o29x513, o29x201,
    o29x45, o29x612, o29x761, o29x762,
    o29x763, o29x118, o29x155, o29x277, o29x52, o29x764, o29x765, o29x766, o29x767, o29x768,
    o29x53, o29x490, o29x156, o29x769, o29x770, o29x771, o29x772, o29x773, o29x774, o29x165,
    o29x775, o29x630, o29x300, o29x776, o29x777, o29x778, o29x779, o29x780, o29x84, o29x781,
    o29x782, o29x783, o29x784, o29x629, o29x216, o29x785, o29x234, o29x786, o29x295, o29x787,
    o29x788, o29x789] q29x0f3_part_0012 q29x0f3_part_0029 q29x0f3_part_0050 q29x0f3_part_0071)
noncomputable def q29x0f3_part_0073 : Tree := (.leaf [o29x40, o29x49, o29x819, o29x169])
noncomputable def q29x0f3_part_0074 : Tree := (.leaf [o29x40,o29x49,o29x169])
noncomputable def q29x0f3_part_0075 : Tree := (.leaf [o29x235,o29x40])
noncomputable def q29x0f3_part_0076 : Tree := (.leaf [o29x235,o29x7,o29x772])
noncomputable def q29x0f3_part_0077 : Tree := (.split [o29x2,
   o29x291, o29x236, o29x473, o29x41, o29x761, o29x115, o29x763, o29x225, o29x777, o29x875,
   o29x80, o29x38, o29x146] q29x0f3_part_0073 q29x0f3_part_0074 q29x0f3_part_0075 q29x0f3_part_0076)
noncomputable def q29x0f3_part_0078 : Tree := (.leaf [o29x49,o29x763])
noncomputable def q29x0f3_part_0079 : Tree := (.leaf [o29x541])
noncomputable def q29x0f3_part_0080 : Tree := (.leaf [o29x541])
noncomputable def q29x0f3_part_0081 : Tree := (.leaf [o29x541,o29x763])
noncomputable def q29x0f3_part_0082 : Tree := (.split
    [o29x235,o29x40,o29x236,o29x41,o29x115,o29x194,o29x169] q29x0f3_part_0078 q29x0f3_part_0079
    q29x0f3_part_0080 q29x0f3_part_0081)
noncomputable def q29x0f3_part_0083 : Tree := (.leaf [o29x115])
noncomputable def q29x0f3_part_0084 : Tree := (.leaf [o29x115])
noncomputable def q29x0f3_part_0085 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0086 : Tree := (.leaf [o29x115])
noncomputable def q29x0f3_part_0087 : Tree := (.split
    [o29x235,o29x40,o29x236,o29x541,o29x763,o29x133,o29x169,o29x829] q29x0f3_part_0083
    q29x0f3_part_0084 q29x0f3_part_0085 q29x0f3_part_0086)
noncomputable def q29x0f3_part_0088 : Tree := (.leaf [o29x7, o29x772, o29x38])
noncomputable def q29x0f3_part_0089 : Tree := (.leaf [o29x40,o29x169])
noncomputable def q29x0f3_part_0090 : Tree := (.leaf [o29x169,o29x829,o29x538])
noncomputable def q29x0f3_part_0091 : Tree := (.leaf [o29x762,o29x772,o29x829])
noncomputable def q29x0f3_part_0092 : Tree := (.split [o29x235, o29x2, o29x236, o29x41,
    o29x115, o29x763, o29x764, o29x80, o29x812] q29x0f3_part_0088 q29x0f3_part_0089
    q29x0f3_part_0090 q29x0f3_part_0091)
noncomputable def q29x0f3_part_0093 : Tree := (.split [o29x255, o29x105, o29x201,
   o29x149, o29x42, o29x4, o29x299, o29x532, o29x47, o29x50, o29x275, o29x189, o29x832, o29x118,
   o29x119, o29x490, o29x156, o29x55, o29x867, o29x159, o29x58, o29x584, o29x161, o29x868,
   o29x74, o29x167, o29x869, o29x300, o29x870, o29x83, o29x871, o29x85, o29x88, o29x138, o29x234,
   o29x219, o29x786, o29x296, o29x872, o29x140, o29x222, o29x873, o29x874] q29x0f3_part_0077
    q29x0f3_part_0082 q29x0f3_part_0087 q29x0f3_part_0092)
noncomputable def q29x0f3_part_0094 : Tree := (.leaf [o29x255])
noncomputable def q29x0f3_part_0095 : Tree := (.leaf
    [o29x150,o29x113,o29x51,o29x245,o29x38])
noncomputable def q29x0f3_part_0096 : Tree := (.leaf
    [o29x150,o29x51,o29x535,o29x829,o29x38])
noncomputable def q29x0f3_part_0097 : Tree := (.leaf [o29x255])
noncomputable def q29x0f3_part_0098 : Tree := (.split [o29x41, o29x111, o29x115,
   o29x123, o29x72, o29x869, o29x91] q29x0f3_part_0094 q29x0f3_part_0095 q29x0f3_part_0096
    q29x0f3_part_0097)
noncomputable def q29x0f3_part_0099 : Tree := (.leaf [o29x41, o29x111, o29x38])
noncomputable def q29x0f3_part_0100 : Tree := (.leaf [o29x41,o29x115,o29x38])
noncomputable def q29x0f3_part_0101 : Tree := (.leaf [o29x255,o29x411])
noncomputable def q29x0f3_part_0102 : Tree := (.leaf [o29x111,o29x168,o29x829,o29x90])
noncomputable def q29x0f3_part_0103 : Tree := (.split [o29x150, o29x343, o29x113, o29x51,
    o29x123, o29x697, o29x231, o29x245, o29x91] q29x0f3_part_0099 q29x0f3_part_0100
    q29x0f3_part_0101 q29x0f3_part_0102)
noncomputable def q29x0f3_part_0104 : Tree := (.leaf [o29x168])
noncomputable def q29x0f3_part_0105 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0106 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0107 : Tree := (.leaf [o29x631])
noncomputable def q29x0f3_part_0108 : Tree := (.split
    [o29x255,o29x411,o29x123,o29x157,o29x697] q29x0f3_part_0104 q29x0f3_part_0105 q29x0f3_part_0106
    q29x0f3_part_0107)
noncomputable def q29x0f3_part_0109 : Tree := (.leaf [o29x115])
noncomputable def q29x0f3_part_0110 : Tree := (.leaf [o29x123,o29x231])
noncomputable def q29x0f3_part_0111 : Tree := (.leaf [o29x411,o29x157])
noncomputable def q29x0f3_part_0112 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0113 : Tree := (.split [o29x255,o29x869,o29x631]
    q29x0f3_part_0109 q29x0f3_part_0110 q29x0f3_part_0111 q29x0f3_part_0112)
noncomputable def q29x0f3_part_0114 : Tree := (.split [o29x235, o29x40, o29x105, o29x236,
    o29x201, o29x42, o29x244, o29x108, o29x202, o29x4,
   o29x203, o29x110, o29x299, o29x557, o29x152, o29x154, o29x541, o29x50, o29x189, o29x832,
   o29x118, o29x191, o29x194, o29x161, o29x876, o29x61, o29x64, o29x877, o29x878, o29x70, o29x71,
   o29x879, o29x131, o29x74, o29x133, o29x169, o29x83, o29x88] q29x0f3_part_0098 q29x0f3_part_0103
    q29x0f3_part_0108 q29x0f3_part_0113)
noncomputable def q29x0f3_part_0115 : Tree := (.leaf [o29x4, o29x869])
noncomputable def q29x0f3_part_0116 : Tree := (.leaf [o29x4,o29x157,o29x869])
noncomputable def q29x0f3_part_0117 : Tree := (.leaf [o29x157])
noncomputable def q29x0f3_part_0118 : Tree := (.leaf [o29x157,o29x869])
noncomputable def q29x0f3_part_0119 : Tree := (.split [o29x105, o29x108, o29x414, o29x161,
   o29x74, o29x631] q29x0f3_part_0115 q29x0f3_part_0116 q29x0f3_part_0117 q29x0f3_part_0118)
noncomputable def q29x0f3_part_0120 : Tree := (.leaf [o29x105, o29x4, o29x414,
   o29x697, o29x631])
noncomputable def q29x0f3_part_0121 : Tree := (.leaf [o29x105,o29x123,o29x697])
noncomputable def q29x0f3_part_0122 : Tree := (.leaf
    [o29x123,o29x548,o29x697,o29x251,o29x880])
noncomputable def q29x0f3_part_0123 : Tree := (.leaf [o29x105,o29x414,o29x631])
noncomputable def q29x0f3_part_0124 : Tree := (.split [o29x150, o29x108, o29x518, o29x157,
    o29x161, o29x74] q29x0f3_part_0120 q29x0f3_part_0121 q29x0f3_part_0122 q29x0f3_part_0123)
noncomputable def q29x0f3_part_0125 : Tree := (.leaf [o29x105, o29x631])
noncomputable def q29x0f3_part_0126 : Tree := (.leaf [o29x320,o29x475,o29x697])
noncomputable def q29x0f3_part_0127 : Tree := (.leaf [o29x320,o29x475,o29x414,o29x697])
noncomputable def q29x0f3_part_0128 : Tree := (.leaf [o29x105,o29x475,o29x631])
noncomputable def q29x0f3_part_0129 : Tree := (.split [o29x518, o29x363, o29x157, o29x548,
    o29x880, o29x74, o29x537, o29x454, o29x456] q29x0f3_part_0125 q29x0f3_part_0126
    q29x0f3_part_0127 q29x0f3_part_0128)
noncomputable def q29x0f3_part_0130 : Tree := (.leaf [o29x161,o29x74])
noncomputable def q29x0f3_part_0131 : Tree := (.leaf [o29x161,o29x74,o29x537])
noncomputable def q29x0f3_part_0132 : Tree := (.leaf [o29x472,o29x537,o29x92])
noncomputable def q29x0f3_part_0133 : Tree := (.leaf [o29x472,o29x537])
noncomputable def q29x0f3_part_0134 : Tree := (.split
    [o29x105,o29x414,o29x532,o29x157,o29x428,o29x631] q29x0f3_part_0130 q29x0f3_part_0131
    q29x0f3_part_0132 q29x0f3_part_0133)
noncomputable def q29x0f3_part_0135 : Tree := (.split [o29x255, o29x235, o29x40, o29x236,
    o29x201, o29x411, o29x42, o29x244, o29x186, o29x299,
   o29x557, o29x546, o29x189, o29x486, o29x597, o29x560, o29x259, o29x191, o29x590, o29x440,
   o29x845, o29x300, o29x88, o29x629, o29x538] q29x0f3_part_0119 q29x0f3_part_0124 q29x0f3_part_0129
    q29x0f3_part_0134)
noncomputable def q29x0f3_part_0136 : Tree := (.leaf [o29x762, o29x115, o29x772])
noncomputable def q29x0f3_part_0137 : Tree := (.leaf [o29x40])
noncomputable def q29x0f3_part_0138 : Tree := (.leaf [o29x40,o29x838])
noncomputable def q29x0f3_part_0139 : Tree := (.leaf [o29x40,o29x762,o29x838])
noncomputable def q29x0f3_part_0140 : Tree := (.split [o29x4, o29x763, o29x882, o29x764,
    o29x490,
   o29x156, o29x161, o29x74, o29x869, o29x783, o29x234] q29x0f3_part_0136 q29x0f3_part_0137
    q29x0f3_part_0138 q29x0f3_part_0139)
noncomputable def q29x0f3_part_0141 : Tree := (.leaf [o29x4, o29x763,
   o29x490, o29x74])
noncomputable def q29x0f3_part_0142 : Tree := (.leaf [o29x411,o29x4,o29x490,o29x74])
noncomputable def q29x0f3_part_0143 : Tree := (.leaf [o29x411,o29x884])
noncomputable def q29x0f3_part_0144 : Tree := (.leaf
    [o29x411,o29x4,o29x763,o29x490,o29x301])
noncomputable def q29x0f3_part_0145 : Tree := (.split [o29x40, o29x156, o29x161, o29x883,
    o29x133, o29x869, o29x169] q29x0f3_part_0141 q29x0f3_part_0142 q29x0f3_part_0143
    q29x0f3_part_0144)
noncomputable def q29x0f3_part_0146 : Tree := (.leaf [o29x763,o29x490,o29x869])
noncomputable def q29x0f3_part_0147 : Tree := (.leaf [o29x157,o29x161,o29x869])
noncomputable def q29x0f3_part_0148 : Tree := (.leaf [o29x472,o29x537])
noncomputable def q29x0f3_part_0149 : Tree := (.leaf [o29x472,o29x869])
noncomputable def q29x0f3_part_0150 : Tree := (.split
    [o29x40,o29x411,o29x546,o29x883,o29x301,o29x810] q29x0f3_part_0146 q29x0f3_part_0147
    q29x0f3_part_0148 q29x0f3_part_0149)
noncomputable def q29x0f3_part_0151 : Tree := (.leaf [o29x234])
noncomputable def q29x0f3_part_0152 : Tree := (.leaf [o29x411,o29x546,o29x234])
noncomputable def q29x0f3_part_0153 : Tree := (.leaf [o29x472,o29x546])
noncomputable def q29x0f3_part_0154 : Tree := (.leaf [o29x472,o29x546,o29x234])
noncomputable def q29x0f3_part_0155 : Tree := (.split
    [o29x40,o29x762,o29x763,o29x490,o29x156,o29x838,o29x783,o29x301] q29x0f3_part_0151
    q29x0f3_part_0152 q29x0f3_part_0153 q29x0f3_part_0154)
noncomputable def q29x0f3_part_0156 : Tree := (.split [o29x255, o29x235, o29x105, o29x236,
    o29x201, o29x42, o29x186, o29x299, o29x557,
   o29x414, o29x532, o29x189, o29x559, o29x813, o29x765, o29x259, o29x426, o29x868, o29x300,
   o29x88, o29x829, o29x631, o29x881] q29x0f3_part_0140 q29x0f3_part_0145 q29x0f3_part_0150
    q29x0f3_part_0155)
noncomputable def q29x0f3_part_0157 : Tree := (.split [o29x104, o29x148, o29x256, o29x151,
    o29x858, o29x204, o29x153, o29x45, o29x48, o29x172,
   o29x822, o29x257, o29x516, o29x155, o29x859, o29x796, o29x241, o29x345, o29x226, o29x292,
   o29x278, o29x233, o29x767, o29x322, o29x158, o29x124, o29x56, o29x209, o29x280, o29x281,
   o29x860, o29x62, o29x861, o29x608, o29x229, o29x214, o29x69, o29x862, o29x769, o29x618,
   o29x827, o29x863, o29x773, o29x864, o29x775, o29x630, o29x776, o29x293, o29x294, o29x824,
   o29x842, o29x865, o29x866, o29x285, o29x176, o29x232, o29x243, o29x217, o29x295, o29x460,
   o29x288, o29x808, o29x297, o29x289, o29x336, o29x298] q29x0f3_part_0093 q29x0f3_part_0114
    q29x0f3_part_0135 q29x0f3_part_0156)
noncomputable def q29x0f3_part_0158 : Tree := (.leaf [o29x105, o29x761, o29x582])
noncomputable def q29x0f3_part_0159 : Tree := (.leaf [o29x105,o29x189])
noncomputable def q29x0f3_part_0160 : Tree := (.leaf [o29x42,o29x189,o29x582])
noncomputable def q29x0f3_part_0161 : Tree := (.leaf [o29x582])
noncomputable def q29x0f3_part_0162 : Tree := (.split [o29x236, o29x762, o29x763, o29x118,
    o29x517, o29x769, o29x840, o29x630] q29x0f3_part_0158 q29x0f3_part_0159 q29x0f3_part_0160
    q29x0f3_part_0161)
noncomputable def q29x0f3_part_0163 : Tree := (.leaf [o29x105,o29x899])
noncomputable def q29x0f3_part_0164 : Tree := (.leaf [o29x105,o29x176])
noncomputable def q29x0f3_part_0165 : Tree := (.leaf [o29x518,o29x521,o29x899])
noncomputable def q29x0f3_part_0166 : Tree := (.leaf [o29x762,o29x118,o29x899])
noncomputable def q29x0f3_part_0167 : Tree := (.split
    [o29x236,o29x42,o29x189,o29x769,o29x630,o29x776] q29x0f3_part_0163 q29x0f3_part_0164
    q29x0f3_part_0165 q29x0f3_part_0166)
noncomputable def q29x0f3_part_0168 : Tree := (.leaf [o29x42, o29x374,
   o29x762, o29x118, o29x630])
noncomputable def q29x0f3_part_0169 : Tree := (.leaf [o29x42,o29x901])
noncomputable def q29x0f3_part_0170 : Tree := (.leaf [o29x42,o29x374,o29x118,o29x456])
noncomputable def q29x0f3_part_0171 : Tree := (.leaf [o29x374,o29x762,o29x118,o29x456])
noncomputable def q29x0f3_part_0172 : Tree := (.split [o29x236, o29x517, o29x521, o29x900,
    o29x509, o29x899, o29x527] q29x0f3_part_0168 q29x0f3_part_0169 q29x0f3_part_0170
    q29x0f3_part_0171)
noncomputable def q29x0f3_part_0173 : Tree := (.leaf [o29x236, o29x763, o29x769])
noncomputable def q29x0f3_part_0174 : Tree := (.leaf [o29x236,o29x769])
noncomputable def q29x0f3_part_0175 : Tree := (.leaf [o29x236])
noncomputable def q29x0f3_part_0176 : Tree := (.leaf [o29x478,o29x763,o29x806])
noncomputable def q29x0f3_part_0177 : Tree := (.split [o29x374, o29x762, o29x118, o29x517,
    o29x833, o29x820, o29x521, o29x840, o29x582,
   o29x456, o29x899] q29x0f3_part_0173 q29x0f3_part_0174 q29x0f3_part_0175 q29x0f3_part_0176)
noncomputable def q29x0f3_part_0178 : Tree := (.split [o29x255, o29x235,
   o29x40, o29x472, o29x555, o29x411, o29x202, o29x186, o29x299, o29x546, o29x48, o29x172,
   o29x597, o29x208, o29x767, o29x834, o29x56, o29x440, o29x879, o29x300, o29x824, o29x898,
   o29x631] q29x0f3_part_0162 q29x0f3_part_0167 q29x0f3_part_0172 q29x0f3_part_0177)
noncomputable def q29x0f3_part_0179 : Tree := (.leaf [o29x105, o29x176])
noncomputable def q29x0f3_part_0180 : Tree := (.leaf [o29x105,o29x454,o29x176])
noncomputable def q29x0f3_part_0181 : Tree := (.leaf [o29x521,o29x456,o29x176])
noncomputable def q29x0f3_part_0182 : Tree := (.leaf [o29x521,o29x456])
noncomputable def q29x0f3_part_0183 : Tree := (.split [o29x472, o29x48, o29x172, o29x518,
   o29x58, o29x300] q29x0f3_part_0179 q29x0f3_part_0180 q29x0f3_part_0181 q29x0f3_part_0182)
noncomputable def q29x0f3_part_0184 : Tree := (.leaf [o29x472, o29x110, o29x300])
noncomputable def q29x0f3_part_0185 : Tree := (.leaf [o29x150,o29x110,o29x48,o29x739])
noncomputable def q29x0f3_part_0186 : Tree := (.leaf [o29x150,o29x110,o29x739])
noncomputable def q29x0f3_part_0187 : Tree := (.leaf [o29x472,o29x300])
noncomputable def q29x0f3_part_0188 : Tree := (.split [o29x518, o29x684, o29x157, o29x191,
    o29x74, o29x454, o29x902, o29x456, o29x176] q29x0f3_part_0184 q29x0f3_part_0185
    q29x0f3_part_0186 q29x0f3_part_0187)
noncomputable def q29x0f3_part_0189 : Tree := (.leaf [o29x472,o29x48,o29x300])
noncomputable def q29x0f3_part_0190 : Tree := (.leaf
    [o29x484,o29x191,o29x739,o29x74,o29x902])
noncomputable def q29x0f3_part_0191 : Tree := (.leaf [o29x472,o29x484,o29x739])
noncomputable def q29x0f3_part_0192 : Tree := (.leaf
    [o29x472,o29x374,o29x48,o29x739,o29x300])
noncomputable def q29x0f3_part_0193 : Tree := (.split
    [o29x320,o29x474,o29x518,o29x157,o29x521,o29x456] q29x0f3_part_0189 q29x0f3_part_0190
    q29x0f3_part_0191 q29x0f3_part_0192)
noncomputable def q29x0f3_part_0194 : Tree := (.leaf [o29x518,o29x899])
noncomputable def q29x0f3_part_0195 : Tree := (.leaf [o29x518])
noncomputable def q29x0f3_part_0196 : Tree := (.leaf [o29x374,o29x518,o29x899])
noncomputable def q29x0f3_part_0197 : Tree := (.leaf [o29x374,o29x899])
noncomputable def q29x0f3_part_0198 : Tree := (.split
    [o29x472,o29x474,o29x48,o29x521,o29x300,o29x456] q29x0f3_part_0194 q29x0f3_part_0195
    q29x0f3_part_0196 q29x0f3_part_0197)
noncomputable def q29x0f3_part_0199 : Tree := (.split [o29x255, o29x235, o29x40, o29x236,
    o29x555, o29x149, o29x411, o29x42, o29x202, o29x186,
   o29x299, o29x546, o29x189, o29x206, o29x597, o29x259, o29x124, o29x548, o29x248, o29x440,
   o29x293, o29x175, o29x88, o29x851, o29x631] q29x0f3_part_0183 q29x0f3_part_0188 q29x0f3_part_0193
    q29x0f3_part_0198)
noncomputable def q29x0f3_part_0200 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0201 : Tree := (.leaf [o29x42,o29x518])
noncomputable def q29x0f3_part_0202 : Tree := (.leaf [o29x484,o29x577])
noncomputable def q29x0f3_part_0203 : Tree := (.leaf [o29x478])
noncomputable def q29x0f3_part_0204 : Tree := (.split [o29x235, o29x300, o29x899]
    q29x0f3_part_0200 q29x0f3_part_0201 q29x0f3_part_0202 q29x0f3_part_0203)
noncomputable def q29x0f3_part_0205 : Tree := (.leaf [o29x300])
noncomputable def q29x0f3_part_0206 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0207 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0208 : Tree := (.leaf [o29x526])
noncomputable def q29x0f3_part_0209 : Tree := (.split
    [o29x235,o29x42,o29x484,o29x518,o29x739] q29x0f3_part_0205 q29x0f3_part_0206 q29x0f3_part_0207
    q29x0f3_part_0208)
noncomputable def q29x0f3_part_0210 : Tree := (.leaf [o29x480, o29x879, o29x452, o29x526])
noncomputable def q29x0f3_part_0211 : Tree := (.leaf [o29x235,o29x42])
noncomputable def q29x0f3_part_0212 : Tree := (.leaf [o29x410,o29x478,o29x395])
noncomputable def q29x0f3_part_0213 : Tree := (.leaf [o29x410,o29x478,o29x480,o29x395])
noncomputable def q29x0f3_part_0214 : Tree := (.split [o29x320, o29x340, o29x482, o29x484,
    o29x423, o29x739, o29x587, o29x453, o29x577] q29x0f3_part_0210 q29x0f3_part_0211
    q29x0f3_part_0212 q29x0f3_part_0213)
noncomputable def q29x0f3_part_0215 : Tree := (.leaf [o29x235])
noncomputable def q29x0f3_part_0216 : Tree := (.leaf
    [o29x320,o29x423,o29x879,o29x587,o29x395])
noncomputable def q29x0f3_part_0217 : Tree := (.leaf
    [o29x320,o29x482,o29x423,o29x587,o29x395])
noncomputable def q29x0f3_part_0218 : Tree := (.leaf [o29x235])
noncomputable def q29x0f3_part_0219 : Tree := (.split
    [o29x410,o29x478,o29x480,o29x484,o29x453,o29x899,o29x469] q29x0f3_part_0215 q29x0f3_part_0216
    q29x0f3_part_0217 q29x0f3_part_0218)
noncomputable def q29x0f3_part_0220 : Tree := (.split [o29x255, o29x40, o29x472, o29x236,
    o29x555, o29x149, o29x411, o29x474, o29x202,
   o29x186, o29x475, o29x556, o29x374, o29x557, o29x412, o29x546, o29x180, o29x515, o29x205,
   o29x490, o29x844, o29x548, o29x159, o29x521, o29x440, o29x239, o29x506, o29x456, o29x829,
   o29x509, o29x527, o29x903, o29x463, o29x904, o29x298, o29x905, o29x467, o29x468]
    q29x0f3_part_0204 q29x0f3_part_0209 q29x0f3_part_0214 q29x0f3_part_0219)
noncomputable def q29x0f3_part_0221 : Tree := (.leaf [o29x763, o29x879, o29x806])
noncomputable def q29x0f3_part_0222 : Tree := (.leaf [o29x879,o29x175,o29x527])
noncomputable def q29x0f3_part_0223 : Tree := (.leaf [o29x236,o29x879])
noncomputable def q29x0f3_part_0224 : Tree := (.leaf [o29x376,o29x395])
noncomputable def q29x0f3_part_0225 : Tree := (.split [o29x255, o29x372, o29x40, o29x410,
    o29x478,
   o29x762, o29x833, o29x444, o29x911] q29x0f3_part_0221 q29x0f3_part_0222 q29x0f3_part_0223
    q29x0f3_part_0224)
noncomputable def q29x0f3_part_0226 : Tree := (.leaf [o29x478])
noncomputable def q29x0f3_part_0227 : Tree := (.leaf [])
noncomputable def q29x0f3_part_0228 : Tree := (.leaf [o29x478])
noncomputable def q29x0f3_part_0229 : Tree := (.leaf [o29x478])
noncomputable def q29x0f3_part_0230 : Tree := (.split
    [o29x255,o29x40,o29x236,o29x762,o29x180,o29x879,o29x300,o29x509] q29x0f3_part_0226
    q29x0f3_part_0227 q29x0f3_part_0228 q29x0f3_part_0229)
noncomputable def q29x0f3_part_0231 : Tree := (.leaf [o29x762,o29x180])
noncomputable def q29x0f3_part_0232 : Tree := (.leaf [o29x180])
noncomputable def q29x0f3_part_0233 : Tree := (.leaf [o29x413])
noncomputable def q29x0f3_part_0234 : Tree := (.leaf [o29x413,o29x762])
noncomputable def q29x0f3_part_0235 : Tree := (.split
    [o29x255,o29x40,o29x236,o29x410,o29x478,o29x159,o29x395] q29x0f3_part_0231 q29x0f3_part_0232
    q29x0f3_part_0233 q29x0f3_part_0234)
noncomputable def q29x0f3_part_0236 : Tree := (.leaf [o29x255, o29x376, o29x911])
noncomputable def q29x0f3_part_0237 : Tree := (.leaf [o29x255,o29x236])
noncomputable def q29x0f3_part_0238 : Tree := (.leaf [o29x236,o29x413,o29x527])
noncomputable def q29x0f3_part_0239 : Tree := (.leaf [o29x236,o29x413,o29x913,o29x527])
noncomputable def q29x0f3_part_0240 : Tree := (.split [o29x372, o29x104, o29x40, o29x624,
    o29x410, o29x478, o29x762, o29x843, o29x575,
   o29x500, o29x444, o29x912, o29x395, o29x784] q29x0f3_part_0236 q29x0f3_part_0237
    q29x0f3_part_0238 q29x0f3_part_0239)
noncomputable def q29x0f3_part_0241 : Tree := (.split [o29x235, o29x472, o29x555, o29x411,
    o29x244, o29x186, o29x374, o29x412, o29x546,
   o29x612, o29x172, o29x416, o29x118, o29x517, o29x421, o29x487, o29x490, o29x844, o29x906,
   o29x194, o29x428, o29x238, o29x521, o29x496, o29x369, o29x627, o29x907, o29x565, o29x566,
   o29x908, o29x909, o29x440, o29x441, o29x239, o29x847, o29x505, o29x582, o29x456, o29x898,
   o29x525, o29x899, o29x631, o29x910] q29x0f3_part_0225 q29x0f3_part_0230 q29x0f3_part_0235
    q29x0f3_part_0240)
noncomputable def q29x0f3_part_0242 : Tree := (.split [o29x473, o29x513, o29x107, o29x514,
    o29x596, o29x153, o29x414, o29x532, o29x818,
   o29x415, o29x885, o29x516, o29x558, o29x652, o29x486, o29x182, o29x669, o29x625, o29x241,
   o29x813, o29x581, o29x207, o29x886, o29x887, o29x226, o29x519, o29x209, o29x280, o29x426,
   o29x210, o29x663, o29x61, o29x598, o29x626, o29x564, o29x586, o29x628, o29x888, o29x616,
   o29x69, o29x889, o29x618, o29x835, o29x890, o29x294, o29x537, o29x891, o29x892, o29x893,
   o29x849, o29x838, o29x285, o29x894, o29x301, o29x629, o29x810, o29x232, o29x881, o29x578,
   o29x570, o29x460, o29x895, o29x896, o29x271, o29x897, o29x466] q29x0f3_part_0178
    q29x0f3_part_0199 q29x0f3_part_0220 q29x0f3_part_0241)
noncomputable def q29x0f3_part_0243 : Tree := (.leaf [o29x41, o29x376, o29x930, o29x931])
noncomputable def q29x0f3_part_0244 : Tree := (.leaf [o29x41,o29x202,o29x930])
noncomputable def q29x0f3_part_0245 : Tree := (.leaf
    [o29x202,o29x376,o29x634,o29x564,o29x627,o29x450,o29x931])
noncomputable def q29x0f3_part_0246 : Tree := (.leaf
    [o29x376,o29x634,o29x564,o29x450,o29x931])
noncomputable def q29x0f3_part_0247 : Tree := (.split [o29x171,
   o29x531, o29x201, o29x761, o29x115, o29x52, o29x765, o29x800, o29x68, o29x769, o29x629,
   o29x234] q29x0f3_part_0243 q29x0f3_part_0244 q29x0f3_part_0245 q29x0f3_part_0246)
noncomputable def q29x0f3_part_0248 : Tree := (.leaf [o29x255, o29x115, o29x234])
noncomputable def q29x0f3_part_0249 : Tree := (.leaf
    [o29x255,o29x414,o29x48,o29x486,o29x124,o29x450,o29x234])
noncomputable def q29x0f3_part_0250 : Tree := (.leaf [o29x255,o29x472,o29x634])
noncomputable def q29x0f3_part_0251 : Tree := (.leaf
    [o29x376,o29x486,o29x634,o29x450,o29x932,o29x931])
noncomputable def q29x0f3_part_0252 : Tree := (.split [o29x171, o29x531, o29x201, o29x202,
    o29x761, o29x52, o29x765, o29x800, o29x536,
   o29x564, o29x627, o29x68, o29x769, o29x629] q29x0f3_part_0248 q29x0f3_part_0249 q29x0f3_part_0250
    q29x0f3_part_0251)
noncomputable def q29x0f3_part_0253 : Tree := (.leaf [o29x171, o29x761, o29x769, o29x931,
   o29x629])
noncomputable def q29x0f3_part_0254 : Tree := (.leaf
    [o29x171,o29x761,o29x586,o29x769,o29x629])
noncomputable def q29x0f3_part_0255 : Tree := (.leaf [o29x586,o29x879,o29x931])
noncomputable def q29x0f3_part_0256 : Tree := (.leaf [o29x171,o29x586,o29x931,o29x629])
noncomputable def q29x0f3_part_0257 : Tree := (.split [o29x472, o29x624, o29x107, o29x202,
    o29x414, o29x376, o29x486, o29x634, o29x581,
   o29x767, o29x493, o29x564, o29x68, o29x640] q29x0f3_part_0253 q29x0f3_part_0254 q29x0f3_part_0255
    q29x0f3_part_0256)
noncomputable def q29x0f3_part_0258 : Tree := (.leaf [o29x107, o29x761, o29x800, o29x68])
noncomputable def q29x0f3_part_0259 : Tree := (.leaf
    [o29x107,o29x202,o29x761,o29x486,o29x800,o29x68])
noncomputable def q29x0f3_part_0260 : Tree := (.leaf
    [o29x472,o29x107,o29x486,o29x581,o29x937])
noncomputable def q29x0f3_part_0261 : Tree := (.leaf [o29x382,o29x486,o29x800,o29x937])
noncomputable def q29x0f3_part_0262 : Tree := (.split [o29x171, o29x624, o29x933, o29x376,
    o29x634, o29x934, o29x493, o29x564, o29x627,
   o29x935, o29x936, o29x450, o29x932, o29x931] q29x0f3_part_0258 q29x0f3_part_0259
    q29x0f3_part_0260 q29x0f3_part_0261)
noncomputable def q29x0f3_part_0263 : Tree := (.split [o29x372, o29x410, o29x790, o29x791,
    o29x557, o29x921, o29x204, o29x478,
   o29x792, o29x612, o29x922, o29x811, o29x277, o29x856, o29x923, o29x882, o29x764, o29x924,
   o29x887, o29x156, o29x925, o29x888, o29x926, o29x770, o29x772, o29x773, o29x927, o29x928,
   o29x776, o29x779, o29x215, o29x929, o29x397, o29x871, o29x851, o29x216] q29x0f3_part_0247
    q29x0f3_part_0252 q29x0f3_part_0257 q29x0f3_part_0262)
noncomputable def q29x0f3_part_0264 : Tree := (.leaf [o29x372, o29x171, o29x478, o29x234])
noncomputable def q29x0f3_part_0265 : Tree := (.leaf [o29x372,o29x832,o29x234])
noncomputable def q29x0f3_part_0266 : Tree := (.leaf
    [o29x372,o29x374,o29x478,o29x832,o29x881])
noncomputable def q29x0f3_part_0267 : Tree := (.leaf [o29x372,o29x171,o29x374,o29x478])
noncomputable def q29x0f3_part_0268 : Tree := (.split [o29x255, o29x624, o29x244, o29x761,
   o29x48, o29x277, o29x52, o29x856, o29x769, o29x835, o29x841, o29x300, o29x284, o29x783]
    q29x0f3_part_0264 q29x0f3_part_0265 q29x0f3_part_0266 q29x0f3_part_0267)
noncomputable def q29x0f3_part_0269 : Tree := (.leaf [o29x236,
   o29x856, o29x234])
noncomputable def q29x0f3_part_0270 : Tree := (.leaf [o29x105,o29x236,o29x761])
noncomputable def q29x0f3_part_0271 : Tree := (.leaf
    [o29x236,o29x411,o29x761,o29x597,o29x856])
noncomputable def q29x0f3_part_0272 : Tree := (.leaf [o29x372,o29x411,o29x856])
noncomputable def q29x0f3_part_0273 : Tree := (.split [o29x255, o29x40, o29x186, o29x299,
    o29x48, o29x277, o29x52, o29x56, o29x426, o29x440,
   o29x769, o29x835, o29x841, o29x300, o29x892, o29x783, o29x837, o29x881] q29x0f3_part_0269
    q29x0f3_part_0270 q29x0f3_part_0271 q29x0f3_part_0272)
noncomputable def q29x0f3_part_0274 : Tree := (.leaf [o29x186, o29x769])
noncomputable def q29x0f3_part_0275 : Tree := (.leaf [o29x186,o29x769])
noncomputable def q29x0f3_part_0276 : Tree := (.leaf [o29x186])
noncomputable def q29x0f3_part_0277 : Tree := (.leaf [o29x376])
noncomputable def q29x0f3_part_0278 : Tree := (.split [o29x255, o29x372, o29x40, o29x411,
    o29x374, o29x514, o29x478, o29x856, o29x440,
   o29x640, o29x618, o29x300, o29x881] q29x0f3_part_0274 q29x0f3_part_0275 q29x0f3_part_0276
    q29x0f3_part_0277)
noncomputable def q29x0f3_part_0279 : Tree := (.leaf [o29x255,
   o29x376])
noncomputable def q29x0f3_part_0280 : Tree := (.leaf [o29x255,o29x881])
noncomputable def q29x0f3_part_0281 : Tree := (.leaf [o29x255,o29x941,o29x376])
noncomputable def q29x0f3_part_0282 : Tree := (.leaf [o29x376,o29x521])
noncomputable def q29x0f3_part_0283 : Tree := (.split [o29x372, o29x624, o29x410, o29x790,
    o29x791, o29x374, o29x514, o29x596, o29x478,
   o29x811, o29x277, o29x856, o29x923, o29x241, o29x640, o29x927, o29x779] q29x0f3_part_0279
    q29x0f3_part_0280 q29x0f3_part_0281 q29x0f3_part_0282)
noncomputable def q29x0f3_part_0284 : Tree := (.split [o29x472, o29x107, o29x202, o29x557,
    o29x938, o29x414, o29x532, o29x612, o29x939,
   o29x172, o29x652, o29x486, o29x384, o29x882, o29x764, o29x625, o29x247, o29x581, o29x765,
   o29x767, o29x844, o29x564, o29x586, o29x888, o29x940, o29x68, o29x879, o29x772, o29x839,
   o29x630, o29x836, o29x776, o29x294, o29x842] q29x0f3_part_0268 q29x0f3_part_0273
    q29x0f3_part_0278 q29x0f3_part_0283)
noncomputable def q29x0f3_part_0285 : Tree := (.leaf [o29x277, o29x776])
noncomputable def q29x0f3_part_0286 : Tree := (.leaf [o29x277,o29x616,o29x776])
noncomputable def q29x0f3_part_0287 : Tree := (.leaf [o29x616,o29x444])
noncomputable def q29x0f3_part_0288 : Tree := (.leaf [o29x277,o29x616,o29x776])
noncomputable def q29x0f3_part_0289 : Tree := (.split [o29x791, o29x557, o29x941,
   o29x376, o29x856, o29x923, o29x247, o29x943, o29x940, o29x772, o29x911, o29x395, o29x779]
    q29x0f3_part_0285 q29x0f3_part_0286 q29x0f3_part_0287 q29x0f3_part_0288)
noncomputable def q29x0f3_part_0290 : Tree := (.leaf [o29x255, o29x879, o29x444])
noncomputable def q29x0f3_part_0291 : Tree := (.leaf [o29x255,o29x879,o29x444])
noncomputable def q29x0f3_part_0292 : Tree := (.leaf [o29x255,o29x444,o29x395])
noncomputable def q29x0f3_part_0293 : Tree := (.leaf
    [o29x856,o29x923,o29x943,o29x440,o29x444,o29x395,o29x779])
noncomputable def q29x0f3_part_0294 : Tree := (.split [o29x411, o29x557, o29x546, o29x376,
    o29x182, o29x247, o29x616, o29x911, o29x892,
   o29x881] q29x0f3_part_0290 q29x0f3_part_0291 q29x0f3_part_0292 q29x0f3_part_0293)
noncomputable def q29x0f3_part_0295 : Tree := (.leaf [o29x247, o29x945, o29x946, o29x947,
   o29x881])
noncomputable def q29x0f3_part_0296 : Tree := (.leaf [o29x546,o29x247,o29x881])
noncomputable def q29x0f3_part_0297 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0298 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0299 : Tree := (.split [o29x411, o29x818, o29x376, o29x182,
    o29x923, o29x615, o29x616, o29x440, o29x503,
   o29x444, o29x911, o29x453, o29x395, o29x944] q29x0f3_part_0295 q29x0f3_part_0296
    q29x0f3_part_0297 q29x0f3_part_0298)
noncomputable def q29x0f3_part_0300 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0301 : Tree := (.split [o29x372, o29x472, o29x624, o29x410,
    o29x107, o29x244, o29x374, o29x514, o29x596,
   o29x478, o29x414, o29x532, o29x612, o29x913, o29x939, o29x172, o29x811, o29x822, o29x486,
   o29x421, o29x882, o29x625, o29x241, o29x581, o29x521, o29x564, o29x586, o29x888, o29x500,
   o29x640, o29x618, o29x942, o29x927, o29x294, o29x456] q29x0f3_part_0289 q29x0f3_part_0294
    q29x0f3_part_0299 q29x0f3_part_0300)
noncomputable def q29x0f3_part_0302 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0303 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0304 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0305 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0306 : Tree := (.split [o29x792, o29x951, o29x382, o29x952,
    o29x926, o29x776, o29x931] q29x0f3_part_0302 q29x0f3_part_0303 q29x0f3_part_0304
    q29x0f3_part_0305)
noncomputable def q29x0f3_part_0307 : Tree := (.leaf [o29x202,
   o29x792, o29x382, o29x767])
noncomputable def q29x0f3_part_0308 : Tree := (.leaf [o29x202,o29x792,o29x911])
noncomputable def q29x0f3_part_0309 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0310 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0311 : Tree := (.split [o29x107, o29x596, o29x625, o29x581,
    o29x586, o29x776, o29x931] q29x0f3_part_0307 q29x0f3_part_0308 q29x0f3_part_0309
    q29x0f3_part_0310)
noncomputable def q29x0f3_part_0312 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0313 : Tree := (.leaf [o29x409])
noncomputable def q29x0f3_part_0314 : Tree := (.split [o29x372, o29x472, o29x624, o29x410,
    o29x790, o29x791, o29x476, o29x514, o29x921,
   o29x478, o29x948, o29x532, o29x612, o29x922, o29x376, o29x172, o29x811, o29x486, o29x277,
   o29x634, o29x856, o29x923, o29x949, o29x924, o29x659, o29x887, o29x521, o29x564, o29x888,
   o29x940, o29x500, o29x640, o29x950, o29x937, o29x772, o29x927, o29x779, o29x932]
    q29x0f3_part_0306 q29x0f3_part_0311 q29x0f3_part_0312 q29x0f3_part_0313)
noncomputable def q29x0f3_part_0315 : Tree := (.split [o29x235, o29x104, o29x148, o29x555,
    o29x762, o29x763, o29x843, o29x275, o29x415,
   o29x118, o29x517, o29x914, o29x915, o29x813, o29x422, o29x833, o29x834, o29x490, o29x519,
   o29x614, o29x424, o29x916, o29x917, o29x212, o29x628, o29x907, o29x918, o29x771, o29x919,
   o29x447, o29x802, o29x840, o29x293, o29x777, o29x569, o29x582, o29x778, o29x524, o29x806,
   o29x849, o29x920, o29x850, o29x838, o29x782, o29x894, o29x301, o29x631, o29x784, o29x810,
   o29x785] q29x0f3_part_0263 q29x0f3_part_0284 q29x0f3_part_0301 q29x0f3_part_0314)
noncomputable def q29x0f3_part_0316 : Tree := (.split [] q29x0f3_part_0072 q29x0f3_part_0157
    q29x0f3_part_0242 q29x0f3_part_0315)

noncomputable def q29x0f3 : Tree := q29x0f3_part_0316
theorem okq29x0f3 : (covered 29 dirs29 (0, 1, 3) (0, -1, 0) (1, 0, 1) q29x0f3 |||
  (sunMask% [
      "28z21/1z14/2z148/11201002c02z17/1008z11/1z148/186104z26/4308280c208z20/8110041",
      "4z15/800010000001z140/1001z32/8z736/8200900802z27/4z391/1802003004004000000000",
      "20080001z194/c05d034118000000a09e0011c00000001z19/7c0006828304z347/2z566/48024",
      "1600904000000008000104z31/20800004z1860/10004z41/4z87/26004204008z12/800080021",
      "z35/2z22/4001084z15/21z24/1z32/21000000002z23/100004z13/601041900004800a4c00a4",
      "z12/1z18/1z139/80002z29/2z213/2001z304/1z26/8z62/280104z20/2z25/10020000000041",
      "z30/8000008002z33/1c0350700541002000802z17/8z19/4z22/500004001z52/4200404z14/1",
      "28400024000002z251/170000860001z15/200004z185/180010a000200000020004a0004az44/",
      "a01z664/8z239/b100706208f0000000410c04017z16/7cz17/40000001e432z253/20008z29/1",
      "z73/18081z17/2030400408z28/8z173/1008200092z33/4z487/28z45/4z18/4z346/c431z31/",
      "22188021a8z15/42z14/1500440020001z113/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
