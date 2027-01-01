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


/-- Subdivision tree `q23x0f4` for the tripleq23x0face4 case. -/
noncomputable def q23x0f4_part_0000 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0001 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0002 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0003 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0004 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0005 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0006 : Tree := (.leaf [o23x303])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0007 : Tree := (.leaf [o23x550])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0008 : Tree := (.split
    [o23x379,o23x304,o23x734,o23x790,o23x791] q23x0f4_part_0004 q23x0f4_part_0005 q23x0f4_part_0006
    q23x0f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0009 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0010 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0011 : Tree := (.leaf [o23x622,o23x793,o23x794])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0012 : Tree := (.leaf [o23x622,o23x793])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0013 : Tree := (.split
    [o23x379,o23x304,o23x734,o23x733,o23x792] q23x0f4_part_0009 q23x0f4_part_0010 q23x0f4_part_0011
    q23x0f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0014 : Tree := (.split [o23x777, o23x778, o23x640, o23x750,
    o23x650, o23x779, o23x780, o23x781, o23x621,
   o23x782, o23x575, o23x593, o23x758, o23x139, o23x283, o23x94, o23x595, o23x214, o23x612,
   o23x783, o23x587, o23x784, o23x785, o23x786, o23x54, o23x787, o23x788, o23x789] q23x0f4_part_0002
    q23x0f4_part_0003 q23x0f4_part_0008 q23x0f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0015 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0016 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0017 : Tree := (.leaf
    [o23x379,o23x304,o23x777,o23x778,o23x804,o23x805])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0018 : Tree := (.leaf [o23x379, o23x304, o23x36])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0019 : Tree := (.leaf
    [o23x2,o23x213,o23x36,o23x641,o23x489,o23x722,o23x352,o23x783])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0020 : Tree := (.leaf [o23x379,o23x304,o23x311,o23x794])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0021 : Tree := (.leaf
    [o23x379,o23x304,o23x36,o23x311,o23x794])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0022 : Tree := (.split [o23x309, o23x806, o23x575, o23x283,
    o23x654, o23x396, o23x497, o23x784, o23x807,
   o23x808, o23x804, o23x785, o23x786, o23x787, o23x678, o23x809, o23x810, o23x567, o23x805]
    q23x0f4_part_0018 q23x0f4_part_0019 q23x0f4_part_0020 q23x0f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0023 : Tree := (.split [o23x640, o23x5, o23x734, o23x795,
    o23x733, o23x796, o23x621, o23x622, o23x14, o23x139,
   o23x94, o23x595, o23x797, o23x214, o23x793, o23x792, o23x798, o23x735, o23x652, o23x799,
   o23x800, o23x801, o23x802, o23x803, o23x330] q23x0f4_part_0015 q23x0f4_part_0016
    q23x0f4_part_0017 q23x0f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0024 : Tree := (.split [o23x1, o23x78, o23x241, o23x155,
    o23x672, o23x3, o23x306, o23x8, o23x764,
    o23x765, o23x740, o23x13, o23x15, o23x16, o23x17, o23x766, o23x767, o23x602, o23x768,
    o23x769, o23x770, o23x108, o23x771, o23x295, o23x772, o23x773, o23x24, o23x656, o23x677,
    o23x774, o23x775, o23x776, o23x294] q23x0f4_part_0000 q23x0f4_part_0001 q23x0f4_part_0014
    q23x0f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0025 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0026 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0027 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0028 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0029 : Tree := (.leaf [o23x309,o23x15,o23x776])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0030 : Tree := (.leaf [o23x642,o23x787])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0031 : Tree := (.split [o23x0, o23x1, o23x78,
   o23x2, o23x833, o23x734, o23x8, o23x13, o23x497, o23x769, o23x770, o23x299] q23x0f4_part_0027
    q23x0f4_part_0028 q23x0f4_part_0029 q23x0f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0032 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0033 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0034 : Tree := (.leaf
    [o23x78,o23x734,o23x390,o23x770,o23x111,o23x787])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0035 : Tree := (.leaf
    [o23x242,o23x734,o23x137,o23x627,o23x835,o23x836])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0036 : Tree := (.split [o23x0, o23x2, o23x833, o23x709,
    o23x35, o23x761, o23x37, o23x89, o23x682, o23x642,
   o23x697, o23x100, o23x769, o23x235, o23x834, o23x774] q23x0f4_part_0032 q23x0f4_part_0033
    q23x0f4_part_0034 q23x0f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0037 : Tree := (.leaf [o23x2, o23x659, o23x806, o23x837,
    o23x15,
   o23x776])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0038 : Tree := (.leaf [o23x0,o23x2,o23x709,o23x697])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0039 : Tree := (.leaf
    [o23x379,o23x304,o23x340,o23x311,o23x806,o23x800,o23x803,o23x809])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0040 : Tree := (.leaf
    [o23x838,o23x839,o23x709,o23x311,o23x806,o23x697,o23x840])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0041 : Tree := (.split [o23x1, o23x78, o23x672, o23x734,
    o23x8, o23x309, o23x13, o23x595, o23x497, o23x352,
   o23x770, o23x771, o23x787, o23x567] q23x0f4_part_0037 q23x0f4_part_0038 q23x0f4_part_0039
    q23x0f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0042 : Tree := (.leaf [o23x0, o23x78, o23x682, o23x13,
    o23x471, o23x769])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0043 : Tree := (.leaf
    [o23x0,o23x522,o23x242,o23x682,o23x769])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0044 : Tree := (.leaf [o23x0,o23x78,o23x451,o23x13])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0045 : Tree := (.leaf
    [o23x522,o23x242,o23x37,o23x437,o23x137,o23x394,o23x518,o23x681])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0046 : Tree := (.split [o23x2, o23x672, o23x452, o23x650,
    o23x496, o23x709, o23x734, o23x340, o23x683, o23x660,
   o23x89, o23x92, o23x202, o23x642, o23x697, o23x100, o23x402, o23x835, o23x235, o23x787]
    q23x0f4_part_0042 q23x0f4_part_0043 q23x0f4_part_0044 q23x0f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0047 : Tree := (.split [o23x444, o23x155, o23x821, o23x822,
    o23x213, o23x795, o23x733, o23x823, o23x764,
   o23x796, o23x621, o23x674, o23x314, o23x316, o23x489, o23x14, o23x16, o23x766, o23x797,
   o23x824, o23x722, o23x792, o23x825, o23x826, o23x742, o23x798, o23x827, o23x783, o23x828,
   o23x691, o23x829, o23x673, o23x726, o23x459, o23x801, o23x498, o23x775, o23x187, o23x830,
   o23x679, o23x831, o23x794, o23x680, o23x832, o23x294, o23x805] q23x0f4_part_0031
    q23x0f4_part_0036 q23x0f4_part_0041 q23x0f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0048 : Tree := (.leaf [o23x741, o23x845,
   o23x836])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0049 : Tree := (.leaf [o23x215,o23x836])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0050 : Tree := (.leaf [o23x822,o23x452,o23x835,o23x836])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0051 : Tree := (.leaf [o23x452,o23x741,o23x845,o23x835])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0052 : Tree := (.split [o23x0, o23x821, o23x796, o23x682,
   o23x314, o23x792, o23x769, o23x843, o23x516, o23x844, o23x774] q23x0f4_part_0048
    q23x0f4_part_0049 q23x0f4_part_0050 q23x0f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0053 : Tree := (.leaf [o23x0])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0054 : Tree := (.leaf [o23x0])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0055 : Tree := (.leaf [o23x683,o23x314,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0056 : Tree := (.leaf [o23x683,o23x314,o23x669,o23x146])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0057 : Tree := (.split [o23x215, o23x382, o23x821, o23x452,
    o23x682, o23x651, o23x792, o23x631, o23x518,
   o23x681] q23x0f4_part_0053 q23x0f4_part_0054 q23x0f4_part_0055 q23x0f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0058 : Tree := (.leaf [o23x0, o23x843])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0059 : Tree := (.leaf [o23x79,o23x734,o23x651,o23x741])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0060 : Tree := (.leaf [o23x79,o23x734,o23x394])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0061 : Tree := (.leaf
    [o23x79,o23x734,o23x394,o23x651,o23x741,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0062 : Tree := (.split [o23x382, o23x821, o23x822, o23x452,
    o23x796, o23x846, o23x683, o23x682, o23x314,
   o23x792, o23x798, o23x835, o23x844, o23x645, o23x518, o23x681] q23x0f4_part_0058
    q23x0f4_part_0059 q23x0f4_part_0060 q23x0f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0063 : Tree := (.leaf [o23x821, o23x682, o23x847])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0064 : Tree := (.leaf
    [o23x215,o23x821,o23x682,o23x146,o23x670])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0065 : Tree := (.leaf
    [o23x821,o23x496,o23x682,o23x394,o23x713,o23x847,o23x670])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0066 : Tree := (.leaf
    [o23x496,o23x394,o23x713,o23x727,o23x670])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0067 : Tree := (.split [o23x79, o23x382, o23x452, o23x734,
    o23x683, o23x314, o23x651, o23x142, o23x741,
   o23x835, o23x516, o23x631, o23x518, o23x669, o23x681] q23x0f4_part_0063 q23x0f4_part_0064
    q23x0f4_part_0065 q23x0f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0068 : Tree := (.split [o23x2, o23x444, o23x522, o23x242,
    o23x213, o23x650, o23x709, o23x733, o23x823, o23x430,
   o23x134, o23x761, o23x37, o23x621, o23x660, o23x89, o23x674, o23x92, o23x437, o23x392,
   o23x137, o23x625, o23x642, o23x663, o23x100, o23x402, o23x627, o23x841, o23x826, o23x742,
   o23x752, o23x235, o23x236, o23x673, o23x746, o23x747, o23x237, o23x657, o23x696, o23x679,
   o23x638, o23x842, o23x680, o23x832, o23x653] q23x0f4_part_0052 q23x0f4_part_0057
    q23x0f4_part_0062 q23x0f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0069 : Tree := (.split [o23x148, o23x640, o23x156, o23x751,
    o23x6, o23x36, o23x622, o23x757, o23x685, o23x671,
   o23x811, o23x139, o23x654, o23x17, o23x655, o23x767, o23x812, o23x793, o23x198, o23x813,
   o23x814, o23x815, o23x735, o23x784, o23x808, o23x804, o23x816, o23x817, o23x163, o23x216,
   o23x785, o23x154, o23x656, o23x646, o23x677, o23x678, o23x802, o23x648, o23x818, o23x67,
   o23x819, o23x820, o23x810] q23x0f4_part_0025 q23x0f4_part_0026 q23x0f4_part_0047
    q23x0f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0070 : Tree := (.leaf [o23x303])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0071 : Tree := (.leaf [o23x277])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0072 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0073 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0074 : Tree := (.split [o23x1, o23x78, o23x621, o23x790,
    o23x791] q23x0f4_part_0070 q23x0f4_part_0071 q23x0f4_part_0072 q23x0f4_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0075 : Tree := (.leaf [o23x733,o23x792,o23x784])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0076 : Tree := (.leaf [o23x733,o23x792])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0077 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0078 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0079 : Tree := (.split [o23x1,o23x78,o23x621,o23x622,o23x793]
    q23x0f4_part_0075 q23x0f4_part_0076 q23x0f4_part_0077 q23x0f4_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0080 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0081 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0082 : Tree := (.split [o23x777, o23x778, o23x672, o23x750,
    o23x650, o23x858,
   o23x734, o23x859, o23x846, o23x682, o23x390, o23x554, o23x435, o23x860, o23x605, o23x584,
   o23x602, o23x497, o23x861, o23x844, o23x762, o23x817, o23x786, o23x775, o23x788, o23x580,
   o23x600, o23x794] q23x0f4_part_0074 q23x0f4_part_0079 q23x0f4_part_0080 q23x0f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0083 : Tree := (.leaf [o23x1, o23x78, o23x777, o23x778,
   o23x804, o23x805])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0084 : Tree := (.leaf [o23x1, o23x78, o23x5, o23x784])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0085 : Tree := (.leaf [o23x1,o23x78,o23x5,o23x340,o23x784])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0086 : Tree := (.leaf [o23x1,o23x78,o23x340])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0087 : Tree := (.leaf
    [o23x305,o23x496,o23x730,o23x340,o23x202,o23x697,o23x865,o23x67])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0088 : Tree := (.split [o23x795, o23x8, o23x554, o23x90,
    o23x685, o23x605, o23x214, o23x807, o23x771, o23x295,
   o23x804, o23x817, o23x673, o23x775, o23x788, o23x794, o23x810, o23x832, o23x805]
    q23x0f4_part_0084 q23x0f4_part_0085 q23x0f4_part_0086 q23x0f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0089 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0090 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0091 : Tree := (.split [o23x672, o23x734, o23x733, o23x764,
    o23x621, o23x311, o23x622, o23x806, o23x390,
   o23x435, o23x316, o23x602, o23x812, o23x497, o23x793, o23x792, o23x862, o23x863, o23x800,
   o23x24, o23x864, o23x754, o23x803, o23x637, o23x830] q23x0f4_part_0083 q23x0f4_part_0088
    q23x0f4_part_0089 q23x0f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0092 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0093 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0094 : Tree := (.split [o23x379, o23x304, o23x451, o23x521,
    o23x3, o23x306, o23x640, o23x848, o23x309, o23x796,
   o23x313, o23x314, o23x315, o23x671, o23x317, o23x595, o23x849, o23x850, o23x566, o23x851,
   o23x746, o23x785, o23x852, o23x853, o23x749, o23x330, o23x854, o23x419, o23x855, o23x856,
   o23x809, o23x567, o23x857] q23x0f4_part_0082 q23x0f4_part_0091 q23x0f4_part_0092
    q23x0f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0095 : Tree := (.leaf [o23x1, o23x78, o23x5, o23x795,
   o23x36, o23x771, o23x800, o23x803])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0096 : Tree := (.leaf
    [o23x838,o23x839,o23x5,o23x795,o23x660,o23x722,o23x814])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0097 : Tree := (.leaf
    [o23x305,o23x795,o23x708,o23x313,o23x875,o23x852])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0098 : Tree := (.leaf [o23x303,o23x305,o23x660,o23x722])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0099 : Tree := (.split [o23x379, o23x304, o23x640, o23x8,
    o23x309, o23x621, o23x317, o23x602,
   o23x214, o23x295, o23x817, o23x855, o23x67, o23x809] q23x0f4_part_0095 q23x0f4_part_0096
    q23x0f4_part_0097 q23x0f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0100 : Tree := (.leaf [o23x303, o23x379, o23x155, o23x317])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0101 : Tree := (.leaf
    [o23x522,o23x242,o23x339,o23x92,o23x437,o23x137,o23x753,o23x237])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0102 : Tree := (.leaf
    [o23x303,o23x379,o23x317,o23x758,o23x854,o23x187])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0103 : Tree := (.leaf
    [o23x303,o23x522,o23x242,o23x758,o23x854])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0104 : Tree := (.split [o23x305, o23x640, o23x156, o23x213,
    o23x750, o23x709, o23x751, o23x36, o23x621,
   o23x660, o23x623, o23x489, o23x393, o23x394, o23x722, o23x100, o23x402, o23x817, o23x657,
   o23x519, o23x818] q23x0f4_part_0100 q23x0f4_part_0101 q23x0f4_part_0102 q23x0f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0105 : Tree := (.leaf [o23x8, o23x313, o23x852])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0106 : Tree := (.leaf [o23x623,o23x817])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0107 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0108 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0109 : Tree := (.split [o23x303, o23x379, o23x304, o23x305,
    o23x309, o23x876, o23x621, o23x317, o23x214,
   o23x569, o23x854, o23x855] q23x0f4_part_0105 q23x0f4_part_0106 q23x0f4_part_0107
    q23x0f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0110 : Tree := (.leaf [o23x379,
   o23x621, o23x94, o23x817, o23x413, o23x855])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0111 : Tree := (.leaf
    [o23x522,o23x621,o23x437,o23x651,o23x878])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0112 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0113 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0114 : Tree := (.split [o23x303, o23x305, o23x338, o23x658,
    o23x339, o23x876, o23x660, o23x623, o23x758,
   o23x393, o23x722, o23x402, o23x877, o23x851, o23x657, o23x519, o23x854] q23x0f4_part_0110
    q23x0f4_part_0111 q23x0f4_part_0112 q23x0f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0115 : Tree := (.split [o23x451, o23x148, o23x821, o23x822,
    o23x496,
   o23x734, o23x764, o23x870, o23x796, o23x622, o23x806, o23x315, o23x202, o23x316, o23x14,
   o23x643, o23x17, o23x850, o23x812, o23x871, o23x697, o23x793, o23x742, o23x798, o23x471,
   o23x828, o23x784, o23x808, o23x744, o23x804, o23x566, o23x863, o23x698, o23x163, o23x216,
   o23x785, o23x678, o23x872, o23x873, o23x865, o23x830, o23x874, o23x679, o23x819, o23x831,
   o23x720] q23x0f4_part_0099 q23x0f4_part_0104 q23x0f4_part_0109 q23x0f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0116 : Tree := (.leaf [o23x382, o23x621, o23x92])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0117 : Tree := (.leaf
    [o23x382,o23x621,o23x92,o23x627,o23x741,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0118 : Tree := (.leaf [o23x303,o23x881])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0119 : Tree := (.leaf [o23x382,o23x621,o23x627,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0120 : Tree := (.split [o23x79, o23x821, o23x822,
   o23x156, o23x751, o23x764, o23x779, o23x758, o23x17, o23x793, o23x753, o23x237, o23x731,
   o23x847, o23x818, o23x830] q23x0f4_part_0116 q23x0f4_part_0117 q23x0f4_part_0118
    q23x0f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0121 : Tree := (.leaf [o23x822, o23x213, o23x92, o23x758,
   o23x752, o23x844, o23x638])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0122 : Tree := (.leaf
    [o23x213,o23x92,o23x752,o23x631,o23x638])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0123 : Tree := (.leaf [o23x822,o23x758,o23x844])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0124 : Tree := (.leaf
    [o23x199,o23x822,o23x758,o23x212,o23x752])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0125 : Tree := (.split [o23x79, o23x382, o23x156, o23x751,
    o23x621, o23x17, o23x627, o23x439, o23x741, o23x753,
   o23x237, o23x727, o23x818, o23x669, o23x240] q23x0f4_part_0121 q23x0f4_part_0122
    q23x0f4_part_0123 q23x0f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0126 : Tree := (.leaf [o23x821, o23x156, o23x878])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0127 : Tree := (.leaf [o23x156,o23x882,o23x818,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0128 : Tree := (.leaf [o23x878,o23x882,o23x669])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0129 : Tree := (.leaf [o23x199,o23x878])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0130 : Tree := (.split [o23x303, o23x822, o23x764, o23x758,
    o23x17, o23x793, o23x851, o23x731, o23x847,
   o23x854, o23x881] q23x0f4_part_0126 q23x0f4_part_0127 q23x0f4_part_0128 q23x0f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0131 : Tree := (.leaf [o23x751, o23x17, o23x741])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0132 : Tree := (.leaf [o23x751,o23x17,o23x212,o23x741])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0133 : Tree := (.leaf [o23x303])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0134 : Tree := (.leaf [o23x303])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0135 : Tree := (.split [o23x199, o23x79, o23x822, o23x156,
    o23x758, o23x627, o23x793, o23x753, o23x237,
   o23x727] q23x0f4_part_0131 q23x0f4_part_0132 q23x0f4_part_0133 q23x0f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0136 : Tree := (.split [o23x305, o23x148, o23x522, o23x242,
    o23x750, o23x496, o23x709, o23x734, o23x430,
   o23x658, o23x339, o23x134, o23x870, o23x660, o23x622, o23x666, o23x623, o23x624, o23x437,
   o23x137, o23x93, o23x393, o23x643, o23x394, o23x100, o23x402, o23x651, o23x713, o23x813,
   o23x742, o23x879, o23x715, o23x808, o23x744, o23x745, o23x747, o23x518, o23x677, o23x678,
   o23x657, o23x519, o23x520, o23x679, o23x880, o23x670] q23x0f4_part_0120 q23x0f4_part_0125
    q23x0f4_part_0130 q23x0f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0137 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0138 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0139 : Tree := (.split [o23x444, o23x672, o23x452, o23x733,
    o23x340, o23x683, o23x312, o23x435, o23x757,
   o23x314, o23x685, o23x866, o23x740, o23x654, o23x655, o23x849, o23x797, o23x487, o23x792,
   o23x825, o23x352, o23x835, o23x867, o23x807, o23x762, o23x862, o23x673, o23x746, o23x755,
   o23x459, o23x787, o23x868, o23x498, o23x775, o23x749, o23x450, o23x637, o23x869, o23x840,
   o23x842, o23x794, o23x832, o23x805] q23x0f4_part_0115 q23x0f4_part_0136 q23x0f4_part_0137
    q23x0f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x0f4_part_0140 : Tree := (.split [] q23x0f4_part_0024 q23x0f4_part_0069
    q23x0f4_part_0094 q23x0f4_part_0139)

/-- Generated certificate tree. -/
noncomputable def q23x0f4 : Tree := q23x0f4_part_0140
theorem okq23x0f4 : (covered 23 dirs23 (0, 1, 3) (0, 0, 1) (1, 1, 0) q23x0f4 |||
  (sunMask% [
      "1108z17/24200108z11/8z97/1z15/3000420008z133/20000008z109/1002z17/200az134/200",
      "80008z11/20000006z12/8z305/2008z10/4000000008z68/cz15/8z95/2z61/600002z132/2z3",
      "50/400602z137/201z19/1z104/2z10/208z91/6z12/8z95/2z61/60000300002z278/8z105/8z",
      "199/8z264/4802400000c0800008102z143/32z14/2400008z115/104z13/20a00014z18/14002",
      "z590/250400208z10/4000000108004z74/c0800008102000001z17/8000000cz128/300002z13",
      "2/10az143/8z131/801z27/1z312/1z95/4008000000008z93/40000042008z14/8z43/6000024",
      "00200004z114/40000000040000002z27/2z309/404800448z15/12z13/8z98/40080002z24/40",
      "08002000008z93/4008z100/2004000008z13/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
