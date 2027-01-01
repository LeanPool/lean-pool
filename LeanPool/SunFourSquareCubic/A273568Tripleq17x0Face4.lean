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


/-- Subdivision tree `q17x0f4` for the tripleq17x0face4 case. -/
noncomputable def q17x0f4_part_0000 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0001 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0002 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0003 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0004 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0005 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0006 : Tree := (.leaf [o17x232])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0008 : Tree := (.split [o17x298,o17x233,o17x579]
    q17x0f4_part_0004 q17x0f4_part_0005 q17x0f4_part_0006 q17x0f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0009 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0010 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0011 : Tree := (.leaf [o17x247])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0012 : Tree := (.leaf [o17x247])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0013 : Tree := (.split [o17x298,o17x233,o17x580]
    q17x0f4_part_0009 q17x0f4_part_0010 q17x0f4_part_0011 q17x0f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0014 : Tree := (.split [o17x568, o17x569, o17x570, o17x237,
    o17x571, o17x572, o17x447, o17x77, o17x15, o17x573,
   o17x574, o17x88, o17x575, o17x576, o17x577, o17x578, o17x502] q17x0f4_part_0002 q17x0f4_part_0003
    q17x0f4_part_0008 q17x0f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0015 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0016 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0018 : Tree := (.leaf [o17x4,o17x472])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0019 : Tree := (.leaf [o17x247])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0020 : Tree := (.leaf [o17x343,o17x586])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0021 : Tree := (.split
    [o17x298,o17x233,o17x568,o17x569,o17x580,o17x574,o17x351] q17x0f4_part_0017 q17x0f4_part_0018
    q17x0f4_part_0019 q17x0f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0022 : Tree := (.leaf [o17x298, o17x233, o17x589, o17x4,
    o17x187, o17x196, o17x77, o17x580, o17x22,
   o17x590])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0023 : Tree := (.leaf [o17x2,o17x98,o17x196,o17x158,o17x22])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0024 : Tree := (.leaf [o17x298,o17x233,o17x542])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0025 : Tree := (.leaf
    [o17x298,o17x233,o17x4,o17x542,o17x591,o17x22,o17x590])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0026 : Tree := (.split [o17x570, o17x472, o17x371, o17x230,
    o17x46, o17x574, o17x229, o17x587, o17x28, o17x351,
   o17x588] q17x0f4_part_0022 q17x0f4_part_0023 q17x0f4_part_0024 q17x0f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0027 : Tree := (.split [o17x457, o17x118, o17x481, o17x498,
    o17x571, o17x572, o17x447, o17x102, o17x122,
   o17x581, o17x537, o17x582, o17x583, o17x584, o17x585] q17x0f4_part_0015 q17x0f4_part_0016
    q17x0f4_part_0021 q17x0f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0028 : Tree := (.split [o17x1, o17x66, o17x191, o17x117,
    o17x549, o17x550, o17x551, o17x552,
    o17x534, o17x553, o17x480, o17x473, o17x74, o17x474, o17x439, o17x554, o17x555, o17x556,
    o17x18, o17x557, o17x558, o17x496, o17x559, o17x560, o17x561, o17x562, o17x26, o17x563,
    o17x564, o17x565, o17x566, o17x567] q17x0f4_part_0000 q17x0f4_part_0001 q17x0f4_part_0014
    q17x0f4_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0029 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0030 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0031 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0032 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0035 : Tree := (.split [o17x0, o17x1, o17x66, o17x2, o17x549,
    o17x611, o17x74, o17x612, o17x46, o17x530,
   o17x229, o17x613] q17x0f4_part_0031 q17x0f4_part_0032 q17x0f4_part_0033 q17x0f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0036 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0037 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0038 : Tree := (.leaf [o17x66,o17x614,o17x240])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0039 : Tree := (.leaf [o17x240,o17x478])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0040 : Tree := (.split [o17x0, o17x2, o17x457, o17x327,
    o17x611, o17x187, o17x34, o17x356, o17x74, o17x332,
   o17x612, o17x46, o17x476] q17x0f4_part_0036 q17x0f4_part_0037 q17x0f4_part_0038
    q17x0f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0041 : Tree := (.leaf [o17x2, o17x457, o17x549, o17x196,
    o17x447, o17x612, o17x229,
   o17x28])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0042 : Tree := (.leaf
    [o17x0,o17x2,o17x549,o17x611,o17x329,o17x530])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0043 : Tree := (.leaf
    [o17x298,o17x233,o17x118,o17x549,o17x329,o17x570,o17x238,o17x564,o17x374])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0044 : Tree := (.leaf [o17x616, o17x617, o17x231, o17x329,
    o17x238, o17x499, o17x618, o17x619, o17x620,
   o17x621, o17x116, o17x374])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0045 : Tree := (.split [o17x1, o17x66, o17x327, o17x542,
    o17x371, o17x74, o17x439, o17x615, o17x46, o17x574,
   o17x315, o17x351] q17x0f4_part_0041 q17x0f4_part_0042 q17x0f4_part_0043 q17x0f4_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0046 : Tree := (.leaf [o17x0, o17x66, o17x74])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0047 : Tree := (.leaf [o17x0,o17x611,o17x34,o17x625,o17x476])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0048 : Tree := (.leaf [o17x0,o17x66,o17x342,o17x625,o17x615])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0049 : Tree := (.leaf
    [o17x626,o17x625,o17x238,o17x627,o17x615,o17x281])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0050 : Tree := (.split [o17x2, o17x327, o17x542, o17x187,
    o17x541, o17x231, o17x329, o17x545, o17x356, o17x614,
   o17x240, o17x499, o17x371, o17x332, o17x622, o17x623, o17x46, o17x320, o17x624, o17x426,
   o17x374, o17x351] q17x0f4_part_0046 q17x0f4_part_0047 q17x0f4_part_0048 q17x0f4_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0051 : Tree := (.split [o17x339, o17x117, o17x98, o17x551,
    o17x601, o17x481, o17x99, o17x534, o17x553, o17x498,
   o17x472, o17x331, o17x571, o17x572, o17x102, o17x122, o17x602, o17x340, o17x540, o17x603,
   o17x554, o17x604, o17x158, o17x126, o17x591, o17x605, o17x85, o17x560, o17x561, o17x606,
   o17x26, o17x587, o17x607, o17x500, o17x608, o17x609, o17x502, o17x565, o17x610, o17x567]
    q17x0f4_part_0035 q17x0f4_part_0040 q17x0f4_part_0045 q17x0f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0053 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0054 : Tree := (.leaf [o17x240])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0055 : Tree := (.leaf [o17x240,o17x628,o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0056 : Tree := (.split [o17x0, o17x504, o17x601, o17x34,
    o17x498, o17x625, o17x331, o17x102, o17x46, o17x476,
   o17x478, o17x564] q17x0f4_part_0052 q17x0f4_part_0053 q17x0f4_part_0054 q17x0f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0057 : Tree := (.leaf [o17x0])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0058 : Tree := (.leaf [o17x0])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0059 : Tree := (.leaf [o17x499,o17x102,o17x281])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0060 : Tree := (.leaf [o17x479,o17x330,o17x465])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0061 : Tree := (.split [o17x172, o17x301, o17x31, o17x264,
    o17x601, o17x100, o17x34, o17x498, o17x370, o17x473,
   o17x478, o17x322] q17x0f4_part_0057 q17x0f4_part_0058 q17x0f4_part_0059 q17x0f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0062 : Tree := (.leaf [o17x0,
   o17x34, o17x334, o17x476, o17x281])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0063 : Tree := (.leaf
    [o17x67,o17x31,o17x630,o17x132,o17x100,o17x34,o17x476])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0064 : Tree := (.leaf
    [o17x67,o17x428,o17x238,o17x572,o17x623,o17x615,o17x607])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0065 : Tree := (.leaf
    [o17x67,o17x31,o17x264,o17x630,o17x428,o17x238])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0066 : Tree := (.split [o17x301, o17x626, o17x541, o17x498,
    o17x625, o17x545, o17x240, o17x331, o17x499,
   o17x102, o17x627, o17x573, o17x46, o17x336, o17x629, o17x322, o17x374, o17x351] q17x0f4_part_0062
    q17x0f4_part_0063 q17x0f4_part_0064 q17x0f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0067 : Tree := (.leaf [o17x34, o17x331, o17x473,
   o17x102])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0068 : Tree := (.leaf
    [o17x172,o17x330,o17x370,o17x473,o17x465])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0069 : Tree := (.leaf [o17x238,o17x545,o17x331,o17x629])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0070 : Tree := (.leaf [o17x238,o17x545,o17x531])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0071 : Tree := (.split [o17x67, o17x301, o17x479, o17x31,
    o17x264, o17x132, o17x100, o17x541, o17x240, o17x499,
   o17x46, o17x501, o17x476, o17x500, o17x322, o17x374] q17x0f4_part_0067 q17x0f4_part_0068
    q17x0f4_part_0069 q17x0f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0072 : Tree := (.split [o17x2, o17x339, o17x369, o17x98,
    o17x327, o17x527, o17x481, o17x99, o17x187, o17x534,
   o17x329, o17x472, o17x356, o17x357, o17x371, o17x105, o17x332, o17x622, o17x602, o17x158,
   o17x591, o17x85, o17x496, o17x50, o17x535, o17x482, o17x320, o17x609, o17x502, o17x160]
    q17x0f4_part_0056 q17x0f4_part_0061 q17x0f4_part_0066 q17x0f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0073 : Tree := (.split [o17x113, o17x533, o17x4, o17x480,
    o17x459, o17x154, o17x474, o17x75, o17x13, o17x80,
   o17x230, o17x581, o17x537, o17x555, o17x558, o17x475, o17x592, o17x84, o17x593, o17x594,
   o17x559, o17x595, o17x89, o17x22, o17x583, o17x596, o17x584, o17x110, o17x597, o17x598,
   o17x115, o17x599, o17x600, o17x590] q17x0f4_part_0029 q17x0f4_part_0030 q17x0f4_part_0051
    q17x0f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0074 : Tree := (.leaf [o17x232])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0076 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0077 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0078 : Tree := (.split [o17x1, o17x66, o17x648]
    q17x0f4_part_0074 q17x0f4_part_0075 q17x0f4_part_0076 q17x0f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0079 : Tree := (.leaf [o17x15])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0080 : Tree := (.leaf [o17x15])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0081 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0082 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0083 : Tree := (.split [o17x1,o17x66,o17x586]
    q17x0f4_part_0079 q17x0f4_part_0080 q17x0f4_part_0081 q17x0f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0084 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0085 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0086 : Tree := (.split [o17x568, o17x569, o17x549, o17x3,
    o17x614, o17x454,
   o17x643, o17x308, o17x247, o17x540, o17x644, o17x592, o17x645, o17x646, o17x647, o17x318,
   o17x624, o17x565] q17x0f4_part_0078 q17x0f4_part_0083 q17x0f4_part_0084 q17x0f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0087 : Tree := (.leaf [o17x15])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0088 : Tree := (.leaf [o17x118,o17x580])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0090 : Tree := (.leaf [o17x533,o17x238])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0091 : Tree := (.split [o17x1, o17x66, o17x568,
   o17x569, o17x586, o17x644, o17x126] q17x0f4_part_0087 q17x0f4_part_0088 q17x0f4_part_0089
    q17x0f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0092 : Tree := (.leaf [o17x1, o17x66, o17x498])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0093 : Tree := (.leaf
    [o17x1,o17x66,o17x498,o17x238,o17x591,o17x256,o17x590])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0094 : Tree := (.leaf
    [o17x1,o17x66,o17x393,o17x387,o17x652,o17x238,o17x308,o17x586,o17x591,o17x256])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0095 : Tree := (.leaf
    [o17x234,o17x327,o17x393,o17x256,o17x374])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0096 : Tree := (.split [o17x549, o17x533, o17x154, o17x18,
    o17x126, o17x558, o17x425, o17x595, o17x292,
   o17x426, o17x565] q17x0f4_part_0092 q17x0f4_part_0093 q17x0f4_part_0094 q17x0f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0097 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0098 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0099 : Tree := (.split [o17x479, o17x343, o17x542, o17x534,
    o17x614, o17x331, o17x454, o17x643, o17x347,
   o17x649, o17x560, o17x650, o17x651, o17x500, o17x609] q17x0f4_part_0091 q17x0f4_part_0096
    q17x0f4_part_0097 q17x0f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0100 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0101 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0102 : Tree := (.split [o17x298, o17x233, o17x342, o17x391,
    o17x601, o17x481, o17x541, o17x570, o17x631,
   o17x632, o17x633, o17x545, o17x444, o17x305, o17x539, o17x634, o17x574, o17x557, o17x635,
   o17x636, o17x250, o17x637, o17x535, o17x638, o17x584, o17x639, o17x640, o17x641, o17x642,
   o17x260, o17x567, o17x588] q17x0f4_part_0086 q17x0f4_part_0099 q17x0f4_part_0100
    q17x0f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0103 : Tree := (.leaf [o17x1, o17x66, o17x343, o17x549,
    o17x4, o17x99, o17x570, o17x158, o17x637])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0104 : Tree := (.leaf [o17x616, o17x617, o17x4, o17x99,
    o17x428, o17x459, o17x658, o17x659, o17x341, o17x158,
   o17x608, o17x599])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0105 : Tree := (.leaf
    [o17x234,o17x479,o17x393,o17x570,o17x454,o17x18,o17x425,o17x637])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0106 : Tree := (.leaf
    [o17x232,o17x234,o17x99,o17x660,o17x570,o17x468])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0107 : Tree := (.split [o17x298, o17x233,
   o17x98, o17x498, o17x444, o17x154, o17x305, o17x126, o17x84, o17x607, o17x292, o17x565]
    q17x0f4_part_0103 q17x0f4_part_0104 q17x0f4_part_0105 q17x0f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0108 : Tree := (.leaf [o17x232, o17x298, o17x117, o17x626,
    o17x605, o17x607])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0109 : Tree := (.leaf
    [o17x4,o17x626,o17x625,o17x622,o17x57,o17x607])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0110 : Tree := (.leaf [o17x232,o17x298,o17x305])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0111 : Tree := (.leaf
    [o17x232,o17x265,o17x626,o17x660,o17x547])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0112 : Tree := (.split [o17x234, o17x98, o17x99, o17x428,
    o17x498, o17x387, o17x480, o17x459, o17x154, o17x474,
   o17x572, o17x138, o17x13, o17x105, o17x627, o17x230, o17x573, o17x158, o17x126, o17x84,
   o17x89, o17x629] q17x0f4_part_0108 q17x0f4_part_0109 q17x0f4_part_0110 q17x0f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0115 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0116 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0117 : Tree := (.split [o17x232, o17x298, o17x233, o17x234,
    o17x660, o17x570, o17x305, o17x425, o17x661,
   o17x637, o17x468, o17x292] q17x0f4_part_0113 q17x0f4_part_0114 q17x0f4_part_0115
    q17x0f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0118 : Tree := (.leaf [o17x298, o17x572, o17x13])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0119 : Tree := (.leaf [o17x13,o17x548])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0120 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0121 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0122 : Tree := (.split [o17x232, o17x234, o17x479, o17x98,
    o17x265, o17x387, o17x660, o17x305, o17x138,
   o17x105, o17x425, o17x637, o17x547, o17x292] q17x0f4_part_0118 q17x0f4_part_0119
    q17x0f4_part_0120 q17x0f4_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0123 : Tree := (.split [o17x342, o17x113, o17x327, o17x533,
   o17x542, o17x601, o17x481, o17x534, o17x553, o17x329, o17x632, o17x614, o17x331, o17x643,
   o17x102, o17x347, o17x623, o17x540, o17x581, o17x537, o17x615, o17x619, o17x574, o17x604,
   o17x557, o17x250, o17x656, o17x595, o17x657, o17x317, o17x584, o17x639, o17x642, o17x502,
   o17x597, o17x598, o17x115, o17x610, o17x374, o17x351, o17x590] q17x0f4_part_0107
    q17x0f4_part_0112 q17x0f4_part_0117 q17x0f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0124 : Tree := (.leaf [o17x301, o17x4,
   o17x231, o17x614, o17x615, o17x607, o17x629])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0125 : Tree := (.leaf
    [o17x301,o17x31,o17x264,o17x4,o17x231,o17x662])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0126 : Tree := (.leaf [o17x232,o17x265,o17x547,o17x57])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0127 : Tree := (.leaf
    [o17x301,o17x264,o17x265,o17x330,o17x662,o17x355,o17x547])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0128 : Tree := (.split [o17x67, o17x542, o17x626, o17x625,
    o17x480, o17x331, o17x459, o17x474, o17x102,
   o17x13, o17x622, o17x80, o17x623, o17x158, o17x126, o17x84, o17x624] q17x0f4_part_0124
    q17x0f4_part_0125 q17x0f4_part_0126 q17x0f4_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0129 : Tree := (.leaf [o17x4, o17x474, o17x102, o17x623])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0130 : Tree := (.leaf [o17x4,o17x474,o17x465])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0131 : Tree := (.leaf [o17x265,o17x331,o17x539,o17x102])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0132 : Tree := (.leaf
    [o17x159,o17x100,o17x539,o17x155,o17x531])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0133 : Tree := (.split [o17x67, o17x301, o17x457, o17x31,
    o17x264, o17x330, o17x480, o17x355, o17x459, o17x13,
   o17x80, o17x537, o17x158, o17x84, o17x547, o17x517] q17x0f4_part_0129 q17x0f4_part_0130
    q17x0f4_part_0131 q17x0f4_part_0132)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0134 : Tree := (.leaf [o17x13])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0135 : Tree := (.leaf [o17x13,o17x663,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0136 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0137 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0138 : Tree := (.split [o17x232, o17x514, o17x542, o17x265,
    o17x626, o17x553, o17x331, o17x102, o17x548,
   o17x637, o17x547] q17x0f4_part_0134 q17x0f4_part_0135 q17x0f4_part_0136 q17x0f4_part_0137)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0139 : Tree := (.leaf [o17x331, o17x459, o17x57])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0140 : Tree := (.leaf [o17x457,o17x100,o17x531])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0141 : Tree := (.leaf [o17x232])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0142 : Tree := (.leaf [o17x232])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0143 : Tree := (.split [o17x159, o17x67, o17x31, o17x264,
    o17x542, o17x265, o17x553, o17x330, o17x539, o17x155,
   o17x80, o17x548] q17x0f4_part_0139 q17x0f4_part_0140 q17x0f4_part_0141 q17x0f4_part_0142)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0144 : Tree := (.split [o17x234, o17x113, o17x152, o17x98,
    o17x327, o17x533, o17x481, o17x99, o17x534, o17x329,
   o17x387, o17x458, o17x154, o17x137, o17x138, o17x105, o17x332, o17x627, o17x540, o17x581,
   o17x375, o17x475, o17x496, o17x89, o17x535, o17x284, o17x317, o17x598, o17x374, o17x590]
    q17x0f4_part_0128 q17x0f4_part_0133 q17x0f4_part_0138 q17x0f4_part_0143)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0145 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0146 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0147 : Tree := (.split [o17x339, o17x541, o17x238, o17x472,
    o17x545, o17x304, o17x240, o17x499, o17x371,
   o17x602, o17x340, o17x603, o17x620, o17x644, o17x591, o17x653, o17x560, o17x336, o17x654,
   o17x655, o17x482, o17x577, o17x315, o17x638, o17x587, o17x256, o17x320, o17x651, o17x500,
   o17x641, o17x426, o17x609, o17x322, o17x588] q17x0f4_part_0123 q17x0f4_part_0144
    q17x0f4_part_0145 q17x0f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x0f4_part_0148 : Tree := (.split [] q17x0f4_part_0028 q17x0f4_part_0073
    q17x0f4_part_0102 q17x0f4_part_0147)

/-- Generated certificate tree. -/
noncomputable def q17x0f4 : Tree := q17x0f4_part_0148
theorem okq17x0f4 : (covered 17 dirs17 (0, 1, 3) (0, 0, 1) (1, 1, 0) q17x0f4 |||
  (sunMask% [
      "az18/4z56/2z20/2z131/2z13/8080000cz54/2z31/4z172/1z20/8200a000000000219099z10/",
      "482z69/201z286/8z76/8z74/4030000000002z32/44004z175/4001z30/1081000000000408z1",
      "2/1z47/1z38/40041z79/1z34/4000080008z66/20000001z27/83350004000819a00100000000",
      "80034280012z176/a0000004z334/5z13/1z18/1e04e04c090201z17/8z149/16z15/2z89/11z4",
      "6/2z243/102008z58/80000005800002z24/40000000008z73/8z183/8020000004z67/8z17/8z",
      "95/500041020000029826000300004000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
