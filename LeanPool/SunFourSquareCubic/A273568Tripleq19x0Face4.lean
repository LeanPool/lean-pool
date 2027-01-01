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


/-- Subdivision tree `q19x0f4` for the tripleq19x0face4 case. -/
noncomputable def q19x0f4_part_0000 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0001 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0002 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0003 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0004 : Tree := (.leaf [o19x302,o19x238,o19x308])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0005 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0006 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0007 : Tree := (.leaf [o19x308])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0008 : Tree := (.leaf [o19x308])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0009 : Tree := (.split [o19x302,o19x238] q19x0f4_part_0005
    q19x0f4_part_0006 q19x0f4_part_0007 q19x0f4_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0010 : Tree := (.split [o19x643, o19x644, o19x349, o19x615,
    o19x440, o19x645, o19x505, o19x7, o19x646, o19x77,
   o19x545, o19x227, o19x451, o19x478, o19x480, o19x508, o19x542, o19x453, o19x647, o19x648,
   o19x456, o19x348, o19x223, o19x472, o19x649, o19x650, o19x651, o19x652, o19x653, o19x119,
   o19x654, o19x655, o19x115] q19x0f4_part_0002 q19x0f4_part_0003 q19x0f4_part_0004
    q19x0f4_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0011 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0012 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0013 : Tree := (.leaf [o19x77,o19x542])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0014 : Tree := (.leaf [o19x77,o19x663])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0015 : Tree := (.leaf [o19x308,o19x77,o19x663])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0016 : Tree := (.leaf [o19x663,o19x542])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0017 : Tree := (.split
    [o19x302,o19x238,o19x643,o19x644,o19x480,o19x508,o19x453] q19x0f4_part_0013 q19x0f4_part_0014
    q19x0f4_part_0015 q19x0f4_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0018 : Tree := (.leaf [o19x302, o19x238, o19x480, o19x508,
    o19x652])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0019 : Tree := (.leaf [o19x2,o19x92,o19x508,o19x666])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0020 : Tree := (.leaf
    [o19x302,o19x238,o19x480,o19x508,o19x282,o19x652])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0021 : Tree := (.leaf [o19x302,o19x238,o19x394,o19x282])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0022 : Tree := (.split [o19x310, o19x76, o19x533, o19x244,
    o19x663, o19x227, o19x491, o19x664, o19x451,
   o19x453, o19x464, o19x604, o19x319, o19x665, o19x651, o19x602, o19x57, o19x24, o19x539,
   o19x484] q19x0f4_part_0018 q19x0f4_part_0019 q19x0f4_part_0020 q19x0f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0023 : Tree := (.split [o19x349, o19x615, o19x5, o19x440,
    o19x645, o19x505, o19x656, o19x646, o19x116, o19x545,
   o19x588, o19x247, o19x492, o19x657, o19x472, o19x658, o19x659, o19x650, o19x353, o19x571,
   o19x660, o19x543, o19x661, o19x653, o19x119, o19x654, o19x527, o19x89, o19x655, o19x662]
    q19x0f4_part_0011 q19x0f4_part_0012 q19x0f4_part_0017 q19x0f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0024 : Tree := (.split [o19x1, o19x67, o19x171, o19x111,
    o19x624, o19x607, o19x625, o19x528,
    o19x626, o19x627, o19x628, o19x629, o19x630, o19x631, o19x178, o19x632, o19x633, o19x634,
    o19x635, o19x636, o19x637, o19x638, o19x639, o19x640, o19x23, o19x641, o19x518, o19x642,
    o19x465, o19x476, o19x541] q19x0f4_part_0000 q19x0f4_part_0001 q19x0f4_part_0010
    q19x0f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0025 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0026 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0027 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0028 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0029 : Tree := (.leaf [o19x598])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0030 : Tree := (.leaf [o19x33,o19x598])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0031 : Tree := (.split [o19x0, o19x1, o19x67,
   o19x2, o19x28, o19x6, o19x646, o19x135, o19x508, o19x666, o19x665] q19x0f4_part_0027
    q19x0f4_part_0028 q19x0f4_part_0029 q19x0f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0032 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0033 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0034 : Tree := (.leaf [o19x495,o19x682])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0035 : Tree := (.leaf
    [o19x163,o19x495,o19x176,o19x501,o19x682])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0036 : Tree := (.split [o19x0, o19x2, o19x328, o19x625,
    o19x30, o19x680, o19x6, o19x33, o19x135, o19x508,
   o19x598, o19x681, o19x666] q19x0f4_part_0032 q19x0f4_part_0033 q19x0f4_part_0034
    q19x0f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0037 : Tree := (.leaf [o19x2, o19x135, o19x508,
   o19x666, o19x537])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0038 : Tree := (.leaf [o19x2,o19x135,o19x508,o19x537])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0039 : Tree := (.leaf [o19x302,o19x238,o19x532])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0040 : Tree := (.leaf
    [o19x686,o19x687,o19x490,o19x135,o19x508,o19x537])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0041 : Tree := (.split [o19x1, o19x67, o19x328, o19x625,
    o19x528, o19x683, o19x684, o19x598, o19x472, o19x282,
   o19x650, o19x179, o19x604, o19x665, o19x653, o19x685] q19x0f4_part_0037 q19x0f4_part_0038
    q19x0f4_part_0039 q19x0f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0042 : Tree := (.leaf [o19x0, o19x625,
   o19x680, o19x681, o19x665])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0043 : Tree := (.leaf
    [o19x0,o19x625,o19x680,o19x542,o19x501])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0044 : Tree := (.leaf [o19x0,o19x344,o19x625,o19x665])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0045 : Tree := (.leaf
    [o19x146,o19x490,o19x542,o19x501,o19x338])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0046 : Tree := (.split [o19x2, o19x328, o19x528, o19x488,
    o19x664, o19x135, o19x508, o19x610, o19x684, o19x598,
   o19x495, o19x575, o19x604, o19x253, o19x682, o19x537, o19x685] q19x0f4_part_0042
    q19x0f4_part_0043 q19x0f4_part_0044 q19x0f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0047 : Tree := (.split [o19x339, o19x111, o19x394, o19x92,
    o19x349, o19x5, o19x645, o19x310, o19x341, o19x76,
   o19x626, o19x244, o19x545, o19x516, o19x606, o19x555, o19x556, o19x620, o19x657, o19x510,
   o19x675, o19x614, o19x659, o19x499, o19x634, o19x319, o19x676, o19x660, o19x543, o19x640,
   o19x661, o19x677, o19x642, o19x678, o19x679, o19x259, o19x662] q19x0f4_part_0031
    q19x0f4_part_0036 q19x0f4_part_0041 q19x0f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0048 : Tree := (.leaf [o19x625, o19x349, o19x174, o19x233,
    o19x657, o19x14, o19x681, o19x675])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0049 : Tree := (.leaf [o19x158,o19x174,o19x131,o19x233])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0050 : Tree := (.leaf
    [o19x625,o19x349,o19x542,o19x657,o19x675,o19x666])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0051 : Tree := (.leaf [o19x174,o19x509])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0052 : Tree := (.split [o19x0, o19x30, o19x680, o19x6,
    o19x33, o19x176, o19x126] q19x0f4_part_0048 q19x0f4_part_0049 q19x0f4_part_0050
    q19x0f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0053 : Tree := (.leaf [o19x0, o19x680, o19x233])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0054 : Tree := (.leaf [o19x0,o19x680,o19x233])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0055 : Tree := (.leaf [o19x680])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0056 : Tree := (.leaf [o19x233,o19x45])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0057 : Tree := (.split [o19x158, o19x305, o19x6, o19x174,
    o19x131, o19x542, o19x509, o19x176, o19x126, o19x338,
   o19x688] q19x0f4_part_0053 q19x0f4_part_0054 q19x0f4_part_0055 q19x0f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0058 : Tree := (.leaf [o19x0, o19x30, o19x680,
   o19x657, o19x676])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0059 : Tree := (.leaf
    [o19x68,o19x30,o19x680,o19x6,o19x509,o19x126,o19x688])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0060 : Tree := (.leaf
    [o19x68,o19x363,o19x657,o19x253,o19x676,o19x678])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0061 : Tree := (.leaf [o19x68,o19x386,o19x363,o19x253])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0062 : Tree := (.split [o19x305, o19x349, o19x542, o19x684,
    o19x319, o19x338] q19x0f4_part_0058 q19x0f4_part_0059 q19x0f4_part_0060 q19x0f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0063 : Tree := (.leaf [o19x680, o19x6,
   o19x174, o19x131, o19x509, o19x45])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0064 : Tree := (.leaf
    [o19x158,o19x6,o19x174,o19x131,o19x509,o19x45,o19x176])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0065 : Tree := (.leaf [o19x363,o19x176,o19x319,o19x253])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0066 : Tree := (.leaf
    [o19x131,o19x363,o19x45,o19x176,o19x319,o19x253])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0067 : Tree := (.split [o19x68, o19x305, o19x386, o19x542,
    o19x609, o19x397, o19x338] q19x0f4_part_0063 q19x0f4_part_0064 q19x0f4_part_0065
    q19x0f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0068 : Tree := (.split [o19x2, o19x339, o19x394, o19x163,
    o19x92, o19x328, o19x310, o19x528, o19x341, o19x76,
   o19x244, o19x545, o19x488, o19x606, o19x133, o19x135, o19x494, o19x508, o19x610, o19x598,
   o19x510, o19x495, o19x614, o19x575, o19x501, o19x682, o19x660, o19x537, o19x543, o19x259,
   o19x540, o19x544, o19x685] q19x0f4_part_0052 q19x0f4_part_0057 q19x0f4_part_0062
    q19x0f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0069 : Tree := (.split [o19x106, o19x173, o19x607, o19x615,
    o19x505, o19x108, o19x533, o19x116, o19x534,
   o19x489, o19x8, o19x667, o19x668, o19x491, o19x521, o19x585, o19x582, o19x669, o19x611,
   o19x11, o19x231, o19x670, o19x617, o19x658, o19x616, o19x631, o19x559, o19x671, o19x517,
   o19x672, o19x178, o19x632, o19x512, o19x513, o19x602, o19x57, o19x399, o19x527, o19x518,
   o19x89, o19x673, o19x24, o19x503, o19x504, o19x546, o19x674, o19x539, o19x514] q19x0f4_part_0025
    q19x0f4_part_0026 q19x0f4_part_0047 q19x0f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0070 : Tree := (.leaf [o19x1, o19x67,
   o19x645])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0071 : Tree := (.leaf [o19x645])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0072 : Tree := (.leaf [o19x645])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0073 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0074 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0075 : Tree := (.split [o19x1,o19x67] q19x0f4_part_0071
    q19x0f4_part_0072 q19x0f4_part_0073 q19x0f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0076 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0077 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0078 : Tree := (.split [o19x643, o19x644, o19x308, o19x207,
    o19x615, o19x440, o19x241,
   o19x656, o19x528, o19x545, o19x663, o19x227, o19x458, o19x470, o19x480, o19x508, o19x542,
   o19x453, o19x348, o19x699, o19x681, o19x650, o19x633, o19x353, o19x636, o19x700, o19x661,
   o19x653, o19x701, o19x702, o19x462, o19x703, o19x115, o19x476] q19x0f4_part_0070
    q19x0f4_part_0075 q19x0f4_part_0076 q19x0f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0079 : Tree := (.leaf [o19x308,
   o19x645, o19x77])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0080 : Tree := (.leaf [o19x645,o19x508])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0081 : Tree := (.leaf [o19x308,o19x508])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0082 : Tree := (.leaf [o19x308,o19x645])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0083 : Tree := (.split [o19x1, o19x67, o19x643, o19x644,
    o19x480, o19x542, o19x453] q19x0f4_part_0079 q19x0f4_part_0080 q19x0f4_part_0081
    q19x0f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0084 : Tree := (.leaf [o19x1, o19x67, o19x542, o19x453,
    o19x633, o19x57])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0085 : Tree := (.leaf [o19x1,o19x67,o19x173,o19x632,o19x57])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0086 : Tree := (.leaf [o19x1,o19x67,o19x542,o19x453,o19x633])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0087 : Tree := (.leaf [o19x239,o19x328,o19x542,o19x704])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0088 : Tree := (.split [o19x607, o19x5, o19x440, o19x645,
    o19x310, o19x108, o19x458, o19x606, o19x667, o19x480,
   o19x610, o19x464, o19x681, o19x559, o19x282, o19x253, o19x518, o19x89, o19x642, o19x484]
    q19x0f4_part_0084 q19x0f4_part_0085 q19x0f4_part_0086 q19x0f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0089 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0090 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0091 : Tree := (.split [o19x349, o19x615, o19x656, o19x528,
    o19x646, o19x116, o19x244, o19x545, o19x663,
   o19x227, o19x520, o19x8, o19x553, o19x699, o19x658, o19x510, o19x671, o19x659, o19x650,
   o19x179, o19x353, o19x636, o19x571, o19x319, o19x661, o19x653, o19x527, o19x678, o19x476,
   o19x662] q19x0f4_part_0083 q19x0f4_part_0088 q19x0f4_part_0089 q19x0f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0092 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0093 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0094 : Tree := (.split [o19x302, o19x238, o19x344, o19x393,
    o19x624, o19x689, o19x505, o19x533, o19x626,
   o19x683, o19x690, o19x486, o19x472, o19x613, o19x675, o19x248, o19x691, o19x692, o19x693,
   o19x694, o19x604, o19x665, o19x398, o19x695, o19x652, o19x677, o19x654, o19x696, o19x697,
   o19x698, o19x685] q19x0f4_part_0078 q19x0f4_part_0091 q19x0f4_part_0092 q19x0f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0095 : Tree := (.leaf [o19x1, o19x67, o19x499])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0096 : Tree := (.leaf
    [o19x686,o19x687,o19x363,o19x489,o19x542,o19x495])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0097 : Tree := (.leaf
    [o19x239,o19x363,o19x542,o19x495,o19x704])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0098 : Tree := (.leaf [o19x239,o19x363,o19x542,o19x495])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0099 : Tree := (.split [o19x302, o19x238,
   o19x92, o19x625, o19x505, o19x683, o19x631, o19x632, o19x650, o19x57, o19x399, o19x518,
   o19x642, o19x504, o19x674, o19x476] q19x0f4_part_0095 q19x0f4_part_0096 q19x0f4_part_0097
    q19x0f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0100 : Tree := (.leaf [o19x237,
   o19x111, o19x683, o19x642])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0101 : Tree := (.leaf
    [o19x489,o19x376,o19x508,o19x100,o19x575])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0102 : Tree := (.leaf
    [o19x237,o19x713,o19x683,o19x651,o19x642])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0103 : Tree := (.leaf
    [o19x237,o19x713,o19x683,o19x508,o19x575])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0104 : Tree := (.split [o19x239, o19x92, o19x505, o19x363,
    o19x667, o19x521, o19x542, o19x631, o19x495,
   o19x712, o19x501, o19x537, o19x518, o19x24, o19x504, o19x674, o19x539] q19x0f4_part_0100
    q19x0f4_part_0101 q19x0f4_part_0102 q19x0f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0105 : Tree := (.leaf [o19x504])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0106 : Tree := (.leaf [o19x269,o19x504])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0107 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0108 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0109 : Tree := (.split [o19x237, o19x302, o19x238, o19x239,
    o19x263, o19x242, o19x656, o19x363, o19x542,
   o19x704, o19x642] q19x0f4_part_0105 q19x0f4_part_0106 q19x0f4_part_0107 q19x0f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0110 : Tree := (.leaf [o19x712, o19x537])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0111 : Tree := (.leaf
    [o19x386,o19x712,o19x575,o19x537,o19x397])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0112 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0113 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0114 : Tree := (.split [o19x237, o19x239, o19x92, o19x242,
    o19x713, o19x683, o19x266, o19x363, o19x269,
   o19x542, o19x704, o19x504] q19x0f4_part_0110 q19x0f4_part_0111 q19x0f4_part_0112
    q19x0f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0115 : Tree := (.split [o19x344, o19x106, o19x173, o19x328,
    o19x624, o19x615, o19x5, o19x572, o19x310, o19x108,
   o19x76, o19x116, o19x244, o19x663, o19x594, o19x491, o19x587, o19x11, o19x710, o19x657,
   o19x658, o19x510, o19x675, o19x671, o19x711, o19x659, o19x634, o19x665, o19x513, o19x543,
   o19x640, o19x661, o19x532, o19x677, o19x89, o19x678, o19x514] q19x0f4_part_0099 q19x0f4_part_0104
    q19x0f4_part_0109 q19x0f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0116 : Tree := (.leaf [o19x305, o19x135, o19x657, o19x711,
    o19x24, o19x678])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0117 : Tree := (.leaf [o19x305,o19x163,o19x135,o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0118 : Tree := (.leaf
    [o19x237,o19x713,o19x266,o19x711,o19x678])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0119 : Tree := (.leaf
    [o19x305,o19x242,o19x713,o19x266,o19x597,o19x715,o19x358])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0120 : Tree := (.split [o19x68, o19x116, o19x508, o19x100,
    o19x89,
   o19x674] q19x0f4_part_0116 q19x0f4_part_0117 q19x0f4_part_0118 q19x0f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0121 : Tree := (.leaf [o19x135, o19x89,
   o19x397, o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0122 : Tree := (.leaf
    [o19x365,o19x135,o19x287,o19x89,o19x397,o19x24])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0123 : Tree := (.leaf
    [o19x395,o19x242,o19x713,o19x365,o19x597,o19x287])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0124 : Tree := (.leaf
    [o19x150,o19x395,o19x242,o19x365,o19x597,o19x287,o19x397])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0125 : Tree := (.split [o19x68, o19x305, o19x163, o19x508,
    o19x100, o19x176, o19x515] q19x0f4_part_0121 q19x0f4_part_0122 q19x0f4_part_0123
    q19x0f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0126 : Tree := (.leaf [o19x116,
   o19x683, o19x508, o19x704, o19x640, o19x678])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0127 : Tree := (.leaf [o19x395,o19x597])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0128 : Tree := (.leaf
    [o19x395,o19x683,o19x445,o19x651,o19x640,o19x292])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0129 : Tree := (.leaf [o19x150,o19x395,o19x445,o19x365])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0130 : Tree := (.split [o19x237, o19x242, o19x713, o19x266,
    o19x269, o19x358, o19x397] q19x0f4_part_0126 q19x0f4_part_0127 q19x0f4_part_0128
    q19x0f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0131 : Tree := (.leaf [o19x713])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0132 : Tree := (.leaf [o19x445,o19x287])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0133 : Tree := (.leaf [o19x237,o19x713,o19x445])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0134 : Tree := (.leaf [o19x237,o19x713,o19x445])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0135 : Tree := (.split [o19x150, o19x68, o19x395, o19x242,
    o19x365, o19x508, o19x597, o19x715, o19x100,
   o19x358, o19x397] q19x0f4_part_0131 q19x0f4_part_0132 q19x0f4_part_0133 q19x0f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0136 : Tree := (.split [o19x239, o19x106, o19x173, o19x386,
    o19x92, o19x328, o19x615, o19x5, o19x505, o19x310,
   o19x108, o19x76, o19x534, o19x363, o19x491, o19x364, o19x521, o19x542, o19x611, o19x11,
   o19x714, o19x616, o19x631, o19x510, o19x495, o19x712, o19x575, o19x671, o19x501, o19x513,
   o19x537, o19x543, o19x504, o19x539] q19x0f4_part_0120 q19x0f4_part_0125 q19x0f4_part_0130
    q19x0f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0137 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0138 : Tree := (.leaf [o19x262])
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0139 : Tree := (.split [o19x339, o19x394, o19x607, o19x349,
    o19x528, o19x341, o19x533, o19x545, o19x488,
   o19x606, o19x705, o19x247, o19x490, o19x664, o19x494, o19x570, o19x557, o19x610, o19x620,
   o19x684, o19x617, o19x598, o19x559, o19x614, o19x623, o19x282, o19x179, o19x604, o19x571,
   o19x706, o19x319, o19x253, o19x531, o19x707, o19x398, o19x660, o19x622, o19x602, o19x695,
   o19x546, o19x444, o19x708, o19x259, o19x540, o19x709, o19x662, o19x544, o19x685]
    q19x0f4_part_0115 q19x0f4_part_0136 q19x0f4_part_0137 q19x0f4_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x0f4_part_0140 : Tree := (.split [] q19x0f4_part_0024 q19x0f4_part_0069
    q19x0f4_part_0094 q19x0f4_part_0139)

/-- Generated certificate tree. -/
noncomputable def q19x0f4 : Tree := q19x0f4_part_0140
theorem okq19x0f4 : (covered 19 dirs19 (0, 1, 3) (0, 0, 1) (1, 1, 0) q19x0f4 |||
  (sunMask% [
      "400800a8z19/20001z64/168z21/5000081z393/100402z10/5z17/4z15/1z99/1z54/11z13/2z",
      "67/c2200000800011z245/8401z78/4z97/14400000004400008z19/4z11/4z129/1z94/11z11/",
      "8z414/42z10/1z34/700070002000001z120/b3z24/1980000c0600001z52/1a8700000010e010",
      "800000840000038z397/5a0e0000004040000080820e000007z17/1z21/8z61/501z66/11z22/2",
      "z70/15z22/a0001z74/1z91/4z230/144404000000022z33/104z148/88a002z11/200000008z6",
      "1/405z10/20004z15/8z405/14a0000000080001400002z14/4z37/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
