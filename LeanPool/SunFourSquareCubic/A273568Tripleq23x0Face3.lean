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
noncomputable def q23x0f3 : Tree :=
  (.split [] (.split [o23x215, o23x382, o23x426, o23x522, o23x242, o23x620, o23x132, o23x134,
    o23x201, o23x621, o23x622, o23x243, o23x623, o23x624, o23x191, o23x392, o23x625, o23x141,
    o23x97, o23x177, o23x100, o23x626, o23x627, o23x439, o23x628, o23x629, o23x630, o23x631,
    o23x632, o23x52, o23x145, o23x633, o23x634, o23x28, o23x287, o23x635, o23x636, o23x478,
    o23x637, o23x638, o23x244, o23x639] (.split [o23x2, o23x241, o23x80, o23x640, o23x156,
    o23x213, o23x7, o23x35, o23x36, o23x233, o23x37, o23x641, o23x92, o23x192, o23x642, o23x643,
    o23x198, o23x644, o23x236, o23x645, o23x144, o23x237, o23x163, o23x646, o23x647, o23x152,
    o23x648, o23x65, o23x268, o23x649] (.leaf [o23x31])
 (.leaf [o23x31])
 (.split [o23x650,o23x9,o23x651,o23x652,o23x147,o23x653] (.leaf [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x430,o23x136])
 (.leaf [o23x452,o23x430]))
 (.split [o23x650,o23x430,o23x654,o23x655,o23x651,o23x656,o23x657,o23x653] (.leaf [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x31])))
 (.split [o23x2, o23x241, o23x80, o23x213, o23x7, o23x131, o23x658, o23x9, o23x233, o23x659,
   o23x641, o23x136, o23x483, o23x192, o23x139, o23x94, o23x651, o23x214, o23x142, o23x198,
   o23x45, o23x236, o23x645, o23x144, o23x163, o23x185, o23x25, o23x152, o23x65, o23x29, o23x649,
   o23x147] (.leaf [o23x31])
 (.split [o23x35,o23x660,o23x38,o23x43,o23x237,o23x69,o23x70,o23x76] (.leaf [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x362,o23x661])
 (.leaf []))
 (.split [o23x496, o23x662, o23x431, o23x84, o23x660, o23x38, o23x362, o23x237, o23x117, o23x661]
   (.leaf [o23x70])
 (.leaf [o23x199])
 (.leaf [o23x199])
 (.leaf [o23x199]))
 (.split [o23x640,o23x35,o23x660,o23x92,o23x237,o23x661,o23x653] (.leaf [o23x650,o23x663,o23x652])
 (.leaf [o23x84,o23x664,o23x69])
 (.leaf [o23x663,o23x664])
 (.leaf [o23x663,o23x652])))
 (.split [o23x80, o23x156, o23x213, o23x131, o23x431, o23x665, o23x660, o23x641, o23x666, o23x42,
   o23x137, o23x483, o23x651, o23x142, o23x474, o23x667, o23x237, o23x668, o23x185, o23x661,
   o23x669, o23x649, o23x146, o23x670, o23x653] (.split [o23x2, o23x241, o23x640, o23x233,
   o23x659, o23x92, o23x671, o23x663, o23x198, o23x45, o23x236, o23x645, o23x25, o23x65, o23x29]
   (.leaf [o23x430, o23x144, o23x652])
 (.leaf [o23x199,o23x362,o23x652])
 (.leaf [o23x199,o23x430,o23x362])
 (.leaf [o23x199,o23x430,o23x652]))
 (.split [o23x199,o23x2,o23x241,o23x659,o23x362,o23x29] (.leaf [o23x645,o23x117])
 (.leaf [o23x117])
 (.leaf [o23x117])
 (.leaf [o23x645]))
 (.split [o23x199,o23x200,o23x430,o23x233,o23x659,o23x98,o23x362] (.leaf [o23x2,o23x468,o23x29])
 (.leaf [o23x32,o23x117,o23x520,o23x62])
 (.leaf [o23x32,o23x381,o23x398,o23x468])
 (.leaf [o23x32,o23x672,o23x640,o23x520]))
 (.split [o23x199,o23x241,o23x672,o23x640,o23x430,o23x45] (.leaf [o23x2,o23x444,o23x520])
 (.leaf [o23x2,o23x362,o23x29])
 (.leaf [o23x2,o23x347,o23x673,o23x664,o23x520])
 (.leaf [o23x2,o23x444,o23x520])))
 (.split [o23x2, o23x640, o23x452, o23x156, o23x430, o23x36, o23x37, o23x674, o23x671, o23x137,
   o23x93, o23x643, o23x663, o23x651, o23x236, o23x675, o23x50, o23x237, o23x676, o23x163,
   o23x656, o23x518, o23x459, o23x677, o23x678, o23x657, o23x669, o23x649, o23x679, o23x146,
   o23x680, o23x653] (.split [o23x241, o23x444, o23x672, o23x650, o23x92, o23x654, o23x655,
   o23x198, o23x268, o23x681] (.leaf [o23x233, o23x682, o23x144])
 (.leaf [o23x80,o23x7,o23x641,o23x644,o23x152])
 (.leaf [o23x233,o23x641])
 (.leaf [o23x683,o23x142]))
 (.split [o23x241, o23x80, o23x233, o23x641, o23x92, o23x483, o23x198, o23x645, o23x652, o23x646,
   o23x647, o23x152, o23x670] (.leaf [o23x444, o23x650, o23x7, o23x644])
 (.leaf [o23x650,o23x7,o23x131,o23x136])
 (.leaf [o23x444,o23x131,o23x431,o23x520])
 (.leaf [o23x444,o23x650]))
 (.split [o23x148, o23x444, o23x672, o23x340, o23x641, o23x92, o23x483, o23x142, o23x684,
   o23x520, o23x450, o23x670, o23x681] (.leaf [o23x650, o23x654])
 (.leaf [o23x80,o23x131,o23x431,o23x652])
 (.leaf [o23x199,o23x131,o23x431])
 (.leaf [o23x199,o23x685,o23x654]))
 (.split [o23x148, o23x444, o23x672, o23x650, o23x340, o23x683, o23x92, o23x483, o23x654,
   o23x142, o23x450, o23x670, o23x681] (.leaf [])
 (.leaf [o23x684])
 (.leaf [o23x684])
 (.leaf [o23x496]))))
 (.split [o23x79, o23x126, o23x213, o23x445, o23x204, o23x131, o23x662, o23x233, o23x660, o23x38,
   o23x243, o23x686, o23x687, o23x202, o23x446, o23x136, o23x137, o23x150, o23x192, o23x141,
   o23x266, o23x688, o23x626, o23x548, o23x142, o23x689, o23x690, o23x691, o23x692, o23x181,
   o23x236, o23x237, o23x115, o23x52, o23x116, o23x117, o23x693, o23x184, o23x185, o23x694,
   o23x120, o23x152, o23x661, o23x635, o23x695, o23x696, o23x638, o23x492, o23x239, o23x75,
   o23x443] (.split [o23x215, o23x80, o23x522, o23x127, o23x128, o23x7, o23x620, o23x132,
   o23x134, o23x84, o23x659, o23x641, o23x88, o23x41, o23x483, o23x234, o23x97, o23x98, o23x177,
   o23x697, o23x100, o23x214, o23x198, o23x45, o23x475, o23x698, o23x163, o23x153, o23x216,
   o23x517, o23x197, o23x25, o23x60, o23x699, o23x238, o23x62, o23x29, o23x187, o23x70, o23x72,
   o23x74, o23x76, o23x244, o23x147] (.split [o23x2, o23x241, o23x200, o23x382, o23x35, o23x622,
   o23x191, o23x43, o23x439, o23x645, o23x362, o23x51] (.leaf [o23x32, o23x59])
 (.leaf [o23x32,o23x59])
 (.leaf [o23x32])
 (.leaf []))
 (.split [o23x199,o23x32,o23x200,o23x43,o23x51] (.leaf [o23x439,o23x118])
 (.leaf [o23x193,o23x178])
 (.leaf [o23x193,o23x178])
 (.leaf [o23x439]))
 (.split [o23x199,o23x32,o23x200,o23x439,o23x700] (.leaf [o23x51])
 (.leaf [o23x178,o23x51])
 (.leaf [o23x51,o23x183])
 (.leaf [o23x520]))
 (.split [o23x199,o23x2,o23x200,o23x191,o23x439,o23x362] (.leaf [o23x645])
 (.leaf [o23x32,o23x51])
 (.leaf [])
 (.leaf [])))
 (.split [o23x199, o23x32, o23x80, o23x200, o23x522, o23x127, o23x173, o23x128, o23x174, o23x337,
   o23x132, o23x84, o23x41, o23x583, o23x193, o23x98, o23x175, o23x100, o23x198, o23x46, o23x179,
   o23x195, o23x207, o23x590, o23x51, o23x475, o23x183, o23x153, o23x701, o23x699, o23x62]
   (.split [o23x129, o23x82, o23x35, o23x134, o23x43, o23x94, o23x214, o23x118] (.leaf [o23x215])
 (.leaf [o23x138,o23x205,o23x208])
 (.leaf [o23x138,o23x697,o23x205,o23x208,o23x664])
 (.leaf [o23x215,o23x697]))
 (.split [o23x129, o23x82, o23x134, o23x43, o23x138, o23x205, o23x206, o23x180, o23x208, o23x118,
   o23x186, o23x414] (.leaf [o23x35, o23x214])
 (.leaf [o23x35,o23x209])
 (.leaf [o23x215,o23x697])
 (.leaf [o23x697,o23x664]))
 (.split [o23x215,o23x129,o23x697,o23x118,o23x186,o23x414] (.leaf [o23x134,o23x96])
 (.leaf [o23x134,o23x96])
 (.leaf [o23x514,o23x702])
 (.leaf [o23x514,o23x134,o23x702]))
 (.split [o23x215,o23x134,o23x697,o23x414,o23x29] (.leaf [o23x214])
 (.leaf [o23x702,o23x186])
 (.leaf [o23x702])
 (.leaf [o23x439,o23x702])))
 (.split [o23x215, o23x199, o23x32, o23x200, o23x127, o23x173, o23x514, o23x431, o23x499, o23x84,
   o23x697, o23x703, o23x628, o23x256, o23x702, o23x631, o23x153, o23x366, o23x704, o23x410,
   o23x520, o23x414, o23x62] (.split [o23x80, o23x659, o23x699, o23x705] (.leaf [o23x134,
   o23x51])
 (.leaf [o23x134,o23x51])
 (.leaf [o23x51])
 (.leaf [o23x134]))
 (.split [o23x174,o23x178,o23x198,o23x51,o23x699] (.leaf [o23x80,o23x705])
 (.leaf [o23x80,o23x186])
 (.leaf [o23x386,o23x533,o23x518,o23x705])
 (.leaf [o23x80,o23x386,o23x705]))
 (.split [o23x496,o23x386,o23x178,o23x533,o23x518,o23x705] (.leaf [o23x80,o23x174,o23x51])
 (.leaf [o23x174,o23x51])
 (.leaf [o23x290,o23x51,o23x706])
 (.leaf [o23x80,o23x659,o23x290]))
 (.split [o23x80,o23x386,o23x659,o23x705] (.leaf [o23x161])
 (.leaf [o23x699])
 (.leaf [o23x381])
 (.leaf [o23x381])))
 (.split [o23x215, o23x199, o23x80, o23x200, o23x522, o23x496, o23x620, o23x431, o23x659,
   o23x191, o23x234, o23x98, o23x697, o23x703, o23x439, o23x362, o23x161, o23x475, o23x62]
   (.split [o23x335, o23x127, o23x132, o23x134, o23x214, o23x698, o23x699, o23x29] (.leaf
   [o23x2])
 (.leaf [o23x2,o23x32,o23x520])
 (.leaf [o23x32,o23x499,o23x520])
 (.leaf [o23x32,o23x520]))
 (.split [o23x32,o23x127,o23x134,o23x499,o23x175,o23x702,o23x520,o23x414] (.leaf [o23x214])
 (.leaf [o23x214])
 (.leaf [])
 (.leaf [o23x214]))
 (.split [o23x32,o23x127,o23x514,o23x499,o23x707,o23x520,o23x414] (.leaf [o23x134])
 (.leaf [o23x386])
 (.leaf [o23x381])
 (.leaf [o23x381]))
 (.split [o23x32,o23x335,o23x217,o23x514,o23x134,o23x432,o23x520] (.leaf [o23x97])
 (.leaf [o23x499])
 (.leaf [o23x381,o23x708])
 (.leaf [o23x381,o23x708]))))
 (.split [o23x382, o23x426, o23x496, o23x709, o23x204, o23x337, o23x514, o23x431, o23x710,
   o23x149, o23x243, o23x481, o23x437, o23x438, o23x446, o23x489, o23x150, o23x707, o23x711,
   o23x234, o23x544, o23x712, o23x703, o23x275, o23x439, o23x205, o23x713, o23x714, o23x715,
   o23x716, o23x515, o23x357, o23x143, o23x447, o23x628, o23x407, o23x474, o23x717, o23x475,
   o23x518, o23x410, o23x520, o23x374, o23x414, o23x718, o23x415, o23x636, o23x719, o23x720,
   o23x229, o23x721] (.split [o23x215, o23x199, o23x32, o23x381, o23x242, o23x213, o23x131,
   o23x708, o23x665, o23x483, o23x141, o23x398, o23x722, o23x626, o23x142, o23x723, o23x366,
   o23x458, o23x184] (.split [o23x200, o23x33, o23x430, o23x132, o23x499, o23x233, o23x236]
   (.leaf [o23x80, o23x659])
 (.leaf [o23x80,o23x217])
 (.leaf [o23x217])
 (.leaf [o23x399]))
 (.split [o23x200,o23x427,o23x217,o23x233,o23x686,o23x236,o23x116] (.leaf [o23x80])
 (.leaf [o23x80])
 (.leaf [o23x84])
 (.leaf [o23x430]))
 (.split [o23x200,o23x427,o23x430,o23x217,o23x176,o23x236,o23x116,o23x724] (.leaf [o23x497])
 (.leaf [])
 (.leaf [o23x497])
 (.leaf [o23x497]))
 (.split [o23x33, o23x427, o23x430, o23x386, o23x497, o23x725, o23x326, o23x726] (.leaf [o23x200,
   o23x236])
 (.leaf [o23x200,o23x217,o23x236])
 (.leaf [o23x305,o23x200,o23x236])
 (.leaf [o23x305])))
 (.split [o23x215, o23x199, o23x32, o23x200, o23x427, o23x128, o23x131, o23x217, o23x386,
   o23x233, o23x722, o23x626, o23x236, o23x115, o23x116, o23x366, o23x724, o23x533, o23x727,
   o23x449, o23x661, o23x62, o23x706] (.split [o23x381, o23x708, o23x84, o23x728] (.leaf
   [o23x80])
 (.leaf [o23x80])
 (.leaf [o23x725])
 (.leaf [o23x725]))
 (.split [o23x213,o23x84,o23x290,o23x256,o23x237,o23x728] (.leaf [o23x381,o23x708,o23x178])
 (.leaf [o23x178,o23x704,o23x370])
 (.leaf [o23x129,o23x370])
 (.leaf [o23x381,o23x129,o23x370]))
 (.split [o23x129,o23x487,o23x290,o23x725,o23x370] (.leaf [o23x381,o23x84,o23x728])
 (.leaf [o23x84,o23x256,o23x237,o23x728])
 (.leaf [o23x381,o23x473])
 (.leaf [o23x381,o23x728]))
 (.split [o23x381,o23x708,o23x728,o23x725] (.leaf [o23x430])
 (.leaf [o23x370])
 (.leaf [o23x430,o23x370])
 (.leaf [o23x430,o23x370])))
 (.split [o23x215, o23x32, o23x381, o23x200, o23x242, o23x427, o23x173, o23x128, o23x129,
   o23x386, o23x432, o23x38, o23x482, o23x344, o23x592, o23x176, o23x398, o23x402, o23x487,
   o23x729, o23x725, o23x366, o23x370, o23x184, o23x449, o23x476, o23x152, o23x376, o23x479,
   o23x76, o23x616] (.split [o23x199, o23x430, o23x722, o23x116, o23x326] (.leaf [o23x142,
   o23x724])
 (.leaf [o23x724])
 (.leaf [o23x473,o23x724])
 (.leaf [o23x497]))
 (.split [o23x199,o23x174,o23x722,o23x473,o23x116,o23x416] (.leaf [o23x430,o23x233,o23x724])
 (.leaf [o23x233,o23x724])
 (.leaf [o23x430,o23x397])
 (.leaf [o23x430,o23x397]))
 (.split [o23x174, o23x430, o23x389, o23x342, o23x434, o23x473, o23x116, o23x123, o23x416,
   o23x491, o23x478, o23x492] (.leaf [o23x722, o23x723])
 (.leaf [o23x199,o23x722])
 (.leaf [o23x338,o23x493])
 (.leaf [o23x338,o23x497]))
 (.split [o23x174, o23x430, o23x338, o23x389, o23x342, o23x390, o23x497, o23x416] (.leaf
   [o23x199, o23x722])
 (.leaf [o23x434,o23x722,o23x723,o23x123,o23x492])
 (.leaf [o23x434,o23x123,o23x492])
 (.leaf [o23x199])))
 (.split [o23x199, o23x381, o23x242, o23x427, o23x173, o23x730, o23x385, o23x430, o23x386,
   o23x708, o23x310, o23x432, o23x665, o23x191, o23x344, o23x141, o23x398, o23x399, o23x722,
   o23x468, o23x402, o23x497, o23x347, o23x487, o23x348, o23x471, o23x354, o23x356, o23x440,
   o23x195, o23x207, o23x360, o23x323, o23x484, o23x725, o23x366, o23x517, o23x326, o23x184,
   o23x726, o23x449, o23x459, o23x498, o23x238] (.split [o23x215, o23x305, o23x32, o23x483,
   o23x142, o23x723] (.leaf [])
 (.leaf [])
 (.leaf [o23x200,o23x370])
 (.leaf [o23x731]))
 (.split [o23x215,o23x32,o23x200,o23x142,o23x732] (.leaf [o23x236])
 (.leaf [o23x236,o23x370])
 (.leaf [o23x290,o23x370])
 (.leaf [o23x370]))
 (.split [o23x215,o23x32,o23x200,o23x342,o23x370] (.leaf [o23x142])
 (.leaf [o23x482,o23x290])
 (.leaf [o23x482,o23x290])
 (.leaf [o23x142,o23x359]))
 (.split [o23x305, o23x79, o23x32, o23x521, o23x733, o23x338, o23x342, o23x483, o23x142, o23x370,
   o23x58, o23x731] (.leaf [])
 (.leaf [o23x200])
 (.leaf [o23x200,o23x359])
 (.leaf [o23x200,o23x359]))))
 (.split [o23x199, o23x79, o23x126, o23x522, o23x242, o23x734, o23x204, o23x733, o23x430,
   o23x488, o23x432, o23x665, o23x666, o23x93, o23x483, o23x642, o23x663, o23x234, o23x399,
   o23x468, o23x703, o23x402, o23x651, o23x142, o23x713, o23x716, o23x690, o23x735, o23x180,
   o23x195, o23x736, o23x322, o23x629, o23x737, o23x562, o23x727, o23x738, o23x739, o23x633,
   o23x661, o23x374, o23x442] (.split [o23x305, o23x672, o23x452, o23x156, o23x339, o23x340,
   o23x134, o23x674, o23x624, o23x437, o23x392, o23x740, o23x643, o23x627, o23x212, o23x741,
   o23x742, o23x743, o23x744, o23x745, o23x673, o23x746, o23x747, o23x237, o23x163, o23x518,
   o23x459, o23x684, o23x748, o23x371, o23x520, o23x749] (.split [o23x148, o23x444, o23x640,
   o23x750, o23x751, o23x36, o23x685, o23x191, o23x394, o23x439, o23x752, o23x753, o23x154]
   (.leaf [o23x213])
 (.leaf [o23x676])
 (.leaf [o23x676])
 (.leaf []))
 (.split [o23x148, o23x444, o23x640, o23x730, o23x751, o23x36, o23x191, o23x394, o23x439,
   o23x752, o23x753, o23x236, o23x676, o23x154] (.leaf [o23x215, o23x685, o23x654])
 (.leaf [o23x215,o23x131,o23x431])
 (.leaf [o23x381,o23x131,o23x431,o23x754])
 (.leaf [o23x750,o23x685]))
 (.split [o23x381, o23x521, o23x730, o23x514, o23x191, o23x394, o23x487, o23x752, o23x447,
   o23x755, o23x756, o23x754, o23x731] (.leaf [o23x148, o23x750])
 (.leaf [o23x148,o23x131,o23x431,o23x236])
 (.leaf [o23x750,o23x431,o23x310,o23x438])
 (.leaf [o23x148,o23x750,o23x310,o23x441]))
 (.split [o23x148, o23x521, o23x640, o23x750, o23x757, o23x685, o23x394, o23x487, o23x406,
   o23x753] (.leaf [o23x751, o23x439])
 (.leaf [o23x730,o23x514])
 (.leaf [o23x381,o23x730,o23x310,o23x447,o23x441])
 (.leaf [o23x514,o23x758,o23x441])))
 (.split [o23x381, o23x452, o23x496, o23x730, o23x709, o23x131, o23x620, o23x431, o23x437,
   o23x191, o23x345, o23x625, o23x627, o23x439, o23x212, o23x741, o23x743, o23x752, o23x745,
   o23x628, o23x474, o23x518, o23x759, o23x760, o23x185] (.split [o23x215, o23x521, o23x672,
   o23x640, o23x134, o23x347] (.leaf [o23x305, o23x148, o23x236])
 (.leaf [o23x305,o23x45,o23x236,o23x723,o23x678])
 (.leaf [o23x305,o23x723,o23x326])
 (.leaf [o23x305,o23x148,o23x236]))
 (.split [o23x215, o23x32, o23x708, o23x514, o23x134, o23x398, o23x723] (.leaf [o23x200, o23x672,
   o23x640, o23x236])
 (.leaf [o23x80,o23x200,o23x98,o23x177])
 (.leaf [o23x200,o23x236,o23x725,o23x366])
 (.leaf [o23x305,o23x177,o23x326]))
 (.split [o23x215,o23x305,o23x32,o23x708,o23x723,o23x326] (.leaf [o23x731])
 (.leaf [o23x415])
 (.leaf [o23x415])
 (.leaf [o23x731,o23x415]))
 (.split [o23x305, o23x521, o23x672, o23x708, o23x514, o23x624, o23x740, o23x394, o23x347,
   o23x487, o23x323, o23x368, o23x326, o23x731, o23x520] (.leaf [o23x215, o23x134, o23x754])
 (.leaf [o23x215,o23x134,o23x723])
 (.leaf [o23x215,o23x723,o23x754])
 (.leaf [o23x134,o23x441,o23x754])))
 (.split [o23x305, o23x381, o23x521, o23x496, o23x730, o23x308, o23x708, o23x514, o23x431,
   o23x310, o23x761, o23x481, o23x390, o23x435, o23x438, o23x191, o23x497, o23x627, o23x347,
   o23x487, o23x439, o23x743, o23x440, o23x447, o23x323, o23x474, o23x368, o23x326, o23x441,
   o23x459, o23x731, o23x520] (.split [o23x672, o23x709, o23x338, o23x394, o23x745, o23x628,
   o23x518] (.leaf [o23x624, o23x754])
 (.leaf [o23x624,o23x723])
 (.leaf [o23x386,o23x351,o23x723])
 (.leaf [o23x750,o23x624,o23x754]))
 (.split [o23x213, o23x709, o23x337, o23x131, o23x386, o23x710, o23x628, o23x723, o23x518,
   o23x415] (.leaf [o23x215])
 (.leaf [o23x215])
 (.leaf [o23x215])
 (.leaf [o23x348]))
 (.split [o23x709,o23x337,o23x338,o23x386,o23x342,o23x348,o23x207,o23x518] (.leaf [])
 (.leaf [o23x628,o23x58])
 (.leaf [o23x334])
 (.leaf [o23x334]))
 (.leaf [o23x334]))
 (.split [o23x305, o23x381, o23x521, o23x672, o23x452, o23x496, o23x730, o23x338, o23x339,
   o23x514, o23x340, o23x310, o23x481, o23x623, o23x674, o23x394, o23x487, o23x743, o23x406,
   o23x447, o23x762, o23x755, o23x756, o23x368, o23x441, o23x518, o23x459, o23x731, o23x763,
   o23x520] (.split [o23x750, o23x134, o23x685, o23x627, o23x745, o23x747, o23x749] (.leaf
   [o23x334])
 (.leaf [o23x334])
 (.leaf [o23x334])
 (.leaf [o23x334]))
 (.split [o23x750,o23x308,o23x627,o23x440,o23x745,o23x754] (.leaf [o23x156,o23x134])
 (.leaf [o23x134,o23x438])
 (.leaf [o23x334])
 (.leaf [o23x334]))
 (.leaf [o23x334])
 (.leaf [o23x334]))))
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
