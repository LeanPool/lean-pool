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


/-- Subdivision tree `q17x0f5` for the tripleq17x0face5 case. -/
noncomputable def q17x0f5 : Tree :=
  (.split [] (.split [o17x170, o17x354, o17x129, o17x664, o17x220, o17x429, o17x97, o17x221,
    o17x161, o17x214, o17x119, o17x120, o17x173, o17x101, o17x153, o17x440, o17x182, o17x10,
    o17x665, o17x216, o17x223, o17x434, o17x45, o17x666, o17x123, o17x128, o17x667, o17x668,
    o17x669, o17x670, o17x384, o17x222] (.split [o17x32, o17x70, o17x194, o17x181, o17x180,
    o17x224, o17x671, o17x672, o17x226, o17x125, o17x673, o17x674, o17x207, o17x208, o17x675,
    o17x25, o17x676] (.leaf [o17x29])
 (.split [o17x1,o17x193] (.leaf [o17x122])
 (.leaf [o17x122])
 (.leaf [o17x122])
 (.leaf [o17x122]))
 (.split [o17x378,o17x677,o17x678,o17x679] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29]))
 (.split [o17x68,o17x680,o17x135] (.leaf [o17x193,o17x679])
 (.leaf [o17x193,o17x130])
 (.leaf [o17x130,o17x681,o17x678])
 (.leaf [o17x130,o17x681,o17x678])))
 (.split [o17x68, o17x70, o17x194, o17x121, o17x414, o17x215, o17x135, o17x180, o17x671, o17x226,
   o17x218, o17x175, o17x674, o17x208] (.split [o17x193] (.leaf [o17x4, o17x122])
 (.leaf [o17x4,o17x39])
 (.leaf [o17x130])
 (.leaf [o17x130]))
 (.split [o17x130,o17x136] (.leaf [o17x193,o17x39])
 (.leaf [o17x66,o17x39])
 (.leaf [o17x185,o17x39])
 (.leaf [o17x185,o17x39]))
 (.split [o17x130] (.leaf [o17x680])
 (.leaf [o17x136])
 (.leaf [o17x680,o17x681,o17x678])
 (.leaf [o17x680,o17x185]))
 (.split [o17x130,o17x136,o17x185] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o17x130, o17x114, o17x32, o17x194, o17x680, o17x181, o17x11, o17x224, o17x671, o17x672,
   o17x681, o17x675, o17x682, o17x683, o17x25, o17x676, o17x290, o17x678, o17x437, o17x684]
   (.leaf [o17x378, o17x143])
 (.split [o17x143] (.leaf [o17x378])
 (.leaf [o17x68])
 (.leaf [o17x378])
 (.leaf [o17x5]))
 (.split [o17x378] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [] (.leaf [o17x378])
 (.leaf [o17x143])
 (.leaf [o17x378])
 (.leaf [o17x378])))
 (.split [o17x130, o17x114, o17x414, o17x181, o17x7, o17x180, o17x224, o17x681, o17x274, o17x377,
   o17x675, o17x290, o17x685] (.split [o17x680, o17x686, o17x671, o17x674, o17x25, o17x190,
   o17x678] (.leaf [o17x68])
 (.leaf [o17x68])
 (.leaf [o17x684])
 (.leaf [o17x68]))
 (.split [o17x686,o17x135,o17x185,o17x314,o17x687] (.leaf [o17x68,o17x680])
 (.leaf [o17x136,o17x226,o17x688])
 (.leaf [o17x680,o17x25,o17x678])
 (.leaf [o17x162,o17x25,o17x678]))
 (.split [o17x449,o17x419,o17x185,o17x11,o17x25,o17x437] (.leaf [o17x143,o17x684])
 (.leaf [o17x378,o17x686])
 (.leaf [o17x378])
 (.leaf [o17x378]))
 (.leaf [o17x378,o17x449,o17x419,o17x143])))
 (.split [o17x130, o17x131, o17x161, o17x166, o17x133, o17x167, o17x414, o17x168, o17x519,
   o17x185, o17x163, o17x359, o17x441, o17x103, o17x139, o17x141, o17x174, o17x272, o17x364,
   o17x689, o17x200, o17x128, o17x203, o17x690, o17x177, o17x145, o17x314, o17x691, o17x516,
   o17x383, o17x184, o17x150, o17x61, o17x222] (.split [o17x170, o17x129, o17x96, o17x97,
   o17x214, o17x194, o17x120, o17x132, o17x101, o17x181, o17x153, o17x135, o17x136, o17x9,
   o17x180, o17x10, o17x692, o17x143, o17x42, o17x693, o17x199, o17x435, o17x123, o17x146,
   o17x108, o17x478, o17x58, o17x290, o17x694, o17x695, o17x438] (.split [o17x354, o17x67,
   o17x94, o17x68, o17x429, o17x70, o17x71, o17x35, o17x121, o17x182, o17x217, o17x39, o17x79,
   o17x179, o17x57, o17x186] (.leaf [o17x664, o17x31, o17x4])
 (.leaf [o17x31,o17x112])
 (.leaf [o17x664,o17x31,o17x112])
 (.leaf [o17x31,o17x112]))
 (.split [o17x94, o17x429, o17x31, o17x32, o17x70, o17x35, o17x121, o17x696, o17x182, o17x137,
   o17x39, o17x78, o17x183, o17x697, o17x57, o17x157, o17x112] (.leaf [o17x79])
 (.leaf [o17x8])
 (.leaf [o17x79])
 (.leaf [o17x162]))
 (.split [o17x354, o17x94, o17x664, o17x429, o17x70, o17x121, o17x696, o17x182, o17x79, o17x420,
   o17x186, o17x112] (.leaf [o17x68, o17x220, o17x221])
 (.leaf [o17x67,o17x31,o17x183])
 (.leaf [o17x220,o17x221])
 (.leaf [o17x31,o17x183]))
 (.split [o17x67, o17x94, o17x429, o17x31, o17x70, o17x162, o17x35, o17x121, o17x696, o17x39,
   o17x183, o17x186, o17x112] (.leaf [o17x79, o17x420, o17x697])
 (.leaf [o17x159,o17x165,o17x57])
 (.leaf [o17x664,o17x79,o17x420])
 (.leaf [o17x159,o17x165,o17x669])))
 (.split [o17x67, o17x94, o17x30, o17x96, o17x114, o17x32, o17x162, o17x120, o17x132, o17x100,
   o17x35, o17x506, o17x101, o17x135, o17x136, o17x137, o17x104, o17x698, o17x39, o17x78,
   o17x622, o17x143, o17x42, o17x45, o17x169, o17x48, o17x49, o17x51, o17x107, o17x525, o17x90,
   o17x164, o17x146, o17x510, o17x699, o17x91, o17x108, o17x57, o17x58, o17x290, o17x670,
   o17x112] (.split [o17x170, o17x159, o17x97, o17x31, o17x33, o17x153] (.leaf [o17x165, o17x55])
 (.leaf [o17x165,o17x55])
 (.leaf [o17x165])
 (.leaf [o17x165]))
 (.split [o17x159, o17x262, o17x152, o17x31, o17x98, o17x33, o17x155, o17x140, o17x158, o17x165]
   (.leaf [o17x153])
 (.leaf [o17x68])
 (.leaf [o17x700])
 (.leaf [o17x68]))
 (.split [o17x170,o17x159,o17x97,o17x31,o17x165,o17x186] (.leaf [o17x33,o17x181])
 (.leaf [o17x33,o17x153])
 (.leaf [o17x181,o17x153,o17x511])
 (.leaf [o17x172]))
 (.split [o17x159, o17x262, o17x504, o17x98, o17x630, o17x38, o17x140, o17x171, o17x701, o17x158,
   o17x511, o17x186] (.leaf [o17x33])
 (.leaf [o17x172])
 (.leaf [o17x172])
 (.leaf [o17x172])))
 (.split [o17x170, o17x354, o17x129, o17x97, o17x214, o17x162, o17x696, o17x181, o17x180, o17x10,
   o17x143, o17x274, o17x197, o17x434, o17x435, o17x667, o17x377, o17x702, o17x108, o17x186,
   o17x290, o17x190] (.split [o17x664, o17x429, o17x221, o17x114, o17x120, o17x101, o17x686,
   o17x136, o17x7, o17x182, o17x692, o17x123, o17x420, o17x675, o17x669, o17x478] (.leaf [o17x94,
   o17x220, o17x688, o17x112])
 (.leaf [o17x94,o17x9,o17x112])
 (.leaf [o17x220,o17x687])
 (.leaf [o17x94,o17x112]))
 (.split [o17x94, o17x120, o17x132, o17x101, o17x136, o17x199, o17x183, o17x165, o17x669,
   o17x703, o17x478, o17x704, o17x695, o17x438, o17x112] (.leaf [o17x664, o17x429, o17x686,
   o17x9, o17x137, o17x79, o17x693, o17x58, o17x694])
 (.leaf [o17x159,o17x67])
 (.leaf [o17x159,o17x262,o17x429,o17x693])
 (.leaf [o17x172,o17x159]))
 (.split [o17x378, o17x221, o17x120, o17x123, o17x420, o17x452] (.leaf [o17x419, o17x7, o17x182,
   o17x224, o17x692])
 (.leaf [o17x172])
 (.leaf [o17x419,o17x7,o17x182,o17x224,o17x692])
 (.leaf [o17x172]))
 (.leaf [o17x172,o17x378]))
 (.split [o17x172, o17x159, o17x30, o17x262, o17x100, o17x140, o17x78, o17x143, o17x512, o17x107,
   o17x525, o17x705, o17x381, o17x90, o17x164, o17x522, o17x478] (.split [o17x96, o17x504,
   o17x49, o17x706, o17x146, o17x91, o17x108, o17x495, o17x511] (.leaf [o17x170])
 (.leaf [o17x32,o17x35,o17x38,o17x110])
 (.leaf [o17x170])
 (.leaf [o17x35,o17x707,o17x548]))
 (.split [o17x96, o17x504, o17x98, o17x35, o17x38, o17x49, o17x146, o17x108, o17x495, o17x511]
   (.leaf [o17x32, o17x91, o17x110])
 (.leaf [o17x514,o17x51,o17x548,o17x110])
 (.leaf [o17x514,o17x707,o17x548])
 (.leaf [o17x514,o17x471,o17x51,o17x548]))
 (.split [o17x504,o17x153,o17x361,o17x49,o17x706,o17x707,o17x548,o17x667] (.leaf [o17x170])
 (.leaf [o17x96,o17x514,o17x108,o17x511])
 (.leaf [o17x170])
 (.leaf [o17x96,o17x514,o17x108,o17x511]))
 (.split [o17x96, o17x504, o17x514, o17x505, o17x356, o17x153, o17x361, o17x548, o17x146,
   o17x108, o17x511] (.leaf [o17x49, o17x707])
 (.leaf [o17x471,o17x49,o17x707])
 (.leaf [o17x471,o17x49,o17x707])
 (.leaf [o17x471,o17x348]))))
 (.split [o17x378, o17x352, o17x708, o17x228, o17x130, o17x449, o17x131, o17x114, o17x419,
   o17x379, o17x328, o17x414, o17x345, o17x346, o17x415, o17x181, o17x709, o17x243, o17x441,
   o17x224, o17x139, o17x681, o17x176, o17x420, o17x422, o17x710, o17x707, o17x290, o17x711,
   o17x452, o17x353, o17x350] (.split [o17x354, o17x263, o17x161, o17x712, o17x395, o17x244,
   o17x182, o17x223, o17x713, o17x672, o17x714, o17x456, o17x715, o17x45, o17x716, o17x717,
   o17x249, o17x718, o17x684, o17x670] (.split [o17x170] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [] (.leaf [o17x170])
 (.leaf [o17x170])
 (.leaf [o17x170])
 (.leaf [o17x362]))
 (.leaf [o17x170,o17x362])
 (.split [o17x362] (.leaf [o17x170])
 (.leaf [o17x236])
 (.leaf [o17x170])
 (.leaf [o17x300])))
 (.split [o17x354, o17x161, o17x214, o17x185, o17x182, o17x246, o17x223, o17x45, o17x719,
   o17x169, o17x718, o17x670, o17x61] (.split [o17x429, o17x221, o17x244, o17x180, o17x693,
   o17x456] (.leaf [o17x170])
 (.leaf [o17x170])
 (.leaf [o17x362,o17x672])
 (.leaf [o17x170,o17x720]))
 (.leaf [o17x170,o17x429,o17x221,o17x362])
 (.split [o17x712,o17x720,o17x713,o17x388,o17x714,o17x249,o17x721] (.leaf [o17x672])
 (.leaf [o17x300])
 (.leaf [o17x300])
 (.leaf [o17x300]))
 (.split [o17x720,o17x359,o17x180,o17x722,o17x86] (.leaf [o17x712,o17x693,o17x714])
 (.leaf [o17x167,o17x714,o17x249])
 (.leaf [o17x300,o17x712])
 (.leaf [o17x358,o17x723,o17x147])))
 (.split [o17x263, o17x302, o17x395, o17x185, o17x182, o17x223, o17x713, o17x715, o17x249,
   o17x417, o17x721, o17x718, o17x400, o17x401, o17x418, o17x424, o17x684] (.split [o17x170,
   o17x724, o17x725, o17x714] (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x300,o17x712,o17x359] (.leaf [o17x354,o17x714,o17x670])
 (.leaf [o17x354,o17x714,o17x670])
 (.leaf [o17x392,o17x725])
 (.leaf [o17x354,o17x392]))
 (.leaf [o17x261])
 (.split [o17x233,o17x392] (.leaf [o17x347])
 (.leaf [o17x347])
 (.leaf [o17x347])
 (.leaf [o17x347])))
 (.split [o17x300, o17x302, o17x214, o17x413, o17x344, o17x395, o17x185, o17x359, o17x713,
   o17x721, o17x400, o17x383, o17x424, o17x438] (.split [o17x354] (.leaf [o17x712, o17x714,
   o17x670])
 (.leaf [o17x712,o17x180])
 (.leaf [o17x712])
 (.leaf [o17x358]))
 (.split [o17x354,o17x358,o17x180] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x392] (.leaf [o17x354])
 (.leaf [o17x354])
 (.leaf [o17x238,o17x347])
 (.leaf [o17x238,o17x271]))
 (.split [o17x354,o17x358] (.leaf [o17x180,o17x271])
 (.leaf [o17x180,o17x271])
 (.leaf [o17x392,o17x271])
 (.leaf [o17x298,o17x271]))))
 (.split [o17x354, o17x97, o17x114, o17x214, o17x162, o17x127, o17x192, o17x134, o17x153,
   o17x135, o17x440, o17x72, o17x180, o17x489, o17x104, o17x360, o17x142, o17x274, o17x171,
   o17x385, o17x175, o17x420, o17x86, o17x87, o17x525, o17x705, o17x382, o17x404, o17x702,
   o17x726, o17x409, o17x147, o17x62, o17x353] (.split [o17x378, o17x352, o17x130, o17x131,
   o17x727, o17x167, o17x414, o17x185, o17x243, o17x223, o17x362, o17x388, o17x45, o17x169,
   o17x690, o17x707, o17x348, o17x164, o17x451, o17x452, o17x412, o17x61] (.split [o17x170,
   o17x419, o17x345, o17x434, o17x350, o17x222] (.leaf [o17x221, o17x182, o17x246, o17x224,
   o17x728])
 (.leaf [o17x172])
 (.leaf [o17x221,o17x182,o17x246,o17x224,o17x728])
 (.leaf [o17x159]))
 (.leaf [o17x172,o17x170])
 (.split [o17x708, o17x449, o17x161, o17x419, o17x328, o17x720, o17x345, o17x358, o17x246,
   o17x224, o17x728, o17x729, o17x710, o17x548, o17x282, o17x350] (.leaf [o17x228, o17x722])
 (.leaf [o17x324,o17x334])
 (.leaf [o17x228,o17x324,o17x334,o17x723])
 (.leaf [o17x324,o17x242,o17x334]))
 (.split [o17x324, o17x328, o17x345, o17x355, o17x358, o17x730, o17x729, o17x218, o17x334,
   o17x731, o17x710, o17x376, o17x548, o17x411, o17x386] (.leaf [o17x172, o17x30, o17x449,
   o17x732])
 (.leaf [o17x172,o17x159])
 (.leaf [o17x708,o17x449,o17x720,o17x242,o17x357,o17x310,o17x733,o17x282,o17x732])
 (.leaf [o17x172,o17x30])))
 (.split [o17x172, o17x159, o17x30, o17x262, o17x330, o17x361, o17x309, o17x362, o17x512,
   o17x548, o17x164, o17x522, o17x337, o17x691, o17x516, o17x179, o17x319] (.split [o17x514,
   o17x139, o17x140, o17x177, o17x707, o17x283, o17x667, o17x478] (.leaf [o17x378])
 (.leaf [o17x325,o17x504,o17x348,o17x493])
 (.leaf [o17x378])
 (.leaf [o17x325,o17x504,o17x348,o17x493]))
 (.split [o17x325, o17x504, o17x514, o17x471, o17x138, o17x139, o17x140, o17x367, o17x348,
   o17x493, o17x478] (.leaf [o17x505, o17x283, o17x667])
 (.leaf [o17x505,o17x108])
 (.leaf [o17x283,o17x667])
 (.leaf [o17x505,o17x283,o17x667]))
 (.split [o17x325, o17x514, o17x312, o17x367, o17x348, o17x544, o17x493, o17x283, o17x734] (.leaf
   [o17x378])
 (.leaf [o17x267,o17x667,o17x478])
 (.leaf [o17x378])
 (.leaf [o17x263,o17x267,o17x268,o17x336]))
 (.split [o17x325, o17x514, o17x267, o17x268, o17x367, o17x348, o17x544, o17x493, o17x283] (.leaf
   [o17x504, o17x667, o17x478])
 (.leaf [o17x504,o17x505,o17x336,o17x287])
 (.leaf [o17x263,o17x312,o17x336])
 (.leaf [o17x504,o17x336,o17x281,o17x287])))
 (.split [o17x378, o17x352, o17x325, o17x131, o17x328, o17x414, o17x345, o17x395, o17x355,
   o17x242, o17x185, o17x243, o17x358, o17x359, o17x223, o17x139, o17x728, o17x362, o17x730,
   o17x218, o17x45, o17x733, o17x367, o17x348, o17x548, o17x282, o17x451, o17x411, o17x732,
   o17x296, o17x350] (.split [o17x708, o17x130, o17x324, o17x449, o17x302, o17x727, o17x344,
   o17x224, o17x310, o17x334, o17x710, o17x164] (.leaf [o17x228, o17x419])
 (.leaf [o17x264,o17x386])
 (.leaf [o17x300,o17x228,o17x419])
 (.leaf [o17x301,o17x264,o17x281]))
 (.split [o17x301, o17x324, o17x449, o17x264, o17x302, o17x513, o17x727, o17x267, o17x167,
   o17x271, o17x334, o17x164, o17x386] (.leaf [o17x708, o17x310, o17x710])
 (.leaf [o17x172,o17x710,o17x376])
 (.leaf [o17x310,o17x276,o17x710])
 (.leaf [o17x172,o17x376,o17x281]))
 (.split [o17x300, o17x301, o17x130, o17x324, o17x449, o17x302, o17x267, o17x344, o17x303,
   o17x224, o17x416, o17x271, o17x310, o17x381, o17x281, o17x164] (.leaf [o17x419, o17x334])
 (.leaf [o17x264,o17x334])
 (.leaf [o17x419,o17x238])
 (.leaf [o17x264,o17x334]))
 (.split [o17x324, o17x449, o17x263, o17x264, o17x302, o17x513, o17x727, o17x267, o17x357,
   o17x224, o17x271, o17x309, o17x276, o17x334, o17x281, o17x372, o17x386] (.leaf [o17x310])
 (.leaf [o17x167])
 (.leaf [o17x310])
 (.leaf [o17x245])))
 (.split [o17x262, o17x301, o17x324, o17x325, o17x263, o17x161, o17x328, o17x513, o17x267,
   o17x330, o17x167, o17x345, o17x355, o17x168, o17x357, o17x358, o17x359, o17x735, o17x271,
   o17x309, o17x627, o17x362, o17x681, o17x45, o17x334, o17x312, o17x518, o17x736, o17x367,
   o17x348, o17x281, o17x282, o17x283, o17x377, o17x285, o17x337, o17x287, o17x516, o17x319,
   o17x186, o17x290, o17x296] (.split [o17x172, o17x378, o17x131, o17x264, o17x376, o17x164]
   (.leaf [o17x223, o17x139, o17x493])
 (.leaf [o17x159])
 (.leaf [o17x266,o17x223])
 (.leaf [o17x266,o17x139]))
 (.split [o17x172, o17x30, o17x327, o17x514, o17x662, o17x268, o17x361, o17x376, o17x336,
   o17x493, o17x164, o17x737, o17x374] (.leaf [o17x159])
 (.leaf [o17x159])
 (.leaf [o17x266])
 (.leaf [o17x159]))
 (.split [o17x172,o17x378,o17x131,o17x264,o17x266,o17x139] (.leaf [o17x376])
 (.leaf [o17x376])
 (.leaf [o17x376,o17x279])
 (.leaf [o17x376,o17x279]))
 (.split [o17x172, o17x30, o17x369, o17x327, o17x264, o17x266, o17x370, o17x361, o17x376,
   o17x374] (.leaf [o17x738])
 (.leaf [o17x300])
 (.leaf [o17x131,o17x371])
 (.leaf [o17x300])))))
theorem okq17x0f5 : (covered 17 dirs17 (0, 1, 3) (0, 0, -1) (1, 1, 0) q17x0f5 |||
  (sunMask% [
      "401200000024z23/8z40/100400000008z38/8z46/1z94/8060000000cz21/1z67/2z155/8z126",
      "/208z19/4z14/8z396/2z156/1010024000004z102/2404800000008z47/4z39/2z10/1z22/2z7",
      "6/700010002z44/2z36/1z295/2z36/2z439/4z66/208000004000000004z65/4z63/8z36/8480",
      "000024z13/8z90/1018000000cz18/4z103/4z134/2020000001z139/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
