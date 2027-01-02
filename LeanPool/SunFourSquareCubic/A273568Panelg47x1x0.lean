/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves47

/-! # Panelg47x1x0 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g47x1x0f0` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f0 : Tree := (.split (.split (.leaf [e47x0])
 (.leaf [e47x0])
 (.leaf [e47x0])
 (.leaf [e47x0]))
 (.split (.split (.leaf [e47x0])
 (.leaf [e47x1])
 (.leaf [e47x1])
 (.leaf [e47x0]))
 (.leaf [e47x1])
 (.leaf [e47x1])
 (.leaf [e47x34,e47x447,e47x35,e47x36,e47x12,e47x448,e47x449,e47x450]))
 (.split (.leaf [e47x0])
 (.leaf [e47x1])
 (.leaf [e47x1])
 (.leaf [e47x2, e47x5, e47x6, e47x7, e47x8, e47x10, e47x15, e47x451, e47x452, e47x453, e47x40,
   e47x41, e47x42, e47x149, e47x346, e47x454, e47x455, e47x45, e47x47, e47x349, e47x353, e47x419,
   e47x355, e47x456, e47x457, e47x358, e47x458, e47x361, e47x459, e47x460, e47x364, e47x461,
   e47x395, e47x462, e47x368, e47x463, e47x464, e47x465, e47x466, e47x467, e47x468, e47x469,
   e47x260, e47x470, e47x471, e47x472, e47x473, e47x474, e47x475, e47x476, e47x477, e47x478,
   e47x479, e47x480]))
 (.leaf [e47x0]))
theorem okg47x1x0f0 : certify 47 ds47 8 true (0, 1, 3) (1, 0, 0) (0, 1, 1) g47x1x0f0 = true := by
  decide +kernel
/-- Subdivision tree `g47x1x0f1` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f1 : Tree := (.split (.split (.leaf [e47x16])
 (.leaf [e47x16])
 (.leaf [e47x16])
 (.leaf [e47x16]))
 (.split (.split (.leaf [e47x16])
 (.leaf [e47x17])
 (.leaf [e47x17])
 (.leaf [e47x16]))
 (.leaf [e47x17])
 (.leaf [e47x17])
 (.leaf [e47x148,e47x334,e47x234,e47x481,e47x28,e47x482,e47x483,e47x484]))
 (.split (.leaf [e47x16])
 (.leaf [e47x17])
 (.leaf [e47x17])
 (.leaf [e47x20, e47x21, e47x22, e47x23, e47x24, e47x31, e47x26, e47x282, e47x152, e47x335,
   e47x283, e47x485, e47x486, e47x487, e47x488, e47x489, e47x347, e47x348, e47x192, e47x285,
   e47x350, e47x490, e47x354, e47x356, e47x357, e47x491, e47x392, e47x492, e47x493, e47x363,
   e47x494, e47x495, e47x366, e47x496, e47x367, e47x497, e47x498, e47x499, e47x500, e47x501,
   e47x502, e47x503, e47x160, e47x504, e47x505, e47x506, e47x507, e47x508, e47x509, e47x510,
   e47x511, e47x512, e47x513, e47x514]))
 (.leaf [e47x16]))
theorem okg47x1x0f1 : certify 47 ds47 8 true (0, 1, 3) (-1, 0, 0) (0, 1, 1) g47x1x0f1 = true :=
  by decide +kernel
/-- Subdivision tree `g47x1x0f2` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f2 : Tree := (.split (.leaf [e47x0])
 (.split (.leaf [e47x0])
 (.leaf [e47x0])
 (.leaf [e47x32,e47x14,e47x30,e47x33])
 (.leaf [e47x32,e47x14,e47x30,e47x33]))
 (.split (.leaf [e47x32,e47x14,e47x30,e47x33])
 (.leaf [e47x32,e47x14,e47x30,e47x33])
 (.leaf [e47x16])
 (.leaf [e47x16]))
 (.leaf [e47x16]))
theorem okg47x1x0f2 : certify 47 ds47 8 true (0, 1, 3) (0, 1, 0) (1, 0, 1) g47x1x0f2 = true := by
  decide +kernel
/-- Subdivision tree `g47x1x0f3` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f3 : Tree :=
  (.split (.split (.leaf [e47x34, e47x3, e47x133, e47x35, e47x8, e47x279, e47x37, e47x135,
    e47x38, e47x107, e47x43, e47x44, e47x108, e47x109, e47x157, e47x172, e47x47, e47x48, e47x50,
    e47x51, e47x110, e47x111, e47x53, e47x54, e47x55, e47x56, e47x57, e47x59, e47x154, e47x62,
    e47x63, e47x64, e47x69, e47x140, e47x141, e47x74, e47x515, e47x77, e47x78, e47x158, e47x516,
    e47x517, e47x159, e47x79, e47x80, e47x97, e47x118, e47x518, e47x519, e47x119, e47x520,
    e47x121, e47x124, e47x126])
 (.split (.leaf [e47x0])
 (.leaf [e47x34,e47x3,e47x447,e47x35,e47x36,e47x8,e47x279])
 (.leaf [e47x34, e47x3, e47x35, e47x8, e47x37, e47x38, e47x39, e47x40, e47x107, e47x42, e47x43,
   e47x45, e47x46, e47x47, e47x48, e47x49, e47x50, e47x52, e47x53, e47x54, e47x55, e47x56,
   e47x57, e47x58, e47x59, e47x60, e47x61, e47x62, e47x63, e47x64, e47x65, e47x66, e47x67,
   e47x68, e47x69, e47x71, e47x72, e47x73, e47x74, e47x75, e47x162, e47x76, e47x77, e47x78,
   e47x79, e47x80, e47x81, e47x82, e47x83, e47x84, e47x521, e47x85, e47x86, e47x87, e47x88,
   e47x89, e47x114, e47x90, e47x91, e47x522, e47x92, e47x93, e47x94, e47x95, e47x96, e47x116,
   e47x97, e47x226, e47x98, e47x229, e47x99, e47x121, e47x122, e47x124, e47x523, e47x125,
   e47x126, e47x100, e47x101, e47x105])
 (.leaf [e47x34, e47x3, e47x35, e47x8, e47x37, e47x38, e47x40, e47x107, e47x42, e47x43, e47x44,
   e47x108, e47x109, e47x45, e47x46, e47x47, e47x48, e47x49, e47x50, e47x51, e47x110, e47x111,
   e47x53, e47x54, e47x55, e47x56, e47x57, e47x59, e47x60, e47x154, e47x62, e47x63, e47x64,
   e47x65, e47x66, e47x67, e47x68, e47x69, e47x71, e47x72, e47x140, e47x74, e47x77, e47x78,
   e47x79, e47x80, e47x81, e47x82, e47x142, e47x86, e47x112, e47x87, e47x88, e47x89, e47x113,
   e47x114, e47x90, e47x92, e47x93, e47x115, e47x94, e47x96, e47x116, e47x117, e47x97, e47x118,
   e47x98, e47x119, e47x120, e47x121, e47x122, e47x123, e47x124, e47x125, e47x126, e47x101,
   e47x129]))
 (.split (.leaf [e47x34, e47x3, e47x35, e47x8, e47x524, e47x37, e47x135, e47x38, e47x107, e47x42,
   e47x43, e47x109, e47x157, e47x172, e47x47, e47x49, e47x50, e47x110, e47x53, e47x54, e47x55,
   e47x56, e47x57, e47x59, e47x154, e47x62, e47x63, e47x64, e47x65, e47x66, e47x68, e47x69,
   e47x70, e47x71, e47x140, e47x141, e47x155, e47x73, e47x74, e47x162, e47x76, e47x77, e47x78,
   e47x158, e47x159, e47x79, e47x80, e47x82, e47x184, e47x143, e47x185, e47x144, e47x521, e47x85,
   e47x112, e47x88, e47x89, e47x113, e47x90, e47x91, e47x92, e47x115, e47x96, e47x163, e47x97,
   e47x145, e47x118, e47x98, e47x119, e47x120, e47x301, e47x121, e47x122, e47x123, e47x124,
   e47x125, e47x303, e47x146, e47x147, e47x525, e47x190, e47x180])
 (.leaf [e47x34, e47x3, e47x148, e47x35, e47x8, e47x135, e47x38, e47x39, e47x107, e47x42,
   e47x149, e47x109, e47x45, e47x46, e47x47, e47x49, e47x50, e47x52, e47x53, e47x54, e47x55,
   e47x56, e47x57, e47x58, e47x59, e47x60, e47x61, e47x161, e47x63, e47x64, e47x65, e47x66,
   e47x67, e47x68, e47x69, e47x70, e47x71, e47x141, e47x155, e47x73, e47x74, e47x162, e47x76,
   e47x77, e47x78, e47x79, e47x80, e47x91, e47x92, e47x94, e47x96, e47x163, e47x97, e47x145,
   e47x151, e47x98, e47x99, e47x121, e47x164, e47x124, e47x125, e47x100])
 (.leaf [e47x34,e47x19,e47x3,e47x148])
 (.leaf [e47x34,e47x19,e47x3,e47x148]))
 (.leaf [e47x34, e47x3, e47x133, e47x8, e47x134, e47x37, e47x135, e47x42, e47x43, e47x109,
   e47x172, e47x47, e47x48, e47x153, e47x110, e47x111, e47x53, e47x54, e47x55, e47x56, e47x137,
   e47x59, e47x154, e47x62, e47x63, e47x65, e47x66, e47x69, e47x138, e47x139, e47x183, e47x526,
   e47x527, e47x528, e47x155, e47x74, e47x529, e47x530, e47x77, e47x179, e47x78, e47x158, e47x79,
   e47x80, e47x531, e47x82, e47x414, e47x184, e47x532, e47x200, e47x112, e47x186, e47x89,
   e47x533, e47x114, e47x187, e47x188, e47x534, e47x535, e47x260, e47x536, e47x201, e47x475,
   e47x202, e47x203, e47x537, e47x205, e47x538, e47x326, e47x301, e47x539, e47x124, e47x540,
   e47x177, e47x194, e47x541, e47x231, e47x525, e47x190, e47x191, e47x103, e47x542, e47x543,
   e47x544, e47x545, e47x546, e47x547, e47x548, e47x549, e47x550, e47x551, e47x552]))
 (.leaf [e47x1])
 (.leaf [e47x17])
 (.split (.leaf [e47x19, e47x148, e47x168, e47x24, e47x209, e47x243, e47x135, e47x152, e47x43,
   e47x109, e47x244, e47x192, e47x49, e47x153, e47x110, e47x211, e47x53, e47x54, e47x55, e47x56,
   e47x137, e47x58, e47x212, e47x59, e47x154, e47x65, e47x68, e47x69, e47x138, e47x139, e47x553,
   e47x215, e47x442, e47x245, e47x219, e47x222, e47x554, e47x223, e47x224, e47x225, e47x555,
   e47x556, e47x557, e47x248, e47x249, e47x250, e47x558, e47x559, e47x251, e47x252, e47x253,
   e47x254, e47x255, e47x256, e47x560, e47x561, e47x92, e47x93, e47x562, e47x563, e47x294,
   e47x280, e47x564, e47x226, e47x565, e47x160, e47x508, e47x227, e47x566, e47x228, e47x229,
   e47x261, e47x204, e47x567, e47x194, e47x568, e47x231, e47x569, e47x206, e47x278, e47x195,
   e47x570, e47x571, e47x281, e47x572, e47x573, e47x574, e47x575, e47x576, e47x577, e47x578,
   e47x579])
 (.split (.leaf [e47x34,e47x19,e47x3,e47x148])
 (.leaf [e47x34,e47x19,e47x3,e47x148])
 (.leaf [e47x34, e47x19, e47x148, e47x234, e47x24, e47x282, e47x152, e47x136, e47x284, e47x235,
   e47x43, e47x236, e47x172, e47x192, e47x265, e47x285, e47x153, e47x52, e47x53, e47x286, e47x55,
   e47x56, e47x137, e47x58, e47x287, e47x288, e47x270, e47x154, e47x63, e47x65, e47x66, e47x289,
   e47x68, e47x69, e47x271, e47x70, e47x71, e47x246, e47x249, e47x290, e47x250, e47x291, e47x251,
   e47x292, e47x253, e47x255, e47x256, e47x275, e47x293, e47x294, e47x163, e47x295, e47x296,
   e47x297, e47x298, e47x299, e47x300, e47x301, e47x302, e47x125, e47x303, e47x304])
 (.leaf [e47x19, e47x148, e47x234, e47x24, e47x209, e47x580, e47x135, e47x152, e47x136, e47x235,
   e47x43, e47x236, e47x172, e47x192, e47x49, e47x240, e47x153, e47x52, e47x53, e47x286, e47x55,
   e47x56, e47x137, e47x58, e47x212, e47x59, e47x154, e47x65, e47x66, e47x68, e47x69, e47x266,
   e47x70, e47x71, e47x237, e47x215, e47x245, e47x218, e47x581, e47x314, e47x337, e47x238,
   e47x222, e47x223, e47x320, e47x321, e47x246, e47x247, e47x249, e47x290, e47x250, e47x291,
   e47x251, e47x292, e47x252, e47x253, e47x255, e47x256, e47x274, e47x312, e47x257, e47x275,
   e47x92, e47x294, e47x323, e47x96, e47x163, e47x295, e47x296, e47x315, e47x325, e47x299,
   e47x300, e47x301, e47x327, e47x125, e47x303, e47x277, e47x306, e47x569, e47x206, e47x278]))
 (.split (.leaf [e47x19, e47x148, e47x234, e47x24, e47x209, e47x135, e47x152, e47x136, e47x283,
   e47x235, e47x317, e47x264, e47x318, e47x236, e47x172, e47x244, e47x192, e47x265, e47x285,
   e47x153, e47x52, e47x211, e47x53, e47x286, e47x55, e47x56, e47x137, e47x58, e47x212, e47x59,
   e47x270, e47x154, e47x65, e47x66, e47x289, e47x68, e47x69, e47x271, e47x70, e47x267, e47x245,
   e47x319, e47x272, e47x238, e47x273, e47x222, e47x223, e47x320, e47x225, e47x321, e47x247,
   e47x322, e47x249, e47x251, e47x253, e47x255, e47x256, e47x312, e47x257, e47x275, e47x294,
   e47x323, e47x324, e47x163, e47x295, e47x315, e47x325, e47x299, e47x326, e47x301, e47x302,
   e47x327, e47x328, e47x329, e47x303, e47x305, e47x262])
 (.leaf [e47x19, e47x148, e47x234, e47x24, e47x209, e47x135, e47x152, e47x136, e47x283, e47x284,
   e47x235, e47x236, e47x172, e47x244, e47x192, e47x265, e47x285, e47x52, e47x53, e47x286,
   e47x55, e47x56, e47x137, e47x58, e47x212, e47x288, e47x270, e47x154, e47x63, e47x65, e47x66,
   e47x289, e47x68, e47x69, e47x271, e47x70, e47x245, e47x319, e47x313, e47x581, e47x336,
   e47x272, e47x337, e47x238, e47x273, e47x223, e47x320, e47x225, e47x322, e47x249, e47x290,
   e47x291, e47x338, e47x251, e47x292, e47x253, e47x255, e47x256, e47x257, e47x275, e47x294,
   e47x276, e47x324, e47x163, e47x295, e47x201, e47x298, e47x205, e47x299, e47x300, e47x326,
   e47x301, e47x582, e47x302, e47x339, e47x329, e47x303, e47x304, e47x305, e47x307])
 (.leaf [e47x19,e47x148,e47x334,e47x234,e47x481,e47x24,e47x169])
 (.leaf [e47x16]))
 (.leaf [e47x19, e47x148, e47x234, e47x168, e47x24, e47x169, e47x209, e47x135, e47x136, e47x235,
   e47x43, e47x317, e47x264, e47x318, e47x236, e47x244, e47x192, e47x49, e47x240, e47x153,
   e47x52, e47x211, e47x53, e47x286, e47x55, e47x56, e47x137, e47x58, e47x212, e47x59, e47x154,
   e47x65, e47x266, e47x246, e47x247, e47x249, e47x583, e47x251, e47x252, e47x253, e47x255,
   e47x256, e47x274, e47x584, e47x585, e47x586, e47x312, e47x275, e47x294, e47x323, e47x587,
   e47x324, e47x163, e47x588])))
theorem okg47x1x0f3 : certify 47 ds47 8 true (0, 1, 3) (0, -1, 0) (1, 0, 1) g47x1x0f3 = true :=
  by decide +kernel
/-- Subdivision tree `g47x1x0f4` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f4 : Tree := (.split (.split (.leaf [e47x0])
 (.leaf [e47x0])
 (.leaf [e47x166, e47x167, e47x5, e47x6, e47x589, e47x340, e47x590, e47x341, e47x342, e47x170,
   e47x343, e47x344, e47x239, e47x345, e47x346, e47x171, e47x210, e47x347, e47x349, e47x50,
   e47x110, e47x351, e47x352, e47x456, e47x357, e47x358, e47x241, e47x359, e47x360, e47x173,
   e47x62, e47x361, e47x362, e47x364, e47x213, e47x591, e47x592, e47x369, e47x370, e47x593,
   e47x371, e47x594, e47x595, e47x596, e47x597, e47x598, e47x599, e47x600, e47x601, e47x602,
   e47x603, e47x194, e47x379, e47x104, e47x383])
 (.split (.leaf [e47x0])
 (.leaf [e47x0])
 (.leaf [e47x166,e47x167,e47x5,e47x6,e47x22,e47x23,e47x279])
 (.leaf [e47x166,e47x167,e47x5,e47x6,e47x279,e47x604,e47x340,e47x590,e47x341])))
 (.split (.leaf [e47x0])
 (.leaf [e47x0])
 (.split (.leaf [e47x166,e47x167,e47x4,e47x5,e47x6,e47x168,e47x8,e47x279])
 (.leaf [e47x166,e47x167,e47x4,e47x133,e47x35,e47x168,e47x8,e47x279])
 (.leaf [e47x166,e47x167,e47x5,e47x6,e47x168,e47x279,e47x340,e47x341])
 (.split (.leaf [e47x166,e47x167,e47x4,e47x133,e47x6,e47x168,e47x8,e47x279])
 (.leaf [e47x2,e47x166,e47x167,e47x4])
 (.leaf [e47x166,e47x167,e47x4,e47x133,e47x6,e47x168,e47x8,e47x279])
 (.leaf [e47x2, e47x166, e47x167, e47x133, e47x168, e47x8, e47x279, e47x135, e47x386, e47x343,
   e47x387, e47x43, e47x346, e47x171, e47x210, e47x347, e47x109, e47x388, e47x172, e47x47,
   e47x192, e47x49, e47x404, e47x153, e47x110, e47x111, e47x211, e47x53, e47x286, e47x55, e47x56,
   e47x57, e47x358, e47x241, e47x173, e47x392, e47x65, e47x174, e47x196, e47x69, e47x138,
   e47x395, e47x367, e47x139, e47x198, e47x199, e47x425, e47x406, e47x186, e47x89, e47x427,
   e47x605, e47x431, e47x203])))
 (.split (.leaf [e47x2,e47x166,e47x167,e47x4])
 (.leaf [e47x34,e47x166,e47x167,e47x133,e47x35,e47x168,e47x8,e47x169])
 (.leaf [e47x2,e47x166,e47x167,e47x133,e47x35,e47x168,e47x8,e47x279])
 (.leaf [e47x2,e47x166,e47x167,e47x133,e47x168,e47x8,e47x279,e47x37])))
 (.split (.leaf [e47x166, e47x167, e47x606, e47x22, e47x23, e47x607, e47x340, e47x341, e47x342,
   e47x170, e47x343, e47x344, e47x239, e47x345, e47x346, e47x171, e47x210, e47x347, e47x236,
   e47x348, e47x351, e47x352, e47x608, e47x490, e47x357, e47x212, e47x241, e47x359, e47x360,
   e47x173, e47x392, e47x361, e47x363, e47x365, e47x199, e47x609, e47x610, e47x611, e47x373,
   e47x612, e47x374, e47x375, e47x613, e47x614, e47x615, e47x616, e47x617, e47x618, e47x619,
   e47x620, e47x621, e47x378, e47x231, e47x422, e47x308])
 (.split (.leaf [e47x166,e47x167,e47x5,e47x6,e47x22,e47x23,e47x279])
 (.leaf [e47x166,e47x167,e47x22,e47x23,e47x279,e47x607,e47x340,e47x622,e47x341])
 (.leaf [e47x16])
 (.leaf [e47x16]))
 (.leaf [e47x16])
 (.leaf [e47x16]))
 (.split (.split (.leaf [e47x166,e47x167,e47x133,e47x22,e47x23,e47x279,e47x340,e47x341])
 (.split (.leaf [e47x18,e47x166,e47x167,e47x133,e47x22,e47x168,e47x24,e47x279])
 (.leaf [e47x166, e47x167, e47x20, e47x133, e47x168, e47x24, e47x279, e47x135, e47x386, e47x344,
   e47x387, e47x43, e47x346, e47x171, e47x210, e47x347, e47x109, e47x388, e47x172, e47x47,
   e47x192, e47x49, e47x404, e47x153, e47x110, e47x111, e47x211, e47x53, e47x286, e47x55, e47x56,
   e47x57, e47x358, e47x241, e47x173, e47x392, e47x65, e47x174, e47x196, e47x69, e47x138,
   e47x395, e47x367, e47x139, e47x213, e47x214, e47x399, e47x405, e47x223, e47x224, e47x428,
   e47x187, e47x228, e47x623])
 (.leaf [e47x18,e47x166,e47x167,e47x133,e47x22,e47x168,e47x24,e47x279])
 (.leaf [e47x18,e47x166,e47x167,e47x20]))
 (.leaf [e47x18,e47x166,e47x167,e47x133,e47x22,e47x23,e47x24,e47x279])
 (.leaf [e47x18,e47x166,e47x167,e47x133,e47x234,e47x168,e47x24,e47x279]))
 (.split (.leaf [e47x166,e47x167,e47x20,e47x133,e47x234,e47x168,e47x24,e47x279])
 (.leaf [e47x166,e47x167,e47x20,e47x133,e47x168,e47x24,e47x279,e47x209])
 (.leaf [e47x18,e47x166,e47x167,e47x20])
 (.leaf [e47x166,e47x167,e47x148,e47x133,e47x234,e47x168,e47x24,e47x279]))
 (.leaf [e47x16])
 (.leaf [e47x16])))
theorem okg47x1x0f4 : certify 47 ds47 8 true (0, 1, 3) (0, 0, 1) (1, 1, 0) g47x1x0f4 = true := by
  decide +kernel
/-- Subdivision tree `g47x1x0f5` for the panelg47x1x0 case. -/
noncomputable def g47x1x0f5 : Tree := (.split (.leaf [e47x1])
 (.split (.leaf [e47x1])
 (.leaf [e47x1])
 (.leaf [e47x1])
 (.leaf [e47x1]))
 (.leaf [e47x17])
 (.split (.leaf [e47x17])
 (.leaf [e47x1])
 (.leaf [e47x17])
 (.leaf [e47x17])))
theorem okg47x1x0f5 : certify 47 ds47 8 true (0, 1, 3) (0, 0, -1) (1, 1, 0) g47x1x0f5 = true :=
  by decide +kernel
end Sun273568.Panels
