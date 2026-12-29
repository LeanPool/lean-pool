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


/-- Subdivision tree `q19x0f5` for the tripleq19x0face5 case. -/
noncomputable def q19x0f5 : Tree :=
  (.split [] (.split [o19x156, o19x359, o19x125, o19x210, o19x206, o19x128, o19x93, o19x212,
    o19x73, o19x199, o19x387, o19x554, o19x716, o19x81, o19x717, o19x221, o19x222, o19x190,
    o19x718, o19x211, o19x719, o19x161, o19x720, o19x586, o19x54, o19x224, o19x721, o19x152,
    o19x142, o19x468, o19x722, o19x145, o19x226] (.split [o19x432, o19x215, o19x107, o19x29,
    o19x216, o19x31, o19x112, o19x184, o19x459, o19x9, o19x219, o19x186, o19x454, o19x189,
    o19x223, o19x430, o19x123, o19x723, o19x724, o19x139, o19x225, o19x62, o19x725, o19x726,
    o19x213] (.leaf [o19x25])
 (.split [o19x1,o19x181,o19x28,o19x71,o19x117] (.leaf [o19x456])
 (.leaf [o19x121,o19x197])
 (.leaf [o19x456])
 (.leaf [o19x121,o19x197]))
 (.split [o19x381,o19x230,o19x117,o19x456,o19x464] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25]))
 (.split [o19x69,o19x28,o19x71,o19x136,o19x456,o19x64,o19x120] (.leaf [o19x181,o19x117])
 (.leaf [o19x181,o19x127,o19x121])
 (.leaf [o19x127])
 (.leaf [o19x127])))
 (.split [o19x69, o19x326, o19x121, o19x28, o19x107, o19x29, o19x71, o19x31, o19x217, o19x9,
   o19x202, o19x118, o19x208, o19x114, o19x136, o19x483, o19x123, o19x139, o19x225] (.split
   [o19x181, o19x197, o19x196] (.leaf [o19x216, o19x205])
 (.leaf [])
 (.leaf [o19x127,o19x213])
 (.leaf [o19x127]))
 (.split [o19x127,o19x197,o19x147,o19x56,o19x65,o19x196] (.leaf [o19x181])
 (.leaf [o19x67])
 (.leaf [o19x404,o19x725])
 (.leaf [o19x404]))
 (.split [o19x127,o19x216,o19x404,o19x64,o19x213] (.leaf [o19x432,o19x215,o19x197,o19x12])
 (.leaf [o19x197,o19x147,o19x12,o19x196])
 (.leaf [o19x432,o19x215,o19x270,o19x436])
 (.leaf [o19x432,o19x197,o19x727]))
 (.split [o19x127,o19x197,o19x147,o19x404,o19x270,o19x56] (.leaf [o19x65,o19x213,o19x196])
 (.leaf [o19x27,o19x271,o19x65])
 (.leaf [o19x426])
 (.leaf [o19x426,o19x65])))
 (.split [o19x127, o19x432, o19x360, o19x215, o19x230, o19x29, o19x216, o19x31, o19x184, o19x459,
   o19x404, o19x728, o19x454, o19x456, o19x430, o19x723, o19x429, o19x729, o19x64, o19x213,
   o19x120] (.split [o19x381, o19x107, o19x730, o19x123, o19x725] (.leaf [o19x423])
 (.leaf [o19x423])
 (.leaf [o19x461])
 (.leaf []))
 (.split [o19x107,o19x112,o19x730,o19x123,o19x225,o19x62,o19x725] (.leaf [o19x381,o19x136])
 (.leaf [o19x69,o19x71,o19x136])
 (.leaf [o19x381,o19x442])
 (.leaf [o19x442,o19x71]))
 (.split [o19x381,o19x442,o19x245,o19x10,o19x731,o19x732] (.leaf [])
 (.leaf [])
 (.leaf [o19x485])
 (.leaf [o19x485]))
 (.split [o19x442,o19x402,o19x731,o19x730,o19x225,o19x702] (.leaf [o19x381,o19x107])
 (.leaf [o19x107,o19x264,o19x312,o19x62])
 (.leaf [o19x381,o19x312,o19x10])
 (.leaf [o19x381,o19x312,o19x35])))
 (.split [o19x127, o19x326, o19x230, o19x29, o19x459, o19x404, o19x270, o19x208, o19x728,
   o19x439, o19x723, o19x733, o19x64, o19x734, o19x213] (.split [o19x432, o19x121, o19x107,
   o19x71, o19x216, o19x112, o19x727, o19x9, o19x436, o19x136, o19x139, o19x225, o19x61, o19x62,
   o19x296] (.leaf [o19x215, o19x456, o19x123])
 (.leaf [o19x442])
 (.leaf [o19x215,o19x442])
 (.leaf [o19x442,o19x596]))
 (.split [o19x121, o19x442, o19x107, o19x71, o19x31, o19x217, o19x112, o19x154, o19x9, o19x202,
   o19x136, o19x447, o19x139, o19x61, o19x62, o19x735] (.leaf [o19x197, o19x727, o19x483,
   o19x225])
 (.leaf [o19x197,o19x550])
 (.leaf [o19x216,o19x727,o19x596,o19x436])
 (.leaf [o19x306,o19x727]))
 (.split [o19x432, o19x121, o19x215, o19x442, o19x264, o19x327, o19x184, o19x312, o19x596,
   o19x730, o19x736, o19x429] (.leaf [o19x107, o19x139, o19x62])
 (.leaf [o19x381,o19x107])
 (.leaf [o19x381])
 (.leaf [o19x381]))
 (.split [o19x381, o19x442, o19x306, o19x264, o19x71, o19x327, o19x129, o19x312, o19x727,
   o19x580] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o19x127, o19x27, o19x91, o19x326, o19x121, o19x230, o19x29, o19x71, o19x93, o19x129,
   o19x154, o19x134, o19x35, o19x36, o19x136, o19x44, o19x137, o19x737, o19x138, o19x379,
   o19x738, o19x109, o19x155, o19x447, o19x139, o19x140, o19x152, o19x343, o19x177, o19x144,
   o19x468, o19x580, o19x64, o19x226] (.split [o19x156, o19x125, o19x73, o19x30, o19x31, o19x75,
   o19x112, o19x9, o19x33, o19x97, o19x40, o19x739, o19x161, o19x20, o19x56, o19x88, o19x157,
   o19x141, o19x142, o19x61, o19x62, o19x65, o19x160, o19x145] (.split [o19x359, o19x68, o19x90,
   o19x69, o19x107, o19x77, o19x147] (.leaf [o19x210, o19x206])
 (.leaf [o19x78,o19x105])
 (.leaf [o19x210,o19x206,o19x404,o19x717])
 (.leaf [o19x78,o19x717,o19x105]))
 (.split [o19x68, o19x90, o19x107, o19x78, o19x131, o19x132, o19x271, o19x39, o19x105] (.leaf
   [o19x69, o19x77, o19x133, o19x147])
 (.leaf [o19x306,o19x77,o19x133,o19x147,o19x270])
 (.leaf [o19x306,o19x133,o19x270])
 (.leaf [o19x306,o19x133,o19x270,o19x57]))
 (.split [o19x359, o19x90, o19x210, o19x107, o19x404, o19x717, o19x586] (.leaf [o19x69, o19x206,
   o19x212, o19x147, o19x123])
 (.leaf [o19x68,o19x78,o19x131])
 (.leaf [o19x206,o19x212,o19x114,o19x550])
 (.leaf [o19x212,o19x78,o19x131]))
 (.split [o19x68, o19x90, o19x306, o19x78, o19x131, o19x132, o19x270, o19x271, o19x39, o19x105]
   (.leaf [o19x107, o19x404, o19x407, o19x717])
 (.leaf [o19x150])
 (.leaf [o19x210,o19x153,o19x107,o19x404,o19x717])
 (.leaf [o19x150])))
 (.split [o19x68, o19x90, o19x26, o19x306, o19x31, o19x74, o19x32, o19x95, o19x75, o19x78,
   o19x130, o19x131, o19x132, o19x9, o19x96, o19x33, o19x97, o19x135, o19x34, o19x271, o19x38,
   o19x39, o19x40, o19x43, o19x45, o19x47, o19x49, o19x619, o19x88, o19x157, o19x141, o19x142,
   o19x105, o19x145] (.split [o19x156, o19x150, o19x81] (.leaf [o19x125])
 (.leaf [])
 (.leaf [o19x125])
 (.leaf []))
 (.split [o19x150,o19x151,o19x92,o19x81,o19x148] (.leaf [o19x108])
 (.leaf [o19x69,o19x108])
 (.leaf [])
 (.leaf [o19x69,o19x108]))
 (.split [o19x156,o19x150,o19x81] (.leaf [o19x125])
 (.leaf [])
 (.leaf [o19x125])
 (.leaf [o19x158]))
 (.split [o19x150,o19x172,o19x92,o19x439] (.leaf [o19x81])
 (.leaf [o19x158])
 (.leaf [o19x158,o19x180])
 (.leaf [o19x158,o19x180])))
 (.split [o19x156, o19x359, o19x125, o19x306, o19x621, o19x75, o19x404, o19x270, o19x407,
   o19x271, o19x740, o19x550, o19x157, o19x741, o19x160, o19x145] (.split [o19x210, o19x442,
   o19x212, o19x31, o19x112, o19x9, o19x717, o19x88, o19x141, o19x61] (.leaf [o19x90, o19x206,
   o19x107, o19x97, o19x439, o19x65])
 (.leaf [o19x153,o19x107,o19x78,o19x97,o19x65])
 (.leaf [o19x206,o19x107,o19x573,o19x439])
 (.leaf [o19x153,o19x78,o19x97]))
 (.split [o19x90, o19x153, o19x31, o19x112, o19x78, o19x362, o19x132, o19x9, o19x96, o19x97,
   o19x88, o19x141, o19x105] (.leaf [])
 (.leaf [o19x150])
 (.leaf [o19x150])
 (.leaf [o19x150]))
 (.split [o19x381,o19x172,o19x312,o19x439] (.leaf [o19x31])
 (.leaf [o19x158])
 (.leaf [o19x264,o19x327])
 (.leaf [o19x158]))
 (.leaf [o19x158,o19x381]))
 (.split [o19x158, o19x150, o19x26, o19x151, o19x153, o19x306, o19x75, o19x590, o19x270, o19x591,
   o19x271, o19x148, o19x180, o19x141] (.split [o19x742, o19x45, o19x743] (.leaf [o19x156])
 (.leaf [o19x81])
 (.leaf [o19x156])
 (.leaf []))
 (.split [o19x507,o19x45] (.leaf [])
 (.leaf [o19x435,o19x396])
 (.leaf [o19x742])
 (.leaf [o19x435,o19x396]))
 (.split [o19x742,o19x593] (.leaf [o19x156])
 (.leaf [o19x45])
 (.leaf [o19x156])
 (.leaf [o19x309,o19x104]))
 (.split [o19x507,o19x435,o19x45] (.leaf [])
 (.leaf [o19x396])
 (.leaf [o19x396])
 (.leaf [o19x396]))))
 (.split [o19x381, o19x357, o19x428, o19x229, o19x127, o19x360, o19x327, o19x416, o19x312,
   o19x218, o19x744, o19x314, o19x166, o19x596, o19x728, o19x436, o19x739, o19x485, o19x367,
   o19x369, o19x439, o19x280, o19x138, o19x745, o19x379, o19x564, o19x733, o19x429, o19x746,
   o19x438, o19x414, o19x422, o19x747] (.split [o19x359, o19x432, o19x128, o19x215, o19x442,
   o19x264, o19x401, o19x434, o19x267, o19x185, o19x452, o19x717, o19x460, o19x273, o19x748,
   o19x211, o19x430, o19x352, o19x749, o19x462, o19x213] (.split [o19x156, o19x230, o19x245,
   o19x10, o19x731, o19x732] (.leaf [o19x468])
 (.leaf [o19x468])
 (.leaf [])
 (.leaf []))
 (.split [o19x230,o19x183,o19x732,o19x648,o19x437,o19x750] (.leaf [o19x156,o19x73,o19x245])
 (.leaf [o19x156,o19x73,o19x270])
 (.leaf [o19x156,o19x340])
 (.leaf [o19x340,o19x29,o19x73,o19x278]))
 (.split [o19x156,o19x340,o19x751,o19x750,o19x356] (.leaf [o19x467])
 (.leaf [])
 (.leaf [o19x204])
 (.leaf [o19x204]))
 (.split [o19x340,o19x345,o19x751,o19x278,o19x437,o19x750,o19x356] (.leaf [o19x156,o19x230])
 (.leaf [o19x230,o19x306])
 (.leaf [o19x156,o19x373])
 (.leaf [o19x304,o19x306,o19x373])))
 (.split [o19x359, o19x91, o19x442, o19x264, o19x185, o19x452, o19x35, o19x426, o19x717, o19x273,
   o19x718, o19x752, o19x430, o19x749, o19x226] (.split [o19x432, o19x172, o19x215, o19x230,
   o19x29, o19x93, o19x73, o19x401, o19x554, o19x211, o19x737, o19x750] (.leaf [o19x156])
 (.leaf [o19x156])
 (.leaf [o19x340,o19x278,o19x371])
 (.leaf [o19x156,o19x340]))
 (.split [o19x156,o19x230,o19x306,o19x29,o19x71,o19x93,o19x753,o19x73,o19x362,o19x548] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o19x172, o19x215, o19x340, o19x306, o19x753, o19x345, o19x434, o19x246, o19x221,
   o19x42, o19x276, o19x278, o19x371, o19x437, o19x373] (.leaf [o19x432, o19x230])
 (.leaf [o19x230,o19x554])
 (.leaf [o19x432,o19x462,o19x356])
 (.leaf [o19x230]))
 (.split [o19x172, o19x340, o19x230, o19x306, o19x433, o19x345, o19x267, o19x246, o19x98,
   o19x421, o19x276, o19x278, o19x754, o19x371, o19x234, o19x373] (.leaf [o19x753, o19x434,
   o19x554, o19x221])
 (.leaf [o19x71,o19x753])
 (.leaf [o19x753,o19x417,o19x437,o19x474])
 (.leaf [o19x417,o19x577])))
 (.split [o19x432, o19x215, o19x340, o19x264, o19x401, o19x345, o19x434, o19x267, o19x435,
   o19x246, o19x452, o19x405, o19x460, o19x755, o19x748, o19x751, o19x278, o19x430, o19x437,
   o19x738, o19x749, o19x413, o19x703, o19x213, o19x356] (.split [o19x156, o19x442, o19x350,
   o19x273, o19x352] (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.split [o19x304,o19x263,o19x306,o19x273,o19x352,o19x462,o19x373] (.leaf [o19x359])
 (.leaf [o19x359])
 (.leaf [o19x400,o19x350])
 (.leaf [o19x359,o19x400,o19x172]))
 (.leaf [o19x262])
 (.split [o19x238,o19x400,o19x263,o19x306,o19x350] (.leaf [o19x462])
 (.leaf [o19x172,o19x417])
 (.leaf [o19x462])
 (.leaf [o19x172,o19x417])))
 (.split [o19x304, o19x172, o19x91, o19x340, o19x263, o19x306, o19x264, o19x433, o19x267,
   o19x246, o19x351, o19x421, o19x426, o19x347, o19x371, o19x437, o19x474, o19x373, o19x356]
   (.split [o19x359, o19x434, o19x185, o19x273, o19x430] (.leaf [o19x432, o19x215, o19x35,
   o19x221])
 (.leaf [o19x215,o19x753,o19x417])
 (.leaf [o19x432,o19x215,o19x417,o19x260])
 (.leaf [o19x417,o19x375,o19x408,o19x260]))
 (.split [o19x359,o19x417,o19x185,o19x375,o19x35,o19x273] (.leaf [o19x208])
 (.leaf [o19x208,o19x274])
 (.leaf [o19x274,o19x430,o19x408])
 (.leaf [o19x153,o19x36,o19x274]))
 (.split [o19x400,o19x417,o19x408] (.leaf [o19x359,o19x430])
 (.leaf [o19x359])
 (.leaf [o19x434,o19x424])
 (.leaf []))
 (.split [o19x359,o19x417,o19x375,o19x273,o19x274,o19x408] (.leaf [o19x185,o19x751])
 (.leaf [o19x185])
 (.leaf [o19x400])
 (.leaf [o19x302]))))
 (.split [o19x359, o19x172, o19x91, o19x326, o19x153, o19x442, o19x306, o19x264, o19x327,
   o19x362, o19x165, o19x98, o19x270, o19x271, o19x548, o19x273, o19x485, o19x368, o19x439,
   o19x370, o19x371, o19x379, o19x380, o19x234, o19x109, o19x180, o19x724, o19x224, o19x152,
   o19x736, o19x343, o19x373, o19x301, o19x374] (.split [o19x381, o19x357, o19x127, o19x71,
   o19x309, o19x519, o19x185, o19x35, o19x36, o19x188, o19x756, o19x383, o19x369, o19x577,
   o19x382, o19x757] (.split [o19x156, o19x121, o19x73, o19x226] (.leaf [o19x29, o19x93])
 (.leaf [o19x158])
 (.leaf [o19x267])
 (.leaf [o19x150]))
 (.leaf [o19x158,o19x156])
 (.split [o19x428, o19x230, o19x345, o19x218, o19x267, o19x246, o19x728, o19x276, o19x318,
   o19x372] (.leaf [o19x229, o19x340, o19x530, o19x226])
 (.leaf [o19x27,o19x307,o19x331])
 (.leaf [o19x229,o19x325,o19x340,o19x331,o19x274,o19x226])
 (.leaf [o19x27,o19x340,o19x307,o19x331,o19x274]))
 (.split [o19x325, o19x27, o19x307, o19x129, o19x345, o19x267, o19x132, o19x246, o19x331, o19x96,
   o19x333, o19x318, o19x372] (.leaf [o19x158])
 (.leaf [o19x158])
 (.leaf [])
 (.leaf [o19x158])))
 (.split [o19x158, o19x150, o19x26, o19x151, o19x27, o19x71, o19x309, o19x565, o19x35, o19x566,
   o19x36, o19x372, o19x378, o19x177] (.split [o19x758, o19x48, o19x759] (.leaf [o19x381])
 (.leaf [o19x75,o19x334])
 (.leaf [o19x381])
 (.leaf [o19x334]))
 (.split [o19x506,o19x219,o19x334] (.leaf [o19x175])
 (.leaf [o19x45])
 (.leaf [])
 (.leaf [o19x175]))
 (.split [o19x758,o19x334,o19x760] (.leaf [o19x381])
 (.leaf [])
 (.leaf [o19x381])
 (.leaf [o19x314]))
 (.split [o19x506,o19x334] (.leaf [o19x758])
 (.leaf [o19x219,o19x175])
 (.leaf [])
 (.leaf [o19x219,o19x175])))
 (.split [o19x381, o19x357, o19x309, o19x345, o19x312, o19x266, o19x267, o19x246, o19x269,
   o19x331, o19x274, o19x276, o19x367, o19x278, o19x383, o19x369, o19x318, o19x251, o19x281,
   o19x382, o19x372, o19x299, o19x722, o19x422] (.split [o19x428, o19x127, o19x325, o19x340,
   o19x185, o19x728, o19x564] (.leaf [o19x229, o19x218, o19x347, o19x577])
 (.leaf [o19x307,o19x218,o19x365])
 (.leaf [o19x304,o19x229,o19x308,o19x375,o19x356])
 (.leaf [o19x305,o19x307,o19x365]))
 (.split [o19x305, o19x325, o19x71, o19x307, o19x96, o19x365, o19x35, o19x36, o19x333, o19x300]
   (.leaf [o19x428, o19x27, o19x340, o19x185, o19x728])
 (.leaf [o19x158])
 (.leaf [o19x340,o19x185,o19x188,o19x728])
 (.leaf [o19x158]))
 (.split [o19x304, o19x305, o19x127, o19x325, o19x340, o19x308, o19x375] (.leaf [o19x428,
   o19x229, o19x185, o19x728])
 (.leaf [o19x307,o19x728,o19x333])
 (.leaf [o19x428,o19x229])
 (.leaf [o19x307,o19x333]))
 (.split [o19x305, o19x325, o19x340, o19x307, o19x96, o19x365, o19x36, o19x333, o19x300] (.leaf
   [o19x71, o19x364, o19x35])
 (.leaf [o19x71,o19x364,o19x35,o19x282])
 (.leaf [o19x304,o19x308,o19x364,o19x375])
 (.leaf [o19x71,o19x308,o19x364,o19x375,o19x35])))
 (.split [o19x151, o19x305, o19x325, o19x71, o19x307, o19x361, o19x309, o19x265, o19x311,
   o19x329, o19x267, o19x363, o19x268, o19x132, o19x246, o19x269, o19x331, o19x96, o19x365,
   o19x36, o19x367, o19x333, o19x369, o19x334, o19x318, o19x522, o19x382, o19x372, o19x286,
   o19x287, o19x289, o19x294, o19x297, o19x299, o19x300] (.split [o19x158, o19x381, o19x314]
   (.leaf [o19x357])
 (.leaf [o19x150])
 (.leaf [o19x357])
 (.leaf []))
 (.split [o19x158,o19x121,o19x328,o19x226] (.leaf [o19x150,o19x177])
 (.leaf [o19x150,o19x177])
 (.leaf [o19x314])
 (.leaf [o19x150]))
 (.split [o19x158,o19x381,o19x314] (.leaf [o19x357])
 (.leaf [])
 (.leaf [o19x357])
 (.leaf []))
 (.split [o19x158,o19x26,o19x328,o19x314,o19x282] (.leaf [])
 (.leaf [o19x304,o19x341])
 (.leaf [o19x341])
 (.leaf [o19x304,o19x341])))))
theorem okq19x0f5 : (covered 19 dirs19 (0, 1, 3) (0, 0, -1) (1, 1, 0) q19x0f5 |||
  (sunMask% [
      "1001028z32/1z14/208z14/2z25/20008z19/8z44/402z13/4z39/1z20/2z80/1z89/1001z35/2",
      "z14/4400001z261/8000004820004z57/8z319/4z87/2040000000001z130/11z15/2z53/12300",
      "80c00240000000002108190980300c06060031804z48/1000001z18/3100001z16/6c000000050",
      "0800000004000200c0280001z18/804z26/4z17/819z17/1z11/10000000002982428z14/10200",
      "018000000104z16/11z35/2z51/400008z142/20cz15/20180000300000060000004z25/4z52/2",
      "020080002z346/4z73/80040808z144/2z137/1z10/10a0000002z25/1z471/2z23/az14/8z147",
      "/2000000004z35/40a00004z89/8z51/1z69/1008z16/2z27/102z22/4z105/1z13/8z18/44000",
      "00001000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
