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
noncomputable def q17x0f3 : Tree :=
  (.split [] (.split [o17x172, o17x301, o17x324, o17x457, o17x31, o17x187, o17x100, o17x33,
    o17x458, o17x356, o17x370, o17x459, o17x460, o17x461, o17x76, o17x361, o17x332, o17x462,
    o17x463, o17x464, o17x465, o17x466, o17x467, o17x468, o17x469, o17x386, o17x470] (.split
    [o17x2, o17x191, o17x68, o17x96, o17x98, o17x264, o17x471, o17x196, o17x472, o17x473,
    o17x474, o17x13, o17x475, o17x476, o17x477, o17x50, o17x188, o17x110, o17x478] (.leaf
    [o17x29])
 (.leaf [o17x29])
 (.split [o17x479,o17x327,o17x480,o17x355,o17x102,o17x179,o17x338] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x330])
 (.leaf [o17x481,o17x330,o17x482]))
 (.split [o17x479,o17x327,o17x6,o17x480,o17x355,o17x482] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29])))
 (.split [o17x2, o17x191, o17x68, o17x96, o17x152, o17x98, o17x264, o17x167, o17x355, o17x483,
   o17x474, o17x102, o17x78, o17x484, o17x50, o17x188, o17x110, o17x485, o17x486] (.leaf
   [o17x29])
 (.split [o17x32,o17x104,o17x79,o17x15,o17x49,o17x55] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x173,o17x487])
 (.leaf [o17x13]))
 (.split [o17x357,o17x487,o17x368] (.leaf [o17x15,o17x189])
 (.leaf [o17x159,o17x133,o17x15,o17x49])
 (.leaf [o17x159,o17x133,o17x488])
 (.leaf [o17x159,o17x330,o17x488]))
 (.split [o17x471,o17x357,o17x473,o17x13,o17x476,o17x189] (.leaf [o17x327,o17x6,o17x472])
 (.leaf [o17x6,o17x472])
 (.leaf [o17x327,o17x330])
 (.leaf [o17x327,o17x330,o17x320])))
 (.split [o17x68, o17x152, o17x98, o17x327, o17x264, o17x330, o17x167, o17x355, o17x357, o17x489,
   o17x484, o17x107, o17x488, o17x188, o17x490, o17x179, o17x491, o17x485] (.split [o17x2,
   o17x191, o17x38, o17x309, o17x50, o17x320] (.leaf [o17x473, o17x110])
 (.leaf [o17x159,o17x110])
 (.leaf [o17x159,o17x266])
 (.leaf [o17x159,o17x266]))
 (.split [o17x159,o17x2,o17x191,o17x38,o17x309,o17x110] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x159,o17x262,o17x309,o17x492,o17x493,o17x287] (.leaf [o17x2,o17x266])
 (.leaf [o17x30,o17x39])
 (.leaf [o17x30,o17x387])
 (.leaf [o17x30,o17x387]))
 (.split [o17x159,o17x191,o17x266,o17x99,o17x494,o17x495,o17x320] (.leaf [o17x2])
 (.leaf [o17x2])
 (.leaf [o17x2])
 (.leaf [o17x2])))
 (.split [o17x2, o17x479, o17x98, o17x327, o17x264, o17x481, o17x99, o17x329, o17x330, o17x472,
   o17x355, o17x357, o17x38, o17x13, o17x475, o17x484, o17x390, o17x496, o17x50, o17x497,
   o17x284, o17x320, o17x491] (.split [o17x191, o17x339, o17x473, o17x482, o17x110] (.leaf
   [o17x34, o17x498])
 (.leaf [o17x68,o17x34])
 (.leaf [o17x499])
 (.leaf [o17x499]))
 (.split [o17x191,o17x68,o17x473] (.leaf [o17x339,o17x482,o17x110])
 (.leaf [o17x309,o17x179])
 (.leaf [o17x482,o17x179])
 (.leaf [o17x339,o17x482,o17x110]))
 (.split [o17x113,o17x339,o17x499,o17x482] (.leaf [o17x473])
 (.leaf [o17x159])
 (.leaf [o17x159])
 (.leaf [o17x159]))
 (.split [o17x113,o17x339,o17x499,o17x482,o17x500] (.leaf [o17x473,o17x501,o17x110,o17x502])
 (.leaf [o17x473,o17x110])
 (.leaf [o17x387,o17x501,o17x503,o17x374])
 (.leaf [o17x387,o17x501,o17x503,o17x110]))))
 (.split [o17x67, o17x94, o17x152, o17x504, o17x114, o17x133, o17x505, o17x100, o17x506, o17x137,
   o17x138, o17x155, o17x140, o17x309, o17x507, o17x363, o17x158, o17x508, o17x48, o17x107,
   o17x492, o17x206, o17x509, o17x165, o17x510, o17x108, o17x511, o17x147, o17x149, o17x150,
   o17x368, o17x386] (.split [o17x172, o17x68, o17x96, o17x457, o17x99, o17x33, o17x192, o17x355,
   o17x483, o17x134, o17x460, o17x38, o17x77, o17x142, o17x39, o17x78, o17x50, o17x51, o17x90,
   o17x110, o17x115, o17x63, o17x160] (.split [o17x2, o17x191, o17x262, o17x301, o17x32, o17x173,
   o17x332, o17x15, o17x49, o17x55, o17x188, o17x189] (.leaf [o17x30, o17x264, o17x475])
 (.leaf [o17x30,o17x101])
 (.leaf [o17x159,o17x30])
 (.leaf [o17x159,o17x264,o17x487]))
 (.split [o17x159,o17x30,o17x262,o17x32,o17x489,o17x143] (.leaf [o17x188])
 (.leaf [o17x91])
 (.leaf [o17x264])
 (.leaf [o17x264]))
 (.leaf [o17x159,o17x30,o17x262,o17x264,o17x489,o17x143,o17x512])
 (.split [o17x159,o17x2,o17x262,o17x264,o17x357,o17x489,o17x332,o17x512,o17x188] (.leaf [o17x49])
 (.leaf [o17x30])
 (.leaf [o17x136])
 (.leaf [o17x136])))
 (.split [o17x159, o17x30, o17x68, o17x262, o17x96, o17x131, o17x98, o17x161, o17x162, o17x513,
   o17x132, o17x33, o17x192, o17x135, o17x163, o17x38, o17x139, o17x141, o17x39, o17x143, o17x42,
   o17x49, o17x512, o17x90, o17x57] (.split [o17x91] (.leaf [o17x172])
 (.leaf [o17x55])
 (.leaf [o17x164])
 (.leaf [o17x172]))
 (.split [o17x164,o17x91] (.leaf [])
 (.leaf [o17x166])
 (.leaf [o17x172])
 (.leaf []))
 (.split [o17x172] (.leaf [o17x514])
 (.leaf [o17x91])
 (.leaf [o17x514])
 (.leaf [o17x514]))
 (.leaf [o17x172,o17x514]))
 (.split [o17x172, o17x159, o17x30, o17x262, o17x131, o17x161, o17x514, o17x34, o17x139, o17x141,
   o17x78, o17x390, o17x512, o17x51, o17x164, o17x515, o17x516] (.leaf [o17x68, o17x143,
   o17x110])
 (.leaf [o17x166,o17x38,o17x143,o17x49,o17x110])
 (.split [o17x97,o17x493] (.leaf [o17x68])
 (.leaf [o17x49,o17x517])
 (.leaf [o17x265])
 (.leaf [o17x68]))
 (.leaf [o17x68,o17x493,o17x488]))
 (.split [o17x172, o17x159, o17x68, o17x262, o17x369, o17x264, o17x136, o17x460, o17x357,
   o17x489, o17x76, o17x78, o17x464, o17x512, o17x51, o17x488, o17x188, o17x490, o17x110] (.split
   [o17x33, o17x39, o17x332, o17x466] (.leaf [o17x2])
 (.leaf [o17x2,o17x30])
 (.leaf [o17x161])
 (.leaf [o17x30]))
 (.split [o17x30,o17x161] (.leaf [o17x39,o17x143])
 (.leaf [o17x39,o17x143])
 (.leaf [o17x164])
 (.leaf [o17x39]))
 (.split [o17x30,o17x161] (.leaf [o17x327,o17x186])
 (.leaf [o17x471,o17x164])
 (.leaf [o17x327,o17x164])
 (.leaf [o17x327,o17x186]))
 (.split [o17x30,o17x327,o17x161] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))))
 (.split [o17x301, o17x324, o17x369, o17x161, o17x514, o17x513, o17x330, o17x471, o17x192,
   o17x356, o17x370, o17x357, o17x361, o17x78, o17x144, o17x363, o17x171, o17x364, o17x183,
   o17x518, o17x399, o17x508, o17x376, o17x348, o17x493, o17x509, o17x285, o17x337, o17x490,
   o17x149, o17x491, o17x374] (.split [o17x172, o17x159, o17x30, o17x300, o17x152, o17x31,
   o17x519, o17x358, o17x520, o17x137, o17x307, o17x309, o17x462, o17x390, o17x492, o17x336,
   o17x521, o17x522, o17x287] (.split [o17x262, o17x114, o17x98] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x262,o17x114] (.leaf [o17x98,o17x164])
 (.leaf [o17x98,o17x164])
 (.leaf [o17x505,o17x164])
 (.leaf [o17x98,o17x164]))
 (.split [o17x262,o17x114] (.leaf [o17x271])
 (.leaf [o17x186])
 (.leaf [o17x271,o17x362])
 (.leaf [o17x271,o17x362]))
 (.split [o17x266,o17x271,o17x105,o17x523] (.leaf [o17x262])
 (.leaf [o17x114])
 (.leaf [o17x234,o17x262])
 (.leaf [o17x234])))
 (.split [o17x172, o17x159, o17x30, o17x262, o17x97, o17x504, o17x114, o17x265, o17x153, o17x360,
   o17x309, o17x524, o17x525, o17x522, o17x188, o17x287, o17x186] (.leaf [o17x300, o17x462,
   o17x390])
 (.split [o17x131,o17x511] (.leaf [o17x300])
 (.leaf [o17x34])
 (.leaf [o17x501,o17x283])
 (.leaf [o17x300]))
 (.leaf [o17x127,o17x268,o17x362,o17x336,o17x283])
 (.leaf [o17x300,o17x362,o17x336]))
 (.split [o17x172, o17x30, o17x300, o17x262, o17x325, o17x97, o17x114, o17x327, o17x266, o17x133,
   o17x167, o17x506, o17x355, o17x268, o17x153, o17x359, o17x72, o17x360, o17x271, o17x362,
   o17x525, o17x336, o17x281, o17x522, o17x319, o17x296] (.leaf [o17x159, o17x504])
 (.split [o17x159] (.leaf [o17x504])
 (.leaf [o17x504])
 (.leaf [o17x312])
 (.leaf [o17x504]))
 (.split [o17x312,o17x186] (.leaf [])
 (.leaf [o17x159])
 (.leaf [o17x127])
 (.leaf []))
 (.split [o17x312] (.leaf [o17x159])
 (.leaf [o17x186])
 (.leaf [o17x279])
 (.leaf [o17x159])))
 (.split [o17x159, o17x300, o17x325, o17x479, o17x132, o17x266, o17x133, o17x329, o17x268,
   o17x520, o17x103, o17x461, o17x308, o17x174, o17x271, o17x309, o17x340, o17x276, o17x375,
   o17x336, o17x284, o17x287, o17x319] (.split [o17x172, o17x234, o17x30, o17x31, o17x519,
   o17x137, o17x105, o17x390] (.leaf [o17x358])
 (.leaf [o17x358])
 (.leaf [o17x262])
 (.leaf [o17x462]))
 (.leaf [o17x172,o17x30,o17x262,o17x31,o17x519,o17x362,o17x522])
 (.split [o17x172,o17x30,o17x262,o17x263,o17x519,o17x362] (.leaf [o17x31])
 (.leaf [o17x31])
 (.leaf [o17x312])
 (.leaf [o17x390]))
 (.split [o17x234, o17x67, o17x30, o17x391, o17x263, o17x379, o17x105, o17x247, o17x389, o17x390,
   o17x279, o17x283] (.leaf [o17x172, o17x31, o17x526])
 (.leaf [o17x172,o17x262])
 (.leaf [o17x262,o17x328])
 (.leaf [o17x262,o17x31,o17x482]))))
 (.split [o17x159, o17x67, o17x94, o17x479, o17x264, o17x527, o17x266, o17x330, o17x387, o17x483,
   o17x499, o17x520, o17x138, o17x155, o17x307, o17x140, o17x105, o17x528, o17x529, o17x183,
   o17x477, o17x530, o17x521, o17x531, o17x532, o17x488, o17x523] (.split [o17x234, o17x457,
   o17x31, o17x98, o17x327, o17x533, o17x132, o17x99, o17x100, o17x534, o17x329, o17x268,
   o17x240, o17x137, o17x507, o17x390, o17x494, o17x50, o17x89, o17x535, o17x482, o17x536,
   o17x188] (.split [o17x113, o17x339, o17x459, o17x537, o17x475] (.leaf [o17x187, o17x158,
   o17x538, o17x517])
 (.leaf [o17x187,o17x158,o17x538,o17x517])
 (.leaf [o17x539,o17x336])
 (.leaf [o17x539,o17x540,o17x158,o17x517]))
 (.split [o17x113,o17x339,o17x459,o17x475] (.leaf [o17x172])
 (.leaf [o17x172])
 (.leaf [o17x172])
 (.leaf [o17x539]))
 (.split [o17x300,o17x391,o17x539] (.leaf [o17x113,o17x475,o17x336])
 (.leaf [o17x475,o17x381])
 (.leaf [o17x541,o17x78,o17x336])
 (.leaf [o17x113,o17x475,o17x336]))
 (.split [o17x113,o17x391,o17x539,o17x475,o17x336] (.leaf [o17x459])
 (.leaf [o17x459])
 (.leaf [o17x300,o17x265])
 (.leaf [o17x542,o17x265])))
 (.split [o17x300, o17x369, o17x31, o17x98, o17x327, o17x162, o17x132, o17x100, o17x519, o17x137,
   o17x507, o17x543, o17x462, o17x390, o17x492, o17x381, o17x536, o17x337] (.split [o17x172,
   o17x391, o17x33, o17x329, o17x544, o17x89, o17x497] (.leaf [o17x234])
 (.leaf [o17x234])
 (.leaf [o17x234])
 (.leaf [o17x234]))
 (.split [o17x172,o17x30,o17x78,o17x51,o17x490,o17x511] (.leaf [o17x262,o17x187])
 (.leaf [o17x262,o17x187])
 (.leaf [o17x262,o17x271])
 (.leaf [o17x234,o17x33]))
 (.split [o17x172,o17x234,o17x30,o17x268,o17x78,o17x336] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x234,o17x391,o17x268,o17x78,o17x89,o17x284] (.leaf [o17x172,o17x33])
 (.leaf [o17x172,o17x33])
 (.leaf [o17x172,o17x336])
 (.leaf [o17x539,o17x336])))
 (.split [o17x234, o17x300, o17x391, o17x325, o17x369, o17x31, o17x327, o17x162, o17x132,
   o17x545, o17x331, o17x461, o17x309, o17x546, o17x543, o17x390, o17x336, o17x284] (.split
   [o17x505, o17x240, o17x539, o17x137, o17x389, o17x547] (.leaf [o17x98, o17x100, o17x89])
 (.leaf [o17x98,o17x100])
 (.leaf [o17x533,o17x235])
 (.leaf [o17x98,o17x533,o17x235]))
 (.split [o17x137,o17x144,o17x526] (.leaf [o17x172,o17x100,o17x462])
 (.leaf [o17x172,o17x100,o17x462])
 (.leaf [o17x172,o17x192,o17x247,o17x283])
 (.leaf [o17x247,o17x389]))
 (.split [o17x263,o17x168,o17x247,o17x310,o17x279,o17x283] (.leaf [o17x240])
 (.leaf [o17x379,o17x526])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261]))
 (.split [o17x234, o17x300, o17x391, o17x325, o17x31, o17x327, o17x393, o17x533, o17x505,
   o17x545, o17x240, o17x539, o17x390, o17x279, o17x336, o17x548, o17x547, o17x482] (.split
   [o17x457, o17x98, o17x132, o17x235, o17x541, o17x475] (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x457, o17x98, o17x132, o17x541, o17x331, o17x106, o17x381] (.leaf [o17x235, o17x534,
   o17x475])
 (.leaf [o17x235])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261])
 (.leaf [o17x261]))))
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
