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


/-- Subdivision tree `q19x0f3` for the tripleq19x0face3 case. -/
noncomputable def q19x0f3 : Tree :=
  (.split [] (.split [o19x158, o19x305, o19x325, o19x163, o19x487, o19x174, o19x488, o19x489,
    o19x133, o19x147, o19x490, o19x491, o19x492, o19x33, o19x493, o19x135, o19x494, o19x495,
    o19x496, o19x497, o19x498, o19x392, o19x499, o19x179, o19x52, o19x500, o19x501, o19x502,
    o19x169, o19x397, o19x503, o19x504, o19x170, o19x65] (.split [o19x2, o19x171, o19x69, o19x27,
    o19x394, o19x173, o19x505, o19x108, o19x506, o19x6, o19x329, o19x507, o19x76, o19x130,
    o19x131, o19x146, o19x167, o19x96, o19x233, o19x508, o19x509, o19x510, o19x511, o19x178,
    o19x50, o19x176, o19x512, o19x513, o19x89, o19x126, o19x24, o19x514, o19x515] (.leaf
    [o19x25])
 (.leaf [o19x25])
 (.split [o19x92,o19x45,o19x192] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x386,o19x3,o19x95])
 (.leaf [o19x386,o19x95]))
 (.split [o19x92] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25])))
 (.split [o19x2, o19x171, o19x69, o19x27, o19x394, o19x29, o19x92, o19x95, o19x108, o19x6,
   o19x76, o19x130, o19x516, o19x131, o19x146, o19x167, o19x96, o19x98, o19x99, o19x509, o19x45,
   o19x192, o19x178, o19x51, o19x176, o19x126, o19x60] (.leaf [o19x25])
 (.split [o19x172,o19x173,o19x28,o19x517,o19x180,o19x513,o19x518,o19x515,o19x66] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x132])
 (.leaf []))
 (.split [o19x172,o19x78,o19x362,o19x519,o19x180,o19x518,o19x66] (.leaf [o19x506,o19x513])
 (.leaf [o19x150,o19x132])
 (.leaf [o19x150,o19x177])
 (.leaf [o19x150,o19x328]))
 (.split [o19x172,o19x173,o19x328,o19x505,o19x508,o19x513,o19x514,o19x515] (.leaf [o19x24])
 (.leaf [o19x519,o19x66])
 (.leaf [o19x519,o19x66])
 (.leaf [o19x386])))
 (.split [o19x69, o19x172, o19x386, o19x92, o19x328, o19x95, o19x108, o19x329, o19x362, o19x520,
   o19x200, o19x521, o19x202, o19x45, o19x84, o19x522, o19x523, o19x524, o19x284, o19x180,
   o19x176, o19x525, o19x526, o19x527, o19x149] (.split [o19x2, o19x171, o19x394, o19x505,
   o19x528, o19x131, o19x364, o19x233, o19x508, o19x509, o19x510, o19x192, o19x178, o19x529,
   o19x196] (.leaf [o19x27, o19x130, o19x513])
 (.leaf [o19x150])
 (.leaf [o19x150])
 (.leaf [o19x150]))
 (.leaf [o19x150,o19x2,o19x171,o19x121,o19x530,o19x192])
 (.split [o19x150,o19x151,o19x121,o19x395,o19x531,o19x287,o19x532,o19x177] (.leaf [o19x2,o19x192])
 (.leaf [o19x26,o19x530])
 (.leaf [o19x26,o19x304])
 (.leaf [o19x26]))
 (.split [o19x150,o19x171,o19x394,o19x395,o19x505,o19x528,o19x531,o19x168] (.leaf [o19x192])
 (.leaf [o19x192])
 (.leaf [])
 (.leaf [])))
 (.split [o19x2, o19x394, o19x386, o19x92, o19x328, o19x505, o19x108, o19x528, o19x76, o19x533,
   o19x534, o19x364, o19x508, o19x510, o19x45, o19x535, o19x178, o19x176, o19x168, o19x525,
   o19x513, o19x536, o19x537, o19x538, o19x539, o19x540, o19x529, o19x515, o19x541] (.split
   [o19x171, o19x339, o19x6, o19x341, o19x131, o19x233, o19x542, o19x509, o19x50, o19x543,
   o19x89, o19x24] (.leaf [o19x27, o19x329, o19x544])
 (.leaf [o19x69,o19x27,o19x329])
 (.leaf [o19x329,o19x544])
 (.leaf [o19x545,o19x338,o19x544]))
 (.split [o19x171, o19x69, o19x95, o19x6, o19x329, o19x130, o19x131, o19x233, o19x509, o19x50]
   (.leaf [o19x27, o19x24])
 (.leaf [o19x192,o19x24])
 (.leaf [o19x172,o19x192])
 (.leaf [o19x542,o19x544]))
 (.split [o19x106, o19x95, o19x6, o19x329, o19x363, o19x542, o19x543, o19x546, o19x149, o19x544]
   (.leaf [o19x341, o19x131, o19x233, o19x509])
 (.leaf [o19x150,o19x69])
 (.leaf [o19x150])
 (.leaf [o19x150,o19x131]))
 (.split [o19x106, o19x339, o19x341, o19x545, o19x131, o19x363, o19x542, o19x209, o19x543,
   o19x24, o19x544] (.leaf [o19x6, o19x509, o19x89])
 (.leaf [o19x6,o19x329,o19x509,o19x89])
 (.leaf [o19x95,o19x329,o19x290,o19x149])
 (.leaf [o19x290,o19x89]))))
 (.split [o19x68, o19x90, o19x172, o19x121, o19x530, o19x95, o19x174, o19x507, o19x362, o19x130,
   o19x516, o19x132, o19x200, o19x96, o19x97, o19x135, o19x202, o19x208, o19x342, o19x547,
   o19x136, o19x548, o19x43, o19x377, o19x549, o19x368, o19x45, o19x523, o19x175, o19x550,
   o19x551, o19x501, o19x536, o19x104, o19x532, o19x141, o19x552, o19x66] (.split [o19x158,
   o19x69, o19x27, o19x29, o19x92, o19x108, o19x78, o19x131, o19x553, o19x133, o19x554, o19x147,
   o19x490, o19x167, o19x33, o19x555, o19x493, o19x219, o19x186, o19x556, o19x557, o19x509,
   o19x221, o19x558, o19x559, o19x496, o19x560, o19x192, o19x48, o19x524, o19x499, o19x180,
   o19x176, o19x55, o19x88, o19x502, o19x504, o19x60, o19x170, o19x105, o19x561, o19x145] (.split
   [o19x2, o19x171, o19x151, o19x305, o19x74, o19x32, o19x146, o19x178, o19x51, o19x126] (.leaf
   [o19x26, o19x394, o19x518])
 (.leaf [o19x26])
 (.leaf [o19x150,o19x26])
 (.leaf [o19x150,o19x177]))
 (.split [o19x150,o19x26,o19x151,o19x128,o19x74,o19x35,o19x179] (.leaf [o19x178,o19x49])
 (.leaf [o19x49])
 (.leaf [o19x49])
 (.leaf []))
 (.split [o19x150,o19x26,o19x151,o19x128,o19x35,o19x343,o19x126] (.leaf [o19x179])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x179]))
 (.split [o19x150,o19x2,o19x151,o19x394,o19x146,o19x562,o19x500,o19x177,o19x126] (.leaf [o19x178])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x178])))
 (.split [o19x150, o19x26, o19x69, o19x151, o19x27, o19x128, o19x153, o19x230, o19x29, o19x92,
   o19x93, o19x4, o19x30, o19x75, o19x563, o19x133, o19x35, o19x271, o19x221, o19x38, o19x39,
   o19x40, o19x390, o19x137, o19x558, o19x564, o19x109] (.split [o19x108, o19x14, o19x49,
   o19x499, o19x180] (.leaf [o19x158])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x158]))
 (.split [o19x74,o19x108,o19x49,o19x152] (.leaf [])
 (.leaf [o19x306,o19x81])
 (.leaf [o19x158,o19x306,o19x180])
 (.leaf [o19x306,o19x180]))
 (.split [o19x158,o19x306,o19x180] (.leaf [o19x49])
 (.leaf [o19x49])
 (.leaf [o19x49])
 (.leaf []))
 (.split [o19x158,o19x499,o19x180] (.leaf [])
 (.leaf [o19x306,o19x49])
 (.leaf [o19x306])
 (.leaf [o19x306])))
 (.split [o19x158, o19x150, o19x26, o19x151, o19x128, o19x153, o19x306, o19x563, o19x565,
   o19x219, o19x566, o19x271, o19x558, o19x355, o19x48, o19x499, o19x567, o19x109, o19x180,
   o19x396, o19x343] (.split [o19x69, o19x29, o19x93] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x287]))
 (.split [o19x29,o19x93] (.leaf [o19x69])
 (.leaf [o19x69])
 (.leaf [o19x435,o19x270])
 (.leaf [o19x69]))
 (.split [o19x435,o19x270,o19x234,o19x372] (.leaf [o19x69])
 (.leaf [])
 (.leaf [o19x568])
 (.leaf [o19x69]))
 (.leaf [o19x69,o19x234,o19x372,o19x287]))
 (.split [o19x158, o19x150, o19x69, o19x151, o19x395, o19x108, o19x329, o19x420, o19x557,
   o19x192, o19x524, o19x499, o19x180, o19x176, o19x358, o19x56, o19x569, o19x397, o19x177,
   o19x126] (.split [o19x163, o19x520, o19x553, o19x219, o19x570, o19x48, o19x179, o19x502]
   (.leaf [o19x394, o19x571])
 (.leaf [o19x394])
 (.leaf [o19x372])
 (.leaf [o19x394,o19x571]))
 (.split [o19x26,o19x556,o19x48] (.leaf [o19x287,o19x502,o19x343])
 (.leaf [o19x306,o19x93,o19x75])
 (.leaf [o19x306,o19x109,o19x372,o19x287,o19x343])
 (.leaf [o19x386,o19x372,o19x287]))
 (.split [o19x26,o19x306,o19x564,o19x48,o19x372,o19x287] (.leaf [])
 (.leaf [o19x109,o19x343])
 (.leaf [o19x304])
 (.leaf [o19x304]))
 (.split [o19x26,o19x386,o19x163,o19x328,o19x372,o19x287] (.leaf [o19x570,o19x571])
 (.leaf [o19x48])
 (.leaf [o19x304,o19x571])
 (.leaf [o19x304,o19x571]))))
 (.split [o19x305, o19x325, o19x172, o19x121, o19x129, o19x572, o19x361, o19x395, o19x506,
   o19x573, o19x329, o19x363, o19x420, o19x132, o19x331, o19x96, o19x421, o19x426, o19x272,
   o19x574, o19x334, o19x575, o19x497, o19x576, o19x577, o19x499, o19x372, o19x396, o19x578,
   o19x287, o19x294, o19x149, o19x579, o19x144, o19x373, o19x580, o19x110, o19x581] (.split
   [o19x158, o19x150, o19x26, o19x304, o19x95, o19x174, o19x341, o19x200, o19x582, o19x281,
   o19x583, o19x180, o19x176, o19x358, o19x412, o19x584, o19x532, o19x397, o19x177, o19x126]
   (.split [o19x151, o19x386, o19x163, o19x92, o19x45, o19x141] (.leaf [o19x69, o19x571])
 (.leaf [o19x69,o19x571])
 (.leaf [o19x288])
 (.leaf [o19x585,o19x571]))
 (.split [o19x151,o19x71,o19x45,o19x586,o19x288,o19x141] (.leaf [o19x69])
 (.leaf [o19x69])
 (.leaf [o19x558,o19x109])
 (.leaf []))
 (.split [o19x151,o19x587,o19x288] (.leaf [o19x163,o19x45,o19x141])
 (.leaf [o19x71,o19x45,o19x109,o19x343,o19x141])
 (.leaf [o19x71,o19x327,o19x309])
 (.leaf [o19x45,o19x511,o19x109]))
 (.split [o19x386, o19x435, o19x588, o19x492, o19x585, o19x45, o19x511, o19x288] (.leaf [o19x173,
   o19x527])
 (.leaf [o19x141])
 (.leaf [o19x173])
 (.leaf [o19x173,o19x527])))
 (.split [o19x158, o19x150, o19x26, o19x151, o19x27, o19x360, o19x71, o19x589, o19x435, o19x590,
   o19x591, o19x36, o19x175, o19x109, o19x180, o19x568, o19x124, o19x288, o19x532, o19x592,
   o19x343, o19x177] (.leaf [o19x304, o19x45, o19x447, o19x141])
 (.split [o19x219,o19x35,o19x593,o19x155,o19x447] (.leaf [o19x304])
 (.leaf [o19x558])
 (.leaf [])
 (.leaf [o19x304]))
 (.split [o19x264,o19x327] (.leaf [o19x304])
 (.leaf [o19x219,o19x35])
 (.leaf [o19x304])
 (.leaf [o19x304]))
 (.split [o19x304,o19x264,o19x327] (.leaf [o19x45])
 (.leaf [])
 (.leaf [])
 (.leaf [])))
 (.split [o19x158, o19x26, o19x304, o19x151, o19x27, o19x360, o19x153, o19x442, o19x264, o19x327,
   o19x328, o19x309, o19x589, o19x243, o19x266, o19x364, o19x270, o19x36, o19x436, o19x370,
   o19x586, o19x568, o19x343, o19x297, o19x299, o19x300, o19x374] (.split [o19x150, o19x532,
   o19x177] (.leaf [o19x71])
 (.leaf [o19x71])
 (.leaf [o19x71,o19x289])
 (.leaf []))
 (.split [o19x150,o19x71,o19x177] (.leaf [])
 (.leaf [o19x289])
 (.leaf [o19x289])
 (.leaf [o19x289]))
 (.split [o19x311,o19x341,o19x379,o19x289] (.leaf [o19x71,o19x177])
 (.leaf [o19x150,o19x71,o19x177])
 (.leaf [o19x71,o19x314])
 (.leaf []))
 (.split [o19x341,o19x532,o19x289,o19x177,o19x261] (.leaf [o19x150])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x150])))
 (.split [o19x150, o19x304, o19x153, o19x264, o19x328, o19x307, o19x341, o19x435, o19x489,
   o19x388, o19x594, o19x269, o19x595, o19x588, o19x364, o19x596, o19x375, o19x365, o19x405,
   o19x587, o19x582, o19x597, o19x436, o19x390, o19x277, o19x598, o19x599, o19x333, o19x369,
   o19x511, o19x318, o19x279, o19x412, o19x600, o19x601, o19x568, o19x602, o19x584, o19x288,
   o19x532, o19x397, o19x177] (.split [o19x158, o19x239, o19x26, o19x173, o19x376, o19x535,
   o19x180, o19x358, o19x603] (.leaf [o19x398])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x398]))
 (.split [o19x158,o19x26,o19x151,o19x360,o19x270,o19x109,o19x358] (.leaf [o19x399])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x399]))
 (.split [o19x158,o19x26,o19x151,o19x360,o19x309,o19x270,o19x399] (.leaf [])
 (.leaf [o19x289])
 (.leaf [o19x289])
 (.leaf [o19x398,o19x289]))
 (.split [o19x239, o19x68, o19x26, o19x393, o19x265, o19x311, o19x376, o19x358, o19x398, o19x291]
   (.leaf [o19x158, o19x180])
 (.leaf [o19x158,o19x151])
 (.leaf [o19x151])
 (.leaf [o19x151,o19x173,o19x604]))))
 (.split [o19x150, o19x68, o19x90, o19x386, o19x395, o19x605, o19x534, o19x363, o19x520, o19x606,
   o19x489, o19x269, o19x595, o19x490, o19x364, o19x375, o19x521, o19x390, o19x274, o19x598,
   o19x511, o19x575, o19x535, o19x392, o19x176, o19x531, o19x525, o19x601, o19x536, o19x537,
   o19x169, o19x532, o19x399, o19x290] (.split [o19x239, o19x173, o19x163, o19x92, o19x328,
   o19x607, o19x505, o19x310, o19x528, o19x341, o19x133, o19x494, o19x542, o19x608, o19x609,
   o19x610, o19x611, o19x612, o19x613, o19x495, o19x614, o19x497, o19x391, o19x498, o19x398,
   o19x500, o19x543, o19x287, o19x397] (.split [o19x106, o19x339, o19x615, o19x108, o19x365,
   o19x135, o19x508, o19x616, o19x510, o19x427, o19x253] (.leaf [o19x52, o19x319])
 (.leaf [o19x95,o19x329,o19x377,o19x52])
 (.leaf [o19x242,o19x95,o19x597,o19x377])
 (.leaf [o19x242,o19x597,o19x377]))
 (.split [o19x339, o19x242, o19x95, o19x329, o19x135, o19x508, o19x617, o19x377, o19x616,
   o19x510] (.leaf [o19x158, o19x365])
 (.leaf [o19x158])
 (.leaf [o19x158,o19x304])
 (.leaf [o19x108,o19x445,o19x365,o19x597]))
 (.split [o19x304, o19x393, o19x361, o19x242, o19x95, o19x329, o19x445, o19x365, o19x597,
   o19x292] (.leaf [o19x508, o19x616])
 (.leaf [o19x121,o19x412])
 (.leaf [o19x253,o19x412])
 (.leaf [o19x153,o19x253]))
 (.split [o19x106, o19x393, o19x361, o19x242, o19x445, o19x365, o19x508, o19x597, o19x377,
   o19x510, o19x253, o19x292] (.leaf [o19x615, o19x100, o19x616])
 (.leaf [o19x95,o19x616])
 (.leaf [o19x304,o19x153,o19x95])
 (.leaf [o19x153,o19x95,o19x616])))
 (.split [o19x304, o19x121, o19x163, o19x92, o19x328, o19x129, o19x95, o19x329, o19x341, o19x488,
   o19x420, o19x492, o19x421, o19x377, o19x498, o19x618, o19x571, o19x619, o19x322, o19x578,
   o19x287, o19x584, o19x58, o19x397, o19x177] (.split [o19x158, o19x393, o19x173, o19x505,
   o19x174, o19x528, o19x391, o19x503] (.leaf [])
 (.leaf [])
 (.leaf [o19x412])
 (.leaf [o19x412]))
 (.split [o19x158,o19x26,o19x172,o19x174,o19x45,o19x499,o19x180,o19x503] (.leaf [o19x151])
 (.leaf [o19x69,o19x151])
 (.leaf [o19x151,o19x573])
 (.leaf [o19x239,o19x412]))
 (.leaf [o19x158,o19x239,o19x26,o19x172,o19x573,o19x412])
 (.split [o19x239, o19x393, o19x173, o19x505, o19x528, o19x445, o19x133, o19x365, o19x542,
   o19x597, o19x608, o19x277, o19x408, o19x412, o19x398] (.leaf [o19x158])
 (.leaf [o19x158])
 (.leaf [o19x158])
 (.leaf [o19x153,o19x361,o19x614])))
 (.split [o19x239, o19x304, o19x393, o19x173, o19x153, o19x264, o19x328, o19x572, o19x361,
   o19x242, o19x310, o19x329, o19x341, o19x154, o19x132, o19x388, o19x376, o19x365, o19x332,
   o19x597, o19x277, o19x377, o19x358, o19x412, o19x398, o19x287, o19x291] (.split [o19x394,
   o19x121, o19x92, o19x528, o19x542, o19x609, o19x620, o19x614] (.leaf [o19x163])
 (.leaf [o19x621,o19x272])
 (.leaf [o19x621,o19x272])
 (.leaf [o19x272]))
 (.split [o19x121,o19x307,o19x621,o19x129,o19x272,o19x604,o19x177] (.leaf [o19x158,o19x92])
 (.leaf [o19x158,o19x180])
 (.leaf [o19x158,o19x96])
 (.leaf [o19x507,o19x614]))
 (.split [o19x394, o19x121, o19x263, o19x609, o19x272, o19x613, o19x614, o19x604, o19x622,
   o19x177] (.leaf [])
 (.leaf [o19x96])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.leaf [o19x262]))
 (.split [o19x239, o19x304, o19x393, o19x394, o19x173, o19x153, o19x572, o19x361, o19x242,
   o19x95, o19x310, o19x506, o19x528, o19x507, o19x341, o19x445, o19x132, o19x388, o19x376,
   o19x365, o19x542, o19x597, o19x609, o19x620, o19x277, o19x377, o19x614, o19x623, o19x319,
   o19x253, o19x358, o19x398, o19x502, o19x292] (.split [o19x328] (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.split [o19x328,o19x412,o19x287] (.leaf [o19x163,o19x329])
 (.leaf [o19x240,o19x163,o19x329])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.leaf [o19x262])
 (.leaf [o19x262]))))
theorem okq19x0f3 : (covered 19 dirs19 (0, 1, 3) (0, -1, 0) (1, 0, 1) q19x0f3 |||
  (sunMask% [
      "8z21/2z60/140800000000800001z421/6z199/23z11/e0000001z53/803z12/30000021z11/40",
      "000001z97/8z310/40000000040000000004z851/40000000009300000cz17/19180000c060000",
      "100004000000088z30/400000000083004034z17/20080000000012000008z80/4z102/1z134/1",
      "z39/22000004z16/208010008z16/8506010800000002z39/1001z100/2z15/98z23/3800004z6",
      "3/1z26/10004z395/24000002180000000018000000400001z170/2z13/2z80/3z409/88000000",
      "04000000008000002z65/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
