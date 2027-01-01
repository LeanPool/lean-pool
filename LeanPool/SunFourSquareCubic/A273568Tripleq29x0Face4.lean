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


/-- Subdivision tree `q29x0f4` for the tripleq29x0face4 case. -/
noncomputable def q29x0f4_part_0000 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0001 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0002 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0003 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0004 : Tree := (.leaf
    [o29x470,o29x371,o29x378,o29x1003,o29x1004])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0005 : Tree := (.leaf
    [o29x470,o29x371,o29x378,o29x1003,o29x1004])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0006 : Tree := (.split [o29x981, o29x982, o29x790, o29x3,
    o29x983, o29x5, o29x724, o29x682, o29x116, o29x984,
   o29x985, o29x986, o29x794, o29x852, o29x987, o29x723, o29x386, o29x321, o29x988, o29x15,
   o29x989, o29x990, o29x741, o29x991, o29x705, o29x307, o29x992, o29x34, o29x993, o29x994,
   o29x995, o29x996, o29x997, o29x998, o29x999, o29x1000, o29x1001, o29x1002, o29x290]
    q29x0f4_part_0002 q29x0f4_part_0003 q29x0f4_part_0004 q29x0f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0007 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0008 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0009 : Tree := (.leaf
    [o29x470,o29x371,o29x981,o29x982,o29x5,o29x547,o29x693,o29x990,o29x1018])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0010 : Tree := (.leaf [o29x470, o29x371, o29x5, o29x125,
   o29x1018])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0011 : Tree := (.leaf
    [o29x2,o29x49,o29x693,o29x14,o29x703,o29x898,o29x368])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0012 : Tree := (.leaf [o29x470,o29x371,o29x5,o29x1026])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0013 : Tree := (.leaf [o29x470,o29x371,o29x1026])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0014 : Tree := (.split [o29x790, o29x1019, o29x948, o29x951,
    o29x116, o29x1020, o29x547, o29x1021, o29x329,
   o29x614, o29x800, o29x1022, o29x989, o29x1003, o29x990, o29x705, o29x928, o29x1023, o29x284,
   o29x1024, o29x995, o29x508, o29x816, o29x1025] q29x0f4_part_0010 q29x0f4_part_0011
    q29x0f4_part_0012 q29x0f4_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0015 : Tree := (.split [o29x1005, o29x921, o29x814, o29x682,
    o29x939, o29x984, o29x986, o29x794, o29x852,
   o29x795, o29x987, o29x798, o29x1006, o29x988, o29x1007, o29x853, o29x127, o29x1008, o29x991,
   o29x751, o29x1004, o29x1009, o29x1010, o29x282, o29x1011, o29x283, o29x1012, o29x34, o29x993,
   o29x1013, o29x994, o29x782, o29x1014, o29x1015, o29x1016, o29x999, o29x143, o29x1017,
   o29x1002] q29x0f4_part_0007 q29x0f4_part_0008 q29x0f4_part_0009 q29x0f4_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0016 : Tree := (.split [o29x1, o29x103, o29x291, o29x179,
    o29x953, o29x791, o29x954, o29x933,
    o29x187, o29x955, o29x956, o29x922, o29x957, o29x793, o29x361, o29x958, o29x959, o29x960,
    o29x961, o29x934, o29x962, o29x943, o29x963, o29x332, o29x964, o29x965, o29x716, o29x966,
    o29x967, o29x968, o29x969, o29x970, o29x134, o29x971, o29x972, o29x35, o29x36, o29x973,
    o29x974, o29x975, o29x976, o29x977, o29x978, o29x979, o29x980] q29x0f4_part_0000
    q29x0f4_part_0001 q29x0f4_part_0006 q29x0f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0017 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0018 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0019 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0020 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0021 : Tree := (.leaf
    [o29x948,o29x986,o29x1003,o29x705,o29x994])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0022 : Tree := (.leaf [o29x948,o29x986,o29x1003,o29x851])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0023 : Tree := (.split [o29x0, o29x1, o29x103, o29x2,
    o29x954, o29x7, o29x793, o29x116, o29x14,
   o29x888, o29x716, o29x30, o29x969, o29x1061] q29x0f4_part_0019 q29x0f4_part_0020
    q29x0f4_part_0021 q29x0f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0024 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0025 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0026 : Tree := (.leaf
    [o29x103,o29x1005,o29x575,o29x1065,o29x1066,o29x1061])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0027 : Tree := (.leaf
    [o29x612,o29x575,o29x15,o29x229,o29x628,o29x779,o29x854,o29x216])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0028 : Tree := (.split [o29x0, o29x2, o29x790, o29x954,
    o29x114, o29x7, o29x792, o29x116, o29x1062, o29x1063,
   o29x277, o29x915, o29x14, o29x305, o29x925, o29x70, o29x1064, o29x772, o29x773, o29x73,
   o29x781, o29x851] q29x0f4_part_0024 q29x0f4_part_0025 q29x0f4_part_0026 q29x0f4_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0029 : Tree := (.leaf [o29x2, o29x7, o29x963, o29x705,
    o29x1025])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0030 : Tree := (.leaf [o29x0,o29x2,o29x7,o29x851])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0031 : Tree := (.leaf
    [o29x470,o29x371,o29x989,o29x1026,o29x963,o29x134,o29x971,o29x508,o29x143])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0032 : Tree := (.leaf
    [o29x1069,o29x1070,o29x7,o29x1026,o29x1023,o29x896])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0033 : Tree := (.split [o29x1, o29x103, o29x1005, o29x790,
    o29x360, o29x954, o29x682, o29x948, o29x793,
   o29x361, o29x986, o29x547, o29x958, o29x14, o29x575, o29x1022, o29x959, o29x960, o29x1003,
   o29x1008, o29x888, o29x966, o29x1066, o29x1067, o29x1061, o29x781, o29x622, o29x1014, o29x623,
   o29x1068, o29x1017, o29x1002] q29x0f4_part_0029 q29x0f4_part_0030 q29x0f4_part_0031
    q29x0f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0034 : Tree := (.leaf [o29x0, o29x103, o29x954, o29x114,
    o29x116, o29x986,
   o29x1063, o29x14, o29x1003, o29x1074, o29x1061])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0035 : Tree := (.leaf
    [o29x0,o29x114,o29x612,o29x1063,o29x14,o29x305,o29x598,o29x628,o29x772,o29x1075,o29x216])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0036 : Tree := (.leaf [o29x0, o29x103, o29x539, o29x410,
    o29x954, o29x948, o29x986, o29x598, o29x1023, o29x582,
   o29x1061, o29x216])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0037 : Tree := (.leaf [o29x410, o29x114, o29x612, o29x986,
    o29x547, o29x1076, o29x598, o29x845, o29x772,
   o29x1075, o29x582, o29x216, o29x1077])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0038 : Tree := (.split [o29x2, o29x1005, o29x790, o29x7,
    o29x792, o29x277, o29x625, o29x915, o29x659, o29x887,
   o29x768, o29x575, o29x1071, o29x1072, o29x861, o29x925, o29x888, o29x967, o29x393, o29x1066,
   o29x779, o29x993, o29x806, o29x850, o29x781, o29x851, o29x623, o29x295, o29x1073, o29x289,
   o29x896, o29x177, o29x1002] q29x0f4_part_0034 q29x0f4_part_0035 q29x0f4_part_0036
    q29x0f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0039 : Tree := (.split [o29x531, o29x179, o29x41, o29x953,
    o29x933, o29x921, o29x187, o29x955, o29x957,
   o29x939, o29x852, o29x1021, o29x987, o29x856, o29x796, o29x1048, o29x949, o29x924, o29x797,
   o29x366, o29x798, o29x988, o29x614, o29x853, o29x962, o29x127, o29x1049, o29x991, o29x1004,
   o29x1050, o29x1051, o29x1052, o29x1053, o29x928, o29x884, o29x841, o29x848, o29x1054,
   o29x1055, o29x1056, o29x35, o29x36, o29x1024, o29x1015, o29x1057, o29x1058, o29x1059, o29x979,
   o29x1060] q29x0f4_part_0023 q29x0f4_part_0028 q29x0f4_part_0033 q29x0f4_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0040 : Tree := (.leaf [o29x953, o29x954, o29x111, o29x187,
    o29x116, o29x14, o29x1049, o29x26,
   o29x1064])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0041 : Tree := (.leaf [o29x255,o29x1064])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0042 : Tree := (.leaf
    [o29x953,o29x187,o29x14,o29x1049,o29x79])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0043 : Tree := (.leaf
    [o29x954,o29x478,o29x767,o29x14,o29x79,o29x623])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0044 : Tree := (.split [o29x0, o29x921, o29x114, o29x1062,
    o29x1063, o29x52, o29x122, o29x15, o29x305,
   o29x127, o29x930, o29x1081, o29x229, o29x1004, o29x1082, o29x1054, o29x854, o29x1055,
   o29x1056] q29x0f4_part_0040 q29x0f4_part_0041 q29x0f4_part_0042 q29x0f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0045 : Tree := (.leaf [o29x0, o29x15])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0046 : Tree := (.leaf [o29x0,o29x15])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0047 : Tree := (.leaf [o29x478,o29x1063,o29x15,o29x1056])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0048 : Tree := (.leaf [o29x478])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0049 : Tree := (.split [o29x255, o29x473, o29x201, o29x52,
    o29x122, o29x305, o29x127, o29x845, o29x801,
   o29x854, o29x79, o29x217, o29x786, o29x789] q29x0f4_part_0045 q29x0f4_part_0046 q29x0f4_part_0047
    q29x0f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0050 : Tree := (.leaf [o29x0, o29x410, o29x953, o29x187,
    o29x1062, o29x1063, o29x52, o29x122, o29x1082, o29x1066])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0051 : Tree := (.leaf
    [o29x104,o29x410,o29x1085,o29x52,o29x122,o29x305,o29x1055,o29x789])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0052 : Tree := (.leaf [o29x104, o29x410, o29x953, o29x843,
    o29x517, o29x1082, o29x1066, o29x1055, o29x993,
   o29x850, o29x838])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0053 : Tree := (.leaf [o29x104, o29x410, o29x843, o29x517,
    o29x52, o29x1066, o29x776, o29x993, o29x838,
   o29x931, o29x789])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0054 : Tree := (.split [o29x473, o29x921, o29x478, o29x987,
    o29x53, o29x962, o29x598, o29x1004, o29x845,
   o29x1051, o29x582, o29x1083, o29x1054, o29x1056, o29x623, o29x1084, o29x604, o29x1077]
    q29x0f4_part_0050 q29x0f4_part_0051 q29x0f4_part_0052 q29x0f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0055 : Tree := (.leaf [o29x954, o29x987, o29x305, o29x962,
    o29x127,
   o29x627, o29x1054, o29x854, o29x1056])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0056 : Tree := (.leaf
    [o29x255,o29x201,o29x305,o29x424,o29x854,o29x838,o29x786,o29x461])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0057 : Tree := (.leaf
    [o29x376,o29x987,o29x424,o29x1054,o29x1056,o29x993,o29x931])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0058 : Tree := (.leaf
    [o29x555,o29x201,o29x987,o29x424,o29x68,o29x838,o29x461,o29x857])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0059 : Tree := (.split [o29x104, o29x473, o29x410, o29x478,
    o29x843, o29x517, o29x52, o29x930, o29x1004,
   o29x845, o29x776, o29x582, o29x789] q29x0f4_part_0055 q29x0f4_part_0056 q29x0f4_part_0057
    q29x0f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0060 : Tree := (.split [o29x2, o29x531, o29x41, o29x790,
    o29x933, o29x955, o29x7, o29x792, o29x612, o29x761,
   o29x763, o29x275, o29x852, o29x1021, o29x118, o29x277, o29x856, o29x796, o29x1048, o29x764,
   o29x625, o29x924, o29x915, o29x797, o29x887, o29x768, o29x156, o29x614, o29x853, o29x212,
   o29x925, o29x1078, o29x628, o29x888, o29x260, o29x772, o29x773, o29x774, o29x928, o29x569,
   o29x778, o29x848, o29x779, o29x806, o29x920, o29x855, o29x851, o29x216, o29x785, o29x219,
   o29x295, o29x1073, o29x1057, o29x289, o29x1079, o29x896, o29x177, o29x999, o29x1080, o29x1060]
    q29x0f4_part_0044 q29x0f4_part_0049 q29x0f4_part_0054 q29x0f4_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0061 : Tree := (.split [o29x171, o29x791, o29x1019, o29x814,
    o29x762, o29x913, o29x115, o29x811, o29x794,
   o29x795, o29x225, o29x1027, o29x799, o29x1006, o29x329, o29x800, o29x1028, o29x934, o29x943,
   o29x162, o29x1029, o29x916, o29x1030, o29x1031, o29x1032, o29x1033, o29x1034, o29x1035,
   o29x1036, o29x1037, o29x1038, o29x1039, o29x926, o29x770, o29x918, o29x1040, o29x1041,
   o29x935, o29x1009, o29x802, o29x32, o29x282, o29x76, o29x809, o29x283, o29x1042, o29x284,
   o29x898, o29x368, o29x782, o29x1043, o29x899, o29x1044, o29x631, o29x234, o29x808, o29x1045,
   o29x1046, o29x1047, o29x816, o29x980] q29x0f4_part_0017 q29x0f4_part_0018 q29x0f4_part_0039
    q29x0f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0062 : Tree := (.leaf [o29x1, o29x103, o29x5, o29x961,
    o29x980])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0063 : Tree := (.leaf [o29x1,o29x103,o29x5,o29x961,o29x980])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0064 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0065 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0066 : Tree := (.split [o29x981, o29x982, o29x373, o29x791,
    o29x933, o29x955, o29x724, o29x956, o29x479, o29x922,
   o29x957, o29x1097, o29x361, o29x378, o29x1085, o29x723, o29x382, o29x10, o29x653, o29x1076,
   o29x960, o29x963, o29x1033, o29x1098, o29x1099, o29x967, o29x617, o29x1065, o29x391, o29x1051,
   o29x1100, o29x992, o29x970, o29x1010, o29x644, o29x997, o29x706, o29x979, o29x748]
    q29x0f4_part_0062 q29x0f4_part_0063 q29x0f4_part_0064 q29x0f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0067 : Tree := (.leaf [o29x1, o29x103, o29x981, o29x982,
    o29x187, o29x721, o29x378, o29x963,
   o29x1106])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0068 : Tree := (.leaf [o29x1, o29x103, o29x378, o29x962])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0069 : Tree := (.leaf [o29x1,o29x103,o29x962])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0070 : Tree := (.leaf
    [o29x1,o29x103,o29x378,o29x491,o29x978])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0071 : Tree := (.leaf
    [o29x372,o29x721,o29x413,o29x381,o29x868,o29x689,o29x744])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0072 : Tree := (.split [o29x791, o29x954, o29x187, o29x1019,
    o29x814, o29x479, o29x793, o29x1021, o29x277,
   o29x856, o29x659, o29x1028, o29x960, o29x961, o29x963, o29x926, o29x1106, o29x1065, o29x619,
   o29x1053, o29x134, o29x848, o29x1055, o29x748] q29x0f4_part_0068 q29x0f4_part_0069
    q29x0f4_part_0070 q29x0f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0073 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0074 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0075 : Tree := (.split [o29x953, o29x933, o29x921, o29x955,
    o29x956, o29x817, o29x922, o29x957, o29x951,
   o29x361, o29x763, o29x795, o29x949, o29x1101, o29x1076, o29x959, o29x934, o29x493, o29x1031,
   o29x1033, o29x966, o29x498, o29x967, o29x771, o29x391, o29x1051, o29x1100, o29x1102, o29x972,
   o29x841, o29x1054, o29x622, o29x998, o29x1103, o29x623, o29x1104, o29x1105, o29x979, o29x732,
   o29x980] q29x0f4_part_0067 q29x0f4_part_0072 q29x0f4_part_0073 q29x0f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0076 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0077 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0078 : Tree := (.split [o29x470, o29x371, o29x539, o29x624,
    o29x1005, o29x790, o29x682, o29x948, o29x984,
   o29x986, o29x794, o29x852, o29x1020, o29x547, o29x987, o29x1086, o29x1007, o29x989, o29x1003,
   o29x853, o29x828, o29x1026, o29x990, o29x1032, o29x1018, o29x991, o29x1004, o29x1087,
   o29x1088, o29x1089, o29x392, o29x393, o29x1090, o29x1091, o29x1092, o29x1093, o29x996,
   o29x508, o29x1014, o29x1094, o29x753, o29x1095, o29x1096, o29x1017, o29x1002] q29x0f4_part_0066
    q29x0f4_part_0075 q29x0f4_part_0076 q29x0f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0079 : Tree := (.leaf [o29x1, o29x103,
   o29x960, o29x962, o29x990, o29x498, o29x134, o29x508, o29x1094])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0080 : Tree := (.leaf
    [o29x1069,o29x1070,o29x376,o29x962,o29x861,o29x1055])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0081 : Tree := (.leaf
    [o29x372,o29x376,o29x990,o29x1106,o29x748])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0082 : Tree := (.leaf [o29x370,o29x372,o29x376,o29x845])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0083 : Tree := (.split [o29x470, o29x371, o29x953, o29x681,
    o29x791,
   o29x187, o29x682, o29x948, o29x957, o29x793, o29x361, o29x1020, o29x381, o29x225, o29x1086,
   o29x1028, o29x1007, o29x989, o29x961, o29x966, o29x967, o29x918, o29x282, o29x972, o29x283,
   o29x1061, o29x1056, o29x1044, o29x1068, o29x808, o29x1105, o29x1017] q29x0f4_part_0079
    q29x0f4_part_0080 q29x0f4_part_0081 q29x0f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0084 : Tree := (.leaf [o29x370, o29x470, o29x179, o29x41,
    o29x957,
   o29x793, o29x1020, o29x569, o29x1061, o29x1055, o29x1068, o29x289])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0085 : Tree := (.leaf [o29x41, o29x187, o29x957, o29x275,
    o29x483, o29x988, o29x925, o29x569, o29x1042,
   o29x806, o29x851, o29x234, o29x289])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0086 : Tree := (.leaf [o29x370, o29x470, o29x479, o29x957,
    o29x1020, o29x483, o29x381, o29x1120, o29x961,
   o29x1121, o29x1068])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0087 : Tree := (.leaf [o29x370, o29x275, o29x483, o29x381,
    o29x634, o29x1120, o29x569, o29x1042, o29x806,
   o29x851, o29x289])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0088 : Tree := (.split [o29x372, o29x953, o29x791, o29x376,
    o29x811, o29x225, o29x796, o29x915, o29x292,
   o29x329, o29x768, o29x614, o29x861, o29x535, o29x1034, o29x598, o29x628, o29x967, o29x770,
   o29x845, o29x918, o29x1051, o29x772, o29x802, o29x283, o29x1056, o29x36, o29x808, o29x896,
   o29x1077, o29x1119, o29x1045, o29x1002] q29x0f4_part_0084 q29x0f4_part_0085 q29x0f4_part_0086
    q29x0f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0089 : Tree := (.leaf [o29x957, o29x793, o29x961, o29x1100,
   o29x748])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0090 : Tree := (.leaf [o29x957,o29x793,o29x961,o29x845])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0091 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0092 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0093 : Tree := (.split [o29x370, o29x470, o29x371, o29x372,
    o29x948, o29x479, o29x376, o29x1020, o29x381,
   o29x1088, o29x1093, o29x1068, o29x753, o29x808] q29x0f4_part_0089 q29x0f4_part_0090
    q29x0f4_part_0091 q29x0f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0094 : Tree := (.leaf [o29x470, o29x953, o29x225, o29x1056,
    o29x995, o29x1068])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0095 : Tree := (.leaf
    [o29x275,o29x382,o29x225,o29x936,o29x802,o29x569,o29x578,o29x295])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0096 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0097 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0098 : Tree := (.split [o29x370, o29x372, o29x791, o29x479,
    o29x376, o29x811, o29x1020, o29x483, o29x381,
   o29x634, o29x768, o29x1122, o29x614, o29x1120, o29x845, o29x918, o29x455, o29x806, o29x849,
   o29x1123, o29x1077, o29x468] q29x0f4_part_0094 q29x0f4_part_0095 q29x0f4_part_0096
    q29x0f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0099 : Tree := (.split [o29x539, o29x171, o29x410, o29x1005,
    o29x933, o29x955,
   o29x1019, o29x817, o29x986, o29x852, o29x795, o29x547, o29x987, o29x277, o29x923, o29x949,
   o29x687, o29x1076, o29x798, o29x1027, o29x887, o29x799, o29x800, o29x934, o29x1026, o29x493,
   o29x1114, o29x1036, o29x1115, o29x991, o29x1039, o29x392, o29x393, o29x1053, o29x1009,
   o29x928, o29x1023, o29x1066, o29x841, o29x848, o29x993, o29x1116, o29x1024, o29x1117, o29x901,
   o29x1015, o29x1118, o29x979, o29x980] q29x0f4_part_0083 q29x0f4_part_0088 q29x0f4_part_0093
    q29x0f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0100 : Tree := (.leaf [o29x473, o29x41, o29x1005, o29x761,
    o29x156, o29x769, o29x770, o29x1051, o29x1023,
   o29x1056, o29x1127])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0101 : Tree := (.leaf
    [o29x473,o29x41,o29x761,o29x52,o29x156,o29x916,o29x769,o29x770,o29x1051,o29x809,o29x1056])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0102 : Tree := (.leaf
    [o29x370,o29x41,o29x1005,o29x547,o29x485,o29x634,o29x1122,o29x424,o29x1056,o29x1127])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0103 : Tree := (.leaf
    [o29x473,o29x41,o29x983,o29x485,o29x634,o29x424,o29x916,o29x1023])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0104 : Tree := (.split [o29x104, o29x955, o29x115, o29x795,
    o29x422, o29x1026, o29x925, o29x260,
   o29x1009, o29x1066, o29x283, o29x1083, o29x993, o29x851, o29x234, o29x1084, o29x289, o29x980]
    q29x0f4_part_0100 q29x0f4_part_0101 q29x0f4_part_0102 q29x0f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0105 : Tree := (.leaf [o29x955, o29x7, o29x52, o29x1051,
    o29x1009,
   o29x1066, o29x809])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0106 : Tree := (.leaf
    [o29x555,o29x201,o29x955,o29x52,o29x930,o29x68,o29x769,o29x461])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0107 : Tree := (.leaf
    [o29x955,o29x1020,o29x634,o29x1026,o29x493,o29x1009,o29x936,o29x1066,o29x296])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0108 : Tree := (.leaf
    [o29x235,o29x555,o29x634,o29x52,o29x907,o29x68,o29x769,o29x936])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0109 : Tree := (.split [o29x104, o29x473, o29x41, o29x761,
    o29x115, o29x156, o29x424, o29x916, o29x770,
   o29x851, o29x810, o29x234, o29x857] q29x0f4_part_0105 q29x0f4_part_0106 q29x0f4_part_0107
    q29x0f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0110 : Tree := (.leaf [o29x1005, o29x547, o29x381, o29x450,
    o29x1118])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0111 : Tree := (.leaf
    [o29x115,o29x1020,o29x381,o29x813,o29x450,o29x283])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0112 : Tree := (.leaf
    [o29x1005,o29x479,o29x1020,o29x480,o29x547,o29x381,o29x1123,o29x404,o29x1118])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0113 : Tree := (.leaf [o29x235,o29x1123])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0114 : Tree := (.split [o29x370, o29x795, o29x483, o29x485,
    o29x382, o29x634, o29x687, o29x1122, o29x1120,
   o29x424, o29x493, o29x1009, o29x936, o29x1023, o29x1066, o29x993, o29x1127, o29x578, o29x1128,
   o29x980] q29x0f4_part_0110 q29x0f4_part_0111 q29x0f4_part_0112 q29x0f4_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0115 : Tree := (.leaf [o29x115, o29x382, o29x1120, o29x1066])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0116 : Tree := (.leaf [o29x115])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0117 : Tree := (.leaf [o29x370,o29x382])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0118 : Tree := (.leaf [o29x370,o29x382])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0119 : Tree := (.split [o29x235, o29x104, o29x555, o29x485,
    o29x634, o29x424, o29x493, o29x916, o29x564,
   o29x907, o29x936, o29x450, o29x851, o29x932] q29x0f4_part_0115 q29x0f4_part_0116
    q29x0f4_part_0117 q29x0f4_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0120 : Tree := (.split [o29x372, o29x171, o29x410, o29x791,
    o29x933, o29x1019, o29x612, o29x762, o29x376,
   o29x843, o29x275, o29x811, o29x852, o29x987, o29x517, o29x277, o29x923, o29x796, o29x915,
   o29x833, o29x1027, o29x887, o29x799, o29x292, o29x768, o29x490, o29x614, o29x800, o29x934,
   o29x1124, o29x861, o29x1125, o29x535, o29x1033, o29x1034, o29x1036, o29x598, o29x628, o29x565,
   o29x1039, o29x845, o29x772, o29x774, o29x935, o29x928, o29x802, o29x569, o29x778, o29x848,
   o29x806, o29x849, o29x920, o29x216, o29x785, o29x295, o29x808, o29x604, o29x1126, o29x788,
   o29x1077] q29x0f4_part_0104 q29x0f4_part_0109 q29x0f4_part_0114 q29x0f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0121 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0122 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0123 : Tree := (.split [o29x531, o29x790, o29x921, o29x478,
    o29x792, o29x922, o29x951, o29x763, o29x819,
   o29x1021, o29x856, o29x1048, o29x1101, o29x924, o29x659, o29x575, o29x1022, o29x853, o29x828,
   o29x1071, o29x1029, o29x888, o29x1038, o29x1004, o29x926, o29x771, o29x619, o29x868, o29x689,
   o29x1075, o29x1107, o29x869, o29x1067, o29x300, o29x582, o29x1054, o29x779, o29x396, o29x1108,
   o29x855, o29x850, o29x781, o29x1109, o29x622, o29x458, o29x931, o29x623, o29x1110, o29x1073,
   o29x1057, o29x1016, o29x1111, o29x999, o29x528, o29x789, o29x1046, o29x1112, o29x1047,
   o29x1113, o29x1060, o29x816] q29x0f4_part_0099 q29x0f4_part_0120 q29x0f4_part_0121
    q29x0f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x0f4_part_0124 : Tree := (.split [] q29x0f4_part_0016 q29x0f4_part_0061
    q29x0f4_part_0078 q29x0f4_part_0123)

/-- Generated certificate tree. -/
noncomputable def q29x0f4 : Tree := q29x0f4_part_0124
theorem okq29x0f4 : (covered 29 dirs29 (0, 1, 3) (0, 0, 1) (1, 1, 0) q29x0f4 |||
  (sunMask% [
      "100048z56/29z36/20008z138/2030011931110240220808z12/108880000000010110002z143/",
      "182104z26/41082804208z25/416z15/8z10/181z138/100108z30/84z36/1z164/1z55/8z477/",
      "82009808026z24/104cz11/1z13/6002z273/4z68/a08004z13/790a08z10/4640022428208504",
      "z12/8z13/10400008z133/80004z29/400000000a2z32/5400028001z443/40008z48/8z34/400",
      "000002z208/130000000c00002z128/10009z26/406900000000148z29/400900002z58/1z158/",
      "4z152/7c8502790a00e4281321409210084281z10/502z14/81z163/46288z12/c512z13/11448",
      "289z10/22400048000002z300/24z18/2z105/248480002z107/8z94/9z12/2z102/4c00006002",
      "z150/88d22z11/11844z14/691z11/a444880011000008z103/348025204z251/26424284008z1",
      "2/8000821214z10/428z13/2140000028000004z141/az11/40000000002804z22/1z12/100000",
      "0004z918/200000050000000002000000001400000008z13/8z11/100000400009z19/48z75/8z",
      "27/40002z23/8z31/4z23/8z119/14048z20/192120924241080900400800000010904z10/208z",
      "13/1000000008z124/400048z25/21002400000030048z20/120004z23/8z160/4z248/64z21/9",
      "08z446/8001z28/20088000000001z22/54z25/a01z57/2z196/20108z28/21z29/8z43/39091z",
      "12/240002024428c88032z20/240088z173/100b2000b2z19/41z11/640004808z463/100024z1",
      "0/128z58/2000004z166/1z44/8z134/c421z31/2210802128z15/42z15/d0000a02z117/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
