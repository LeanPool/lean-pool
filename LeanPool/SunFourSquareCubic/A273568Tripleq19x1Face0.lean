/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x1f0` for the tripleq19x1face0 case. -/
noncomputable def q19x1f0_part_0000 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0001 : Tree := (.leaf [o19x841,o19x842])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0002 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0003 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0004 : Tree := (.split [o19x811, o19x812, o19x813, o19x814,
    o19x815, o19x816, o19x817,
    o19x818, o19x819, o19x820, o19x821, o19x822, o19x823, o19x824, o19x825, o19x826, o19x827,
    o19x828, o19x829, o19x830, o19x831, o19x832, o19x833, o19x834, o19x835, o19x836, o19x837,
    o19x838, o19x839] q19x1f0_part_0000 q19x1f0_part_0001 q19x1f0_part_0002 q19x1f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0005 : Tree := (.leaf [o19x815, o19x868, o19x869])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0006 : Tree := (.leaf [o19x868,o19x869])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0007 : Tree := (.leaf [o19x816,o19x870,o19x868])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0008 : Tree := (.leaf [o19x815,o19x871,o19x869])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0009 : Tree := (.split [o19x811, o19x812, o19x824, o19x827]
    q19x1f0_part_0005 q19x1f0_part_0006 q19x1f0_part_0007 q19x1f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0010 : Tree := (.leaf [o19x811,o19x812,o19x870,o19x871])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0011 : Tree := (.leaf
    [o19x876,o19x877,o19x878,o19x879,o19x880,o19x881,o19x882])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0012 : Tree := (.leaf
    [o19x811,o19x812,o19x877,o19x870,o19x868,o19x880])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0013 : Tree := (.leaf
    [o19x811,o19x812,o19x876,o19x871,o19x869,o19x880])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0014 : Tree := (.split [o19x872,o19x873,o19x874,o19x875]
    q19x1f0_part_0010 q19x1f0_part_0011 q19x1f0_part_0012 q19x1f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0019 : Tree := (.split
    [o19x811,o19x812,o19x877,o19x827,o19x870,o19x868] q19x1f0_part_0015 q19x1f0_part_0016
    q19x1f0_part_0017 q19x1f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0024 : Tree := (.split
    [o19x811,o19x812,o19x876,o19x824,o19x871,o19x869] q19x1f0_part_0020 q19x1f0_part_0021
    q19x1f0_part_0022 q19x1f0_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0025 : Tree := (.split [o19x844, o19x845, o19x817, o19x818,
    o19x821, o19x822, o19x846, o19x847, o19x848,
   o19x849, o19x850, o19x851, o19x852, o19x853, o19x854, o19x855, o19x826, o19x856, o19x857,
   o19x829, o19x858, o19x859, o19x860, o19x861, o19x862, o19x863, o19x864, o19x865, o19x866,
   o19x867] q19x1f0_part_0009 q19x1f0_part_0014 q19x1f0_part_0019 q19x1f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0026 : Tree := (.leaf [o19x843, o19x842, o19x818, o19x833])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0027 : Tree := (.leaf [o19x843,o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0028 : Tree := (.leaf [o19x843,o19x842,o19x886,o19x887])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0029 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0030 : Tree := (.leaf [o19x877])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0031 : Tree := (.leaf [o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0032 : Tree := (.leaf [o19x820,o19x824,o19x869])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0033 : Tree := (.split [o19x845,o19x816] q19x1f0_part_0029
    q19x1f0_part_0030 q19x1f0_part_0031 q19x1f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0034 : Tree := (.split [o19x811, o19x812, o19x844, o19x841,
    o19x813, o19x883, o19x817, o19x822, o19x848,
   o19x825, o19x826, o19x827, o19x857, o19x884, o19x832, o19x836, o19x837, o19x885, o19x839]
    q19x1f0_part_0026 q19x1f0_part_0027 q19x1f0_part_0028 q19x1f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0035 : Tree := (.leaf [o19x840, o19x841, o19x817, o19x831])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0036 : Tree := (.leaf [o19x840,o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0037 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0038 : Tree := (.leaf [o19x876])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0039 : Tree := (.leaf [o19x819,o19x827,o19x868])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0040 : Tree := (.leaf [o19x840])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0041 : Tree := (.split [o19x844,o19x815] q19x1f0_part_0037
    q19x1f0_part_0038 q19x1f0_part_0039 q19x1f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0042 : Tree := (.leaf [o19x840,o19x841,o19x891,o19x892])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0043 : Tree := (.split [o19x811, o19x812, o19x845, o19x842,
    o19x814, o19x888, o19x818, o19x821, o19x849,
   o19x824, o19x855, o19x889, o19x828, o19x829, o19x830, o19x834, o19x835, o19x838, o19x890]
    q19x1f0_part_0035 q19x1f0_part_0036 q19x1f0_part_0041 q19x1f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0044 : Tree := (.split [o19x761, o19x762, o19x763, o19x764,
    o19x765, o19x766, o19x767, o19x768,
    o19x769, o19x770, o19x771, o19x772, o19x773, o19x774, o19x775, o19x776, o19x777, o19x778,
    o19x779, o19x780, o19x781, o19x782, o19x783, o19x784, o19x785, o19x786, o19x787, o19x788,
    o19x789, o19x790, o19x791, o19x792, o19x793, o19x794, o19x795, o19x796, o19x797, o19x798,
    o19x799, o19x800, o19x801, o19x802, o19x803, o19x804, o19x805, o19x806, o19x807, o19x808,
    o19x809, o19x810] q19x1f0_part_0004 q19x1f0_part_0025 q19x1f0_part_0034 q19x1f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0045 : Tree := (.leaf [o19x844, o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0046 : Tree := (.leaf [o19x844,o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0047 : Tree := (.leaf [o19x844,o19x931])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0048 : Tree := (.leaf [o19x845,o19x932])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0049 : Tree := (.split [o19x876, o19x877, o19x854, o19x856,
    o19x860, o19x861,
   o19x795, o19x865, o19x866, o19x928, o19x929, o19x930] q19x1f0_part_0045 q19x1f0_part_0046
    q19x1f0_part_0047 q19x1f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0050 : Tree := (.leaf
    [o19x844,o19x845,o19x876,o19x877,o19x933,o19x934,o19x854,o19x856])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0051 : Tree := (.leaf [o19x856])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0052 : Tree := (.leaf [o19x937,o19x856])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0053 : Tree := (.leaf [o19x883,o19x938,o19x939])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0054 : Tree := (.leaf [o19x876,o19x856])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0055 : Tree := (.split [o19x844, o19x877, o19x935, o19x933,
    o19x936, o19x854, o19x931, o19x861, o19x870,
   o19x805] q19x1f0_part_0051 q19x1f0_part_0052 q19x1f0_part_0053 q19x1f0_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0056 : Tree := (.leaf [o19x854])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0057 : Tree := (.leaf [o19x942,o19x854])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0058 : Tree := (.leaf [o19x877,o19x854])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0059 : Tree := (.leaf [o19x888,o19x943,o19x944])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0060 : Tree := (.split [o19x845, o19x876, o19x940, o19x934,
    o19x941, o19x856, o19x932, o19x866, o19x871,
   o19x808] q19x1f0_part_0056 q19x1f0_part_0057 q19x1f0_part_0058 q19x1f0_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0061 : Tree := (.split [o19x921, o19x761, o19x922, o19x762,
    o19x923, o19x848,
   o19x849, o19x851, o19x853, o19x773, o19x826, o19x775, o19x829, o19x778, o19x924, o19x781,
   o19x925, o19x926, o19x927] q19x1f0_part_0049 q19x1f0_part_0050 q19x1f0_part_0055
    q19x1f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0062 : Tree := (.leaf [o19x921, o19x844, o19x845, o19x761,
    o19x876, o19x762, o19x877, o19x933, o19x934,
   o19x936, o19x945, o19x946, o19x941, o19x947, o19x948, o19x949, o19x950])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0063 : Tree := (.leaf [o19x923,
   o19x826])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0064 : Tree := (.leaf [o19x957,o19x845])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0065 : Tree := (.leaf [o19x957,o19x958])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0066 : Tree := (.leaf [o19x923,o19x826])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0067 : Tree := (.split [o19x773, o19x938, o19x854, o19x805]
    q19x1f0_part_0063 q19x1f0_part_0064 q19x1f0_part_0065 q19x1f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0068 : Tree := (.leaf [o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0069 : Tree := (.leaf [o19x957,o19x883,o19x958])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0070 : Tree := (.leaf [o19x845,o19x773,o19x938,o19x960])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0071 : Tree := (.split [o19x921, o19x844, o19x761, o19x762,
    o19x877, o19x935, o19x933, o19x936, o19x945,
   o19x946, o19x951, o19x848, o19x937, o19x952, o19x853, o19x939, o19x953, o19x931, o19x954,
   o19x870, o19x955, o19x956] q19x1f0_part_0067 q19x1f0_part_0068 q19x1f0_part_0069
    q19x1f0_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0072 : Tree := (.leaf [o19x922,
   o19x829])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0073 : Tree := (.leaf [o19x967,o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0074 : Tree := (.leaf [o19x922,o19x829])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0075 : Tree := (.leaf [o19x967,o19x968])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0076 : Tree := (.split [o19x943, o19x856, o19x775, o19x808]
    q19x1f0_part_0072 q19x1f0_part_0073 q19x1f0_part_0074 q19x1f0_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0077 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0078 : Tree := (.leaf [o19x844,o19x943,o19x775,o19x970])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0079 : Tree := (.leaf [o19x967,o19x888,o19x968])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0080 : Tree := (.split [o19x921, o19x845, o19x761, o19x876,
    o19x762, o19x940, o19x934, o19x945, o19x961,
   o19x941, o19x962, o19x942, o19x849, o19x851, o19x852, o19x944, o19x963, o19x932, o19x964,
   o19x965, o19x871, o19x966] q19x1f0_part_0076 q19x1f0_part_0077 q19x1f0_part_0078
    q19x1f0_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0081 : Tree := (.split [o19x763, o19x764, o19x893, o19x767,
    o19x894, o19x768, o19x846, o19x847, o19x895,
   o19x896, o19x878, o19x897, o19x898, o19x774, o19x899, o19x776, o19x777, o19x780, o19x783,
   o19x900, o19x901, o19x784, o19x902, o19x903, o19x904, o19x905, o19x906, o19x907, o19x908,
   o19x909, o19x910, o19x859, o19x790, o19x911, o19x912, o19x862, o19x913, o19x914, o19x915,
   o19x916, o19x864, o19x798, o19x867, o19x799, o19x874, o19x875, o19x880, o19x882, o19x917,
   o19x918, o19x919, o19x920] q19x1f0_part_0061 q19x1f0_part_0062 q19x1f0_part_0071
    q19x1f0_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0082 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0083 : Tree := (.leaf [o19x931])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0084 : Tree := (.leaf [o19x1004,o19x1005])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0085 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0086 : Tree := (.split [o19x811, o19x959, o19x843, o19x763,
   o19x1002, o19x1003, o19x836] q19x1f0_part_0082 q19x1f0_part_0083 q19x1f0_part_0084
    q19x1f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0087 : Tree := (.leaf [o19x811, o19x959])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0088 : Tree := (.leaf [o19x936,o19x1002,o19x849,o19x880])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0089 : Tree := (.leaf [o19x959,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0090 : Tree := (.leaf [o19x811,o19x849])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0091 : Tree := (.split [o19x1006, o19x1007, o19x1008,
    o19x1009, o19x825, o19x1010, o19x1011, o19x1012, o19x874,
   o19x875, o19x1013, o19x1014] q19x1f0_part_0087 q19x1f0_part_0088 q19x1f0_part_0089
    q19x1f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0092 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0093 : Tree := (.leaf [o19x936,o19x1016])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0094 : Tree := (.leaf [o19x1016,o19x1017])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0095 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0096 : Tree := (.split
    [o19x959,o19x843,o19x1007,o19x1002,o19x1008,o19x1012,o19x874,o19x1015] q19x1f0_part_0092
    q19x1f0_part_0093 q19x1f0_part_0094 q19x1f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0097 : Tree := (.leaf [o19x812,
   o19x959, o19x843])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0098 : Tree := (.leaf
    [o19x1006,o19x849,o19x1009,o19x875,o19x1014])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0099 : Tree := (.leaf [o19x959,o19x843,o19x1002])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0100 : Tree := (.leaf [o19x812,o19x849,o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0101 : Tree := (.split [o19x811, o19x763, o19x1003, o19x825,
    o19x832, o19x931, o19x836] q19x1f0_part_0097 q19x1f0_part_0098 q19x1f0_part_0099
    q19x1f0_part_0100)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0102 : Tree := (.split [o19x841, o19x883, o19x764, o19x765,
    o19x817, o19x985, o19x819, o19x822,
   o19x847, o19x986, o19x987, o19x988, o19x989, o19x851, o19x990, o19x853, o19x772, o19x773,
   o19x774, o19x826, o19x827, o19x776, o19x991, o19x992, o19x782, o19x993, o19x994, o19x995,
   o19x887, o19x786, o19x789, o19x838, o19x996, o19x997, o19x998, o19x916, o19x863, o19x999,
   o19x803, o19x804, o19x1000, o19x1001, o19x806] q19x1f0_part_0086 q19x1f0_part_0091
    q19x1f0_part_0096 q19x1f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0103 : Tree := (.leaf [o19x1030, o19x773, o19x998])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0104 : Tree := (.leaf [o19x957])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0105 : Tree := (.leaf [o19x1030])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0106 : Tree := (.leaf [o19x849])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0107 : Tree := (.split [o19x764, o19x1026, o19x986, o19x826,
    o19x1027, o19x1028, o19x804, o19x1029] q19x1f0_part_0103 q19x1f0_part_0104 q19x1f0_part_0105
    q19x1f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0109 : Tree := (.leaf [o19x945])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0111 : Tree := (.leaf [o19x1031])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0112 : Tree := (.split [o19x957,o19x1030] q19x1f0_part_0108
    q19x1f0_part_0109 q19x1f0_part_0110 q19x1f0_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0114 : Tree := (.leaf [o19x998])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0115 : Tree := (.leaf [o19x934])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0117 : Tree := (.split [o19x957,o19x1030] q19x1f0_part_0113
    q19x1f0_part_0114 q19x1f0_part_0115 q19x1f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0118 : Tree := (.leaf [o19x986,o19x849,o19x773])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0119 : Tree := (.leaf [o19x957,o19x1031])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0120 : Tree := (.leaf [o19x957,o19x1030])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0121 : Tree := (.leaf [o19x894,o19x986,o19x849,o19x773])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0122 : Tree := (.split
    [o19x933,o19x764,o19x767,o19x1032,o19x826] q19x1f0_part_0118 q19x1f0_part_0119 q19x1f0_part_0120
    q19x1f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0123 : Tree := (.split [o19x1018, o19x883, o19x935, o19x763,
    o19x893, o19x936, o19x819, o19x1002, o19x946,
   o19x847, o19x895, o19x1019, o19x851, o19x853, o19x939, o19x1020, o19x931, o19x1021, o19x1022,
   o19x1023, o19x1024, o19x916, o19x955, o19x874, o19x875, o19x1013, o19x880, o19x956, o19x1025]
    q19x1f0_part_0107 q19x1f0_part_0112 q19x1f0_part_0117 q19x1f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0124 : Tree := (.leaf [o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0125 : Tree := (.leaf [o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0126 : Tree := (.leaf [o19x1036,o19x1037])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0127 : Tree := (.leaf [o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0128 : Tree := (.split [o19x817, o19x822, o19x1035, o19x995,
    o19x998, o19x804] q19x1f0_part_0124 q19x1f0_part_0125 q19x1f0_part_0126 q19x1f0_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0129 : Tree := (.leaf [o19x1018,o19x957,o19x998])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0130 : Tree := (.leaf
    [o19x934,o19x1036,o19x1035,o19x1037,o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0131 : Tree := (.leaf [o19x1018,o19x957])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0132 : Tree := (.leaf
    [o19x934,o19x1036,o19x1035,o19x1037,o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0133 : Tree := (.leaf [o19x1035,o19x1024])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0134 : Tree := (.split [o19x817,o19x822,o19x995,o19x998]
    q19x1f0_part_0130 q19x1f0_part_0131 q19x1f0_part_0132 q19x1f0_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0135 : Tree := (.leaf [o19x764,o19x995,o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0136 : Tree := (.leaf [o19x1018,o19x1024])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0137 : Tree := (.leaf [o19x995,o19x1024])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0138 : Tree := (.leaf [o19x764,o19x995,o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0139 : Tree := (.split [o19x817,o19x822,o19x851,o19x998]
    q19x1f0_part_0135 q19x1f0_part_0136 q19x1f0_part_0137 q19x1f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0140 : Tree := (.split [o19x959, o19x1006, o19x1007, o19x883,
    o19x765, o19x985, o19x936, o19x819, o19x1002,
   o19x1026, o19x1016, o19x847, o19x986, o19x1033, o19x1008, o19x989, o19x990, o19x853, o19x772,
   o19x1034, o19x1020, o19x991, o19x993, o19x994, o19x931, o19x1022, o19x996, o19x1012, o19x874,
   o19x1000] q19x1f0_part_0128 q19x1f0_part_0129 q19x1f0_part_0134 q19x1f0_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0141 : Tree := (.leaf [o19x845, o19x841, o19x1003, o19x995,
    o19x865])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0142 : Tree := (.leaf
    [o19x935,o19x985,o19x986,o19x1009,o19x909,o19x865,o19x1043])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0143 : Tree := (.leaf
    [o19x935,o19x985,o19x1009,o19x1003,o19x832,o19x995,o19x887,o19x1014])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0144 : Tree := (.leaf [o19x845,o19x935,o19x821,o19x865])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0145 : Tree := (.split [o19x811, o19x883, o19x817, o19x822,
    o19x852,
   o19x772, o19x773, o19x827, o19x993, o19x931, o19x872, o19x838, o19x861, o19x1042, o19x868,
   o19x803, o19x1001] q19x1f0_part_0141 q19x1f0_part_0142 q19x1f0_part_0143 q19x1f0_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0146 : Tree := (.leaf [o19x894, o19x822])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0147 : Tree := (.leaf [o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0149 : Tree := (.leaf [o19x923])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0150 : Tree := (.split [o19x1018, o19x883, o19x935, o19x767,
    o19x936, o19x819, o19x846, o19x895, o19x896,
   o19x773, o19x939, o19x931, o19x910, o19x1042] q19x1f0_part_0146 q19x1f0_part_0147
    q19x1f0_part_0148 q19x1f0_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0151 : Tree := (.leaf [o19x811, o19x1006, o19x995, o19x887,
   o19x803])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0152 : Tree := (.leaf [o19x1018,o19x1002,o19x939])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0153 : Tree := (.leaf
    [o19x811,o19x1006,o19x1007,o19x1002,o19x1026,o19x887])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0154 : Tree := (.leaf [o19x811,o19x939])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0155 : Tree := (.split [o19x883, o19x935, o19x817, o19x985,
    o19x936, o19x819, o19x822, o19x986, o19x989,
   o19x990, o19x1009, o19x773, o19x1020, o19x992, o19x993, o19x931, o19x872, o19x904, o19x1044,
   o19x909, o19x1042, o19x1001, o19x1014, o19x1025] q19x1f0_part_0151 q19x1f0_part_0152
    q19x1f0_part_0153 q19x1f0_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0156 : Tree := (.leaf [o19x811, o19x845, o19x772, o19x827,
    o19x868])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0157 : Tree := (.leaf [o19x1018,o19x923,o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0158 : Tree := (.leaf
    [o19x936,o19x770,o19x1020,o19x993,o19x931,o19x1044,o19x803,o19x1001])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0159 : Tree := (.leaf [o19x845,o19x770,o19x772,o19x902])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0160 : Tree := (.split [o19x935, o19x766, o19x817, o19x767,
    o19x894, o19x821, o19x822, o19x846, o19x852,
   o19x856, o19x872, o19x873, o19x909, o19x789, o19x859, o19x861, o19x862, o19x865, o19x1043,
   o19x880] q19x1f0_part_0156 q19x1f0_part_0157 q19x1f0_part_0158 q19x1f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0161 : Tree := (.split [o19x762, o19x763, o19x764, o19x765,
    o19x847, o19x849, o19x851, o19x853, o19x898,
   o19x774, o19x826, o19x775, o19x776, o19x900, o19x786, o19x1038, o19x1039, o19x1027, o19x858,
   o19x913, o19x1040, o19x796, o19x916, o19x863, o19x955, o19x804, o19x874, o19x875, o19x1041,
   o19x1029, o19x806, o19x879, o19x882] q19x1f0_part_0145 q19x1f0_part_0150 q19x1f0_part_0155
    q19x1f0_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0162 : Tree := (.split [o19x844, o19x761, o19x877, o19x971,
    o19x768, o19x823, o19x848, o19x952, o19x769,
   o19x854, o19x889, o19x972, o19x857, o19x829, o19x973, o19x953, o19x974, o19x975, o19x783,
   o19x976, o19x785, o19x977, o19x978, o19x788, o19x979, o19x860, o19x980, o19x870, o19x795,
   o19x981, o19x982, o19x864, o19x798, o19x866, o19x867, o19x983, o19x799, o19x805, o19x984,
   o19x920] q19x1f0_part_0102 q19x1f0_part_0123 q19x1f0_part_0140 q19x1f0_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0163 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0164 : Tree := (.leaf [o19x932])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0165 : Tree := (.leaf [o19x811])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0166 : Tree := (.leaf [o19x1076,o19x1077])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0167 : Tree := (.split [o19x812, o19x840, o19x969, o19x764,
   o19x1074, o19x1075, o19x834] q19x1f0_part_0163 q19x1f0_part_0164 q19x1f0_part_0165
    q19x1f0_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0168 : Tree := (.leaf [o19x812, o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0169 : Tree := (.leaf [o19x1074,o19x941,o19x848,o19x882])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0170 : Tree := (.leaf [o19x812,o19x848])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0171 : Tree := (.leaf [o19x969,o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0172 : Tree := (.split [o19x1078, o19x1079, o19x1080,
    o19x1081, o19x828, o19x1082, o19x1083, o19x1084, o19x874,
   o19x875, o19x1085, o19x1086] q19x1f0_part_0168 q19x1f0_part_0169 q19x1f0_part_0170
    q19x1f0_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0173 : Tree := (.leaf [o19x811,
   o19x840, o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0174 : Tree := (.leaf
    [o19x1078,o19x848,o19x1080,o19x874,o19x1086])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0175 : Tree := (.leaf [o19x811,o19x848,o19x835])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0176 : Tree := (.leaf [o19x840,o19x969,o19x1074])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0177 : Tree := (.split [o19x812, o19x764, o19x1075, o19x828,
    o19x830, o19x932, o19x834] q19x1f0_part_0173 q19x1f0_part_0174 q19x1f0_part_0175
    q19x1f0_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0178 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0179 : Tree := (.leaf [o19x941,o19x1088])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0180 : Tree := (.leaf [o19x812])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0181 : Tree := (.leaf [o19x1088,o19x1089])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0182 : Tree := (.split
    [o19x840,o19x969,o19x1079,o19x1074,o19x1081,o19x1083,o19x875,o19x1087] q19x1f0_part_0178
    q19x1f0_part_0179 q19x1f0_part_0180 q19x1f0_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0183 : Tree := (.split [o19x842, o19x888, o19x763, o19x766,
    o19x1058, o19x818, o19x820, o19x821,
   o19x846, o19x1059, o19x851, o19x770, o19x1060, o19x1061, o19x1062, o19x853, o19x1063, o19x824,
   o19x774, o19x889, o19x775, o19x776, o19x829, o19x1064, o19x779, o19x1065, o19x1066, o19x1067,
   o19x785, o19x892, o19x910, o19x858, o19x1068, o19x1069, o19x1070, o19x1071, o19x793, o19x794,
   o19x797, o19x839, o19x1072, o19x1073, o19x809] q19x1f0_part_0167 q19x1f0_part_0172
    q19x1f0_part_0177 q19x1f0_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0184 : Tree := (.leaf [o19x1102, o19x775, o19x1070])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0185 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0186 : Tree := (.leaf [o19x848])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0187 : Tree := (.leaf [o19x1102])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0188 : Tree := (.split [o19x763, o19x1098, o19x1059, o19x829,
    o19x794, o19x1099, o19x1100,
   o19x1101] q19x1f0_part_0184 q19x1f0_part_0185 q19x1f0_part_0186 q19x1f0_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0190 : Tree := (.leaf [o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0191 : Tree := (.leaf [o19x1103])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0193 : Tree := (.split [o19x967,o19x1102] q19x1f0_part_0189
    q19x1f0_part_0190 q19x1f0_part_0191 q19x1f0_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0194 : Tree := (.leaf [o19x848,o19x1059,o19x775])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0195 : Tree := (.leaf [o19x967,o19x1103])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0196 : Tree := (.leaf [o19x893,o19x848,o19x1059,o19x775])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0197 : Tree := (.leaf [o19x967,o19x1102])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0198 : Tree := (.split
    [o19x763,o19x934,o19x768,o19x1104,o19x829] q19x1f0_part_0194 q19x1f0_part_0195 q19x1f0_part_0196
    q19x1f0_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0200 : Tree := (.leaf [o19x1070])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0202 : Tree := (.leaf [o19x933])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0203 : Tree := (.split [o19x967,o19x1102] q19x1f0_part_0199
    q19x1f0_part_0200 q19x1f0_part_0201 q19x1f0_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0204 : Tree := (.split [o19x921, o19x888, o19x940, o19x764,
    o19x1074, o19x1090, o19x894, o19x941, o19x820,
   o19x846, o19x1091, o19x896, o19x851, o19x853, o19x1092, o19x944, o19x932, o19x910, o19x964,
   o19x1093, o19x1094, o19x1095, o19x1096, o19x874, o19x875, o19x966, o19x1085, o19x882,
   o19x1097] q19x1f0_part_0188 q19x1f0_part_0193 q19x1f0_part_0198 q19x1f0_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0205 : Tree := (.leaf [o19x844, o19x842, o19x1075, o19x1067,
    o19x860])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0206 : Tree := (.leaf
    [o19x940,o19x1058,o19x1059,o19x1080,o19x907,o19x860,o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0207 : Tree := (.leaf [o19x844,o19x940,o19x822,o19x860])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0208 : Tree := (.leaf
    [o19x940,o19x1058,o19x1080,o19x1075,o19x830,o19x1067,o19x892,o19x1086])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0209 : Tree := (.split [o19x812, o19x888, o19x818, o19x821,
    o19x850,
   o19x770, o19x824, o19x775, o19x1065, o19x932, o19x873, o19x793, o19x866, o19x1110, o19x869,
   o19x839, o19x1072] q19x1f0_part_0205 q19x1f0_part_0206 q19x1f0_part_0207 q19x1f0_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0210 : Tree := (.leaf [o19x893, o19x821])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0211 : Tree := (.leaf [o19x893])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0212 : Tree := (.leaf [o19x922])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0214 : Tree := (.split [o19x921, o19x888, o19x940, o19x768,
    o19x941, o19x820, o19x847, o19x895, o19x896,
   o19x775, o19x944, o19x932, o19x916, o19x1110] q19x1f0_part_0210 q19x1f0_part_0211
    q19x1f0_part_0212 q19x1f0_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0215 : Tree := (.leaf [o19x812, o19x844, o19x770, o19x824,
    o19x869])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0216 : Tree := (.leaf [o19x921,o19x922,o19x941])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0217 : Tree := (.leaf [o19x844,o19x770,o19x772,o19x904])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0218 : Tree := (.leaf
    [o19x941,o19x772,o19x1092,o19x1065,o19x932,o19x1112,o19x793,o19x1072])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0219 : Tree := (.split [o19x940, o19x765, o19x818, o19x893,
    o19x768, o19x821, o19x822, o19x847, o19x850,
   o19x854, o19x872, o19x873, o19x907, o19x860, o19x1111, o19x797, o19x864, o19x866, o19x867,
   o19x805, o19x882] q19x1f0_part_0215 q19x1f0_part_0216 q19x1f0_part_0217 q19x1f0_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0220 : Tree := (.leaf [o19x812, o19x1078, o19x1067, o19x892,
   o19x793])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0221 : Tree := (.leaf [o19x921,o19x1074,o19x944])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0222 : Tree := (.leaf [o19x812,o19x944])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0223 : Tree := (.leaf
    [o19x812,o19x1078,o19x1079,o19x1074,o19x1098,o19x892])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0224 : Tree := (.split [o19x888, o19x940, o19x1058, o19x818,
    o19x941, o19x820, o19x821, o19x1059, o19x1080,
   o19x1062, o19x1063, o19x1092, o19x775, o19x1064, o19x1065, o19x932, o19x1112, o19x873,
   o19x907, o19x1110, o19x1072, o19x1086, o19x1097] q19x1f0_part_0220 q19x1f0_part_0221
    q19x1f0_part_0222 q19x1f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0225 : Tree := (.split [o19x761, o19x763, o19x764, o19x766,
    o19x846, o19x848, o19x851, o19x853, o19x773,
   o19x774, o19x899, o19x776, o19x829, o19x901, o19x785, o19x1105, o19x1106, o19x910, o19x858,
   o19x964, o19x794, o19x1099, o19x863, o19x1107, o19x1108, o19x802, o19x874, o19x1109, o19x1101,
   o19x875, o19x880, o19x809, o19x881] q19x1f0_part_0209 q19x1f0_part_0214 q19x1f0_part_0219
    q19x1f0_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0226 : Tree := (.leaf [o19x853])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0227 : Tree := (.leaf [o19x853])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0228 : Tree := (.leaf [o19x853])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0229 : Tree := (.leaf [o19x1117,o19x1118])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0230 : Tree := (.split [o19x818, o19x821, o19x1116, o19x1067,
   o19x1070, o19x794] q19x1f0_part_0226 q19x1f0_part_0227 q19x1f0_part_0228 q19x1f0_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0231 : Tree := (.leaf [o19x921,o19x967,o19x1070])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0232 : Tree := (.leaf [o19x763,o19x1067,o19x794])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0233 : Tree := (.leaf [o19x921,o19x1093])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0234 : Tree := (.leaf [o19x763,o19x1067,o19x794])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0235 : Tree := (.leaf [o19x1067,o19x1093])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0236 : Tree := (.split [o19x818,o19x821,o19x853,o19x1070]
    q19x1f0_part_0232 q19x1f0_part_0233 q19x1f0_part_0234 q19x1f0_part_0235)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0237 : Tree := (.leaf
    [o19x933,o19x1117,o19x1116,o19x1118,o19x794])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0238 : Tree := (.leaf [o19x921,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0239 : Tree := (.leaf [o19x1116,o19x1093])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0240 : Tree := (.leaf
    [o19x933,o19x1117,o19x1116,o19x1118,o19x794])
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0241 : Tree := (.split [o19x818,o19x821,o19x1067,o19x1070]
    q19x1f0_part_0237 q19x1f0_part_0238 q19x1f0_part_0239 q19x1f0_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0242 : Tree := (.split [o19x969, o19x1078, o19x1079, o19x888,
    o19x766, o19x1058, o19x1074, o19x1098, o19x941,
   o19x820, o19x1088, o19x846, o19x1059, o19x1080, o19x851, o19x770, o19x1113, o19x1062,
   o19x1081, o19x1063, o19x1114, o19x1115, o19x1092, o19x1065, o19x932, o19x1066, o19x1068,
   o19x1083, o19x1095, o19x875, o19x1073] q19x1f0_part_0230 q19x1f0_part_0231 q19x1f0_part_0236
    q19x1f0_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0243 : Tree := (.split [o19x845, o19x876, o19x762, o19x1045,
    o19x767, o19x1046, o19x849, o19x771, o19x852,
   o19x855, o19x972, o19x826, o19x856, o19x973, o19x884, o19x1047, o19x963, o19x1048, o19x784,
   o19x1049, o19x1050, o19x786, o19x1051, o19x787, o19x859, o19x980, o19x861, o19x862, o19x1052,
   o19x792, o19x1053, o19x1054, o19x865, o19x871, o19x1055, o19x928, o19x1056, o19x808, o19x1057,
   o19x918] q19x1f0_part_0183 q19x1f0_part_0204 q19x1f0_part_0225 q19x1f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q19x1f0_part_0244 : Tree := (.split [] q19x1f0_part_0044 q19x1f0_part_0081
    q19x1f0_part_0162 q19x1f0_part_0243)

/-- Generated certificate tree. -/
noncomputable def q19x1f0 : Tree := q19x1f0_part_0244
theorem okq19x1f0 : (covered 19 dirs19 (0, 4, 4) (1, 0, 0) (0, 1, 1) q19x1f0 |||
  (sunMask% [
      "cz38/4z46/2z18/8z53/6z275/812z19/9z12/8z82/8z19/4z148/9z33/8z193/2z87/1z59/6z3",
      "9/1024z27/24z11/2z67/4z60/1z143/14221000240002z19/8z14/1z50/500000004z20/86z14",
      "/2z49/4z43/104000004z11/1z30/1z45/4z17/1018z28/8z54/8z19/208z14/1z113/404z27/1",
      "z289/200001z138/14z81/224z11/2z50/9204z16/1204000000004z23/191z15/244008z126/1",
      "010000007z15/41000000002z11/2z47/5000000001z30/80300000006z23/4z43/c0000004z11",
      "4/4z23/48z88/10000008z88/2z12/408z139/200020000000bz29/9z151/2z36/41000008z11/",
      "8000000002z38/4000000004z59/c00010002000180006z37/1z40/800002z54/4z13/8z66/1z1",
      "03/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
