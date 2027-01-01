/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x1f0` for the tripleq17x1face0 case. -/
noncomputable def q17x1f0_part_0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0001 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0002 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0003 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0004 : Tree := (.split [o17x810, o17x811] q17x1f0_part_0000
    q17x1f0_part_0001 q17x1f0_part_0002 q17x1f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0005 : Tree := (.leaf [o17x812,o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0006 : Tree := (.leaf [o17x815,o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0007 : Tree := (.leaf [o17x810,o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0008 : Tree := (.split [o17x777, o17x778, o17x779, o17x780,
    o17x781, o17x782, o17x783, o17x784, o17x785,
    o17x786, o17x787, o17x788, o17x789, o17x790, o17x791, o17x792, o17x793, o17x794, o17x795,
    o17x796, o17x797, o17x798, o17x799, o17x800, o17x801, o17x802, o17x803, o17x804, o17x805,
    o17x806, o17x807, o17x808, o17x809] q17x1f0_part_0004 q17x1f0_part_0005 q17x1f0_part_0006
    q17x1f0_part_0007)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0013 : Tree := (.split [o17x777, o17x778, o17x785, o17x788,
   o17x792, o17x795, o17x828, o17x829, o17x830, o17x808, o17x831, o17x809] q17x1f0_part_0009
    q17x1f0_part_0010 q17x1f0_part_0011 q17x1f0_part_0012)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0014 : Tree := (.leaf [o17x777, o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0015 : Tree := (.leaf [o17x838,o17x839,o17x840,o17x841])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0016 : Tree := (.leaf [o17x777,o17x839,o17x842,o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0017 : Tree := (.leaf [o17x777,o17x838,o17x785,o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0018 : Tree := (.split [o17x788, o17x789, o17x828, o17x829,
    o17x832, o17x833, o17x834, o17x835, o17x836,
   o17x837] q17x1f0_part_0014 q17x1f0_part_0015 q17x1f0_part_0016 q17x1f0_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0019 : Tree := (.leaf [o17x792,o17x828,o17x808])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0020 : Tree := (.leaf [o17x836,o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0021 : Tree := (.leaf [o17x836,o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0022 : Tree := (.leaf [o17x828,o17x836])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0023 : Tree := (.split
    [o17x777,o17x778,o17x839,o17x785,o17x789,o17x829] q17x1f0_part_0019 q17x1f0_part_0020
    q17x1f0_part_0021 q17x1f0_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0024 : Tree := (.leaf [o17x795,o17x829,o17x809])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0025 : Tree := (.leaf [o17x837,o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0026 : Tree := (.leaf [o17x829,o17x837])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0027 : Tree := (.leaf [o17x837,o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0028 : Tree := (.split
    [o17x777,o17x778,o17x838,o17x785,o17x788,o17x828] q17x1f0_part_0024 q17x1f0_part_0025
    q17x1f0_part_0026 q17x1f0_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0029 : Tree := (.split [o17x812, o17x813, o17x783, o17x784,
    o17x786, o17x787, o17x796, o17x797, o17x816,
   o17x817, o17x818, o17x819, o17x798, o17x799, o17x800, o17x801, o17x820, o17x821, o17x822,
   o17x823, o17x824, o17x825, o17x826, o17x827] q17x1f0_part_0013 q17x1f0_part_0018
    q17x1f0_part_0023 q17x1f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0030 : Tree := (.leaf [o17x815, o17x847, o17x783, o17x843])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0031 : Tree := (.leaf [o17x815,o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0032 : Tree := (.leaf [o17x815,o17x847,o17x848,o17x849])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0033 : Tree := (.leaf
    [o17x813,o17x782,o17x788,o17x795,o17x799])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0034 : Tree := (.split [o17x777, o17x778, o17x812, o17x814,
    o17x779, o17x784, o17x785, o17x786, o17x787,
   o17x789, o17x794, o17x829, o17x798, o17x845, o17x801, o17x804, o17x846, o17x824]
    q17x1f0_part_0030 q17x1f0_part_0031 q17x1f0_part_0032 q17x1f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0035 : Tree := (.leaf [o17x810, o17x814, o17x784, o17x844])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0036 : Tree := (.leaf [o17x810,o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0037 : Tree := (.leaf
    [o17x812,o17x781,o17x789,o17x792,o17x801])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0038 : Tree := (.leaf [o17x810,o17x814,o17x853,o17x854])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0039 : Tree := (.split [o17x777, o17x778, o17x813, o17x847,
    o17x780, o17x783, o17x785, o17x786, o17x787,
   o17x788, o17x791, o17x828, o17x850, o17x851, o17x800, o17x852, o17x802, o17x823]
    q17x1f0_part_0035 q17x1f0_part_0036 q17x1f0_part_0037 q17x1f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0040 : Tree := (.split [o17x739, o17x740, o17x741, o17x742,
    o17x743, o17x744, o17x745, o17x746,
    o17x747, o17x748, o17x749, o17x750, o17x751, o17x752, o17x753, o17x754, o17x755, o17x756,
    o17x757, o17x758, o17x759, o17x760, o17x761, o17x762, o17x763, o17x764, o17x765, o17x766,
    o17x767, o17x768, o17x769, o17x770, o17x771, o17x772, o17x773, o17x774, o17x775, o17x776]
    q17x1f0_part_0008 q17x1f0_part_0029 q17x1f0_part_0034 q17x1f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0041 : Tree := (.leaf [o17x838, o17x839, o17x796, o17x797,
    o17x748, o17x750])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0042 : Tree := (.leaf
    [o17x812,o17x813,o17x838,o17x839,o17x892,o17x893])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0045 : Tree := (.leaf [o17x895])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0046 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0047 : Tree := (.split
    [o17x812,o17x839,o17x796,o17x797,o17x748,o17x894] q17x1f0_part_0043 q17x1f0_part_0044
    q17x1f0_part_0045 q17x1f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0050 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0051 : Tree := (.leaf [o17x897])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0052 : Tree := (.split
    [o17x813,o17x838,o17x796,o17x797,o17x750,o17x896] q17x1f0_part_0048 q17x1f0_part_0049
    q17x1f0_part_0050 q17x1f0_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0053 : Tree := (.split [o17x877, o17x739, o17x878, o17x740,
   o17x879, o17x880, o17x881, o17x882, o17x883, o17x743, o17x744, o17x884, o17x885, o17x886,
   o17x887, o17x768, o17x888, o17x889, o17x773, o17x826, o17x827, o17x890, o17x891]
    q17x1f0_part_0041 q17x1f0_part_0042 q17x1f0_part_0047 q17x1f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0054 : Tree := (.leaf [o17x898, o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0055 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0056 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0057 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0058 : Tree := (.split [o17x877, o17x812, o17x813, o17x739,
    o17x838, o17x740, o17x839, o17x880, o17x882,
   o17x892, o17x893] q17x1f0_part_0054 q17x1f0_part_0055 q17x1f0_part_0056 q17x1f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0059 : Tree := (.leaf [o17x879, o17x797, o17x908])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0060 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0061 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0062 : Tree := (.leaf
    [o17x879,o17x797,o17x827,o17x909,o17x891])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0063 : Tree := (.split [o17x895, o17x880] q17x1f0_part_0059
    q17x1f0_part_0060 q17x1f0_part_0061 q17x1f0_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0064 : Tree := (.leaf [o17x901,o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0065 : Tree := (.leaf [o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0066 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0067 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0068 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0069 : Tree := (.split [o17x901] q17x1f0_part_0065
    q17x1f0_part_0066 q17x1f0_part_0067 q17x1f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0070 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0071 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0072 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0073 : Tree := (.leaf [o17x838])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0074 : Tree := (.split [o17x813,o17x909,o17x892,o17x891]
    q17x1f0_part_0070 q17x1f0_part_0071 q17x1f0_part_0072 q17x1f0_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0075 : Tree := (.split [o17x877, o17x812, o17x739, o17x740,
    o17x839, o17x882, o17x883, o17x743, o17x902,
   o17x748, o17x833, o17x885, o17x903, o17x904, o17x887, o17x768, o17x894, o17x905, o17x906,
   o17x890, o17x907, o17x893] q17x1f0_part_0063 q17x1f0_part_0064 q17x1f0_part_0069
    q17x1f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0076 : Tree := (.leaf [o17x878, o17x796, o17x917])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0077 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0078 : Tree := (.leaf
    [o17x878,o17x796,o17x826,o17x890,o17x918])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0079 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0080 : Tree := (.split [o17x897, o17x882] q17x1f0_part_0076
    q17x1f0_part_0077 q17x1f0_part_0078 q17x1f0_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0081 : Tree := (.leaf [o17x900,o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0082 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0083 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0084 : Tree := (.leaf [o17x839])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0085 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0086 : Tree := (.split [o17x812,o17x890,o17x893,o17x918]
    q17x1f0_part_0082 q17x1f0_part_0083 q17x1f0_part_0084 q17x1f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0087 : Tree := (.leaf [o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0088 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0089 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0090 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0091 : Tree := (.split [o17x900] q17x1f0_part_0087
    q17x1f0_part_0088 q17x1f0_part_0089 q17x1f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0092 : Tree := (.split [o17x877, o17x813, o17x739, o17x838,
    o17x740, o17x880, o17x881, o17x744, o17x911,
   o17x750, o17x832, o17x884, o17x912, o17x913, o17x889, o17x773, o17x896, o17x914, o17x915,
   o17x892, o17x891, o17x916] q17x1f0_part_0080 q17x1f0_part_0081 q17x1f0_part_0086
    q17x1f0_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0093 : Tree := (.split [o17x783, o17x784, o17x853, o17x848,
    o17x855, o17x856, o17x857, o17x858, o17x747,
   o17x749, o17x798, o17x859, o17x860, o17x800, o17x861, o17x862, o17x852, o17x846, o17x863,
   o17x864, o17x763, o17x865, o17x866, o17x867, o17x868, o17x769, o17x869, o17x870, o17x871,
   o17x872, o17x873, o17x874, o17x875, o17x876] q17x1f0_part_0053 q17x1f0_part_0058
    q17x1f0_part_0075 q17x1f0_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0094 : Tree := (.leaf [o17x777, o17x898, o17x815, o17x746,
    o17x937, o17x938, o17x939])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0095 : Tree := (.leaf [o17x777, o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0096 : Tree := (.leaf [o17x783,o17x853,o17x859,o17x953])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0097 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0098 : Tree := (.leaf
    [o17x777,o17x783,o17x853,o17x746,o17x859])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0099 : Tree := (.split [o17x940, o17x941, o17x942, o17x943,
    o17x818, o17x944, o17x945, o17x885, o17x863,
   o17x946, o17x947, o17x764, o17x948, o17x949, o17x868, o17x950, o17x951, o17x952]
    q17x1f0_part_0095 q17x1f0_part_0096 q17x1f0_part_0097 q17x1f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0100 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0101 : Tree := (.leaf [o17x955])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0102 : Tree := (.leaf [o17x956,o17x957])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0103 : Tree := (.leaf [o17x777])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0104 : Tree := (.split [o17x898, o17x815, o17x941, o17x954,
    o17x942, o17x804, o17x945, o17x885, o17x938,
   o17x764] q17x1f0_part_0100 q17x1f0_part_0101 q17x1f0_part_0102 q17x1f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0105 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0106 : Tree := (.leaf [o17x783,o17x750,o17x837])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0107 : Tree := (.leaf [o17x898])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0108 : Tree := (.leaf [o17x783,o17x954,o17x799,o17x961])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0109 : Tree := (.split [o17x777, o17x787, o17x746, o17x958,
    o17x959, o17x943, o17x818, o17x804, o17x945,
   o17x885, o17x960, o17x868, o17x768] q17x1f0_part_0105 q17x1f0_part_0106 q17x1f0_part_0107
    q17x1f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0110 : Tree := (.split [o17x814, o17x784, o17x842, o17x786,
    o17x741, o17x742, o17x789, o17x794, o17x744,
   o17x745, o17x797, o17x929, o17x798, o17x751, o17x756, o17x930, o17x849, o17x931, o17x932,
   o17x933, o17x934, o17x935, o17x826, o17x908, o17x827, o17x775, o17x843, o17x936]
    q17x1f0_part_0094 q17x1f0_part_0099 q17x1f0_part_0104 q17x1f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0111 : Tree := (.leaf [o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0112 : Tree := (.leaf [o17x901,o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0113 : Tree := (.leaf [o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0114 : Tree := (.leaf [o17x751])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0115 : Tree := (.split [o17x784, o17x970, o17x971, o17x797,
    o17x944,
   o17x951, o17x972] q17x1f0_part_0111 q17x1f0_part_0112 q17x1f0_part_0113 q17x1f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0116 : Tree := (.leaf [o17x901,o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0117 : Tree := (.leaf [o17x901,o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0118 : Tree := (.leaf [o17x971,o17x972])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0119 : Tree := (.leaf [o17x901])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0120 : Tree := (.leaf [o17x901,o17x910])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0121 : Tree := (.leaf [o17x880,o17x974,o17x972])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0122 : Tree := (.split
    [o17x784,o17x797,o17x956,o17x973,o17x949] q17x1f0_part_0118 q17x1f0_part_0119 q17x1f0_part_0120
    q17x1f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0123 : Tree := (.split [o17x962, o17x783, o17x853, o17x848,
    o17x895, o17x963, o17x882, o17x857, o17x858,
   o17x942, o17x902, o17x943, o17x859, o17x860, o17x861, o17x964, o17x945, o17x885, o17x763,
   o17x965, o17x887, o17x868, o17x931, o17x953, o17x966, o17x967, o17x935, o17x826, o17x968,
   o17x969, o17x827, o17x907, o17x893] q17x1f0_part_0115 q17x1f0_part_0116 q17x1f0_part_0117
    q17x1f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0124 : Tree := (.leaf [o17x957])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0125 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0126 : Tree := (.leaf [o17x957])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0128 : Tree := (.split [o17x842, o17x932] q17x1f0_part_0124
    q17x1f0_part_0125 q17x1f0_part_0126 q17x1f0_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0129 : Tree := (.leaf [o17x962,o17x901,o17x783])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0130 : Tree := (.leaf [o17x957])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0131 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0132 : Tree := (.leaf [o17x957])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0133 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0134 : Tree := (.split [o17x783,o17x842] q17x1f0_part_0130
    q17x1f0_part_0131 q17x1f0_part_0132 q17x1f0_part_0133)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0136 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0139 : Tree := (.split [o17x783,o17x842] q17x1f0_part_0135
    q17x1f0_part_0136 q17x1f0_part_0137 q17x1f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0140 : Tree := (.split [o17x898, o17x940, o17x941, o17x789,
    o17x895, o17x963, o17x970, o17x882, o17x971,
   o17x745, o17x797, o17x975, o17x955, o17x942, o17x929, o17x943, o17x861, o17x976, o17x945,
   o17x885, o17x756, o17x930, o17x977, o17x764, o17x965, o17x931, o17x953, o17x966, o17x978,
   o17x950, o17x934, o17x935, o17x969, o17x979] q17x1f0_part_0128 q17x1f0_part_0129
    q17x1f0_part_0134 q17x1f0_part_0139)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0141 : Tree := (.leaf [o17x813, o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0142 : Tree := (.leaf [o17x853,o17x945,o17x887,o17x935])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0143 : Tree := (.leaf
    [o17x814,o17x853,o17x945,o17x935,o17x972])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0144 : Tree := (.leaf [o17x813])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0145 : Tree := (.split [o17x777, o17x842, o17x786, o17x959,
    o17x750, o17x799, o17x752, o17x804, o17x756, o17x821,
   o17x908] q17x1f0_part_0141 q17x1f0_part_0142 q17x1f0_part_0143 q17x1f0_part_0144)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0146 : Tree := (.leaf [o17x895,
   o17x963, o17x755, o17x935, o17x775])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0147 : Tree := (.leaf [o17x895,o17x963,o17x935])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0148 : Tree := (.leaf [o17x895,o17x755,o17x935,o17x972])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0149 : Tree := (.leaf [o17x879,o17x881,o17x796])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0150 : Tree := (.split [o17x962, o17x853, o17x858, o17x949,
    o17x887, o17x908, o17x893] q17x1f0_part_0146 q17x1f0_part_0147 q17x1f0_part_0148
    q17x1f0_part_0149)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0151 : Tree := (.leaf [o17x777, o17x814, o17x786, o17x746])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0152 : Tree := (.leaf [o17x962])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0153 : Tree := (.leaf [o17x777,o17x941,o17x814])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0154 : Tree := (.leaf [o17x777,o17x842,o17x786])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0155 : Tree := (.split [o17x853, o17x742, o17x840, o17x895,
    o17x963, o17x975, o17x942, o17x929, o17x755,
   o17x945, o17x756, o17x981, o17x887, o17x931, o17x935, o17x908, o17x775, o17x972]
    q17x1f0_part_0151 q17x1f0_part_0152 q17x1f0_part_0153 q17x1f0_part_0154)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0156 : Tree := (.leaf [o17x777, o17x813, o17x842])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0157 : Tree := (.leaf [o17x962,o17x879])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0158 : Tree := (.leaf [o17x945,o17x931])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0159 : Tree := (.leaf [o17x813,o17x787,o17x788])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0160 : Tree := (.split [o17x786, o17x853, o17x742, o17x840,
    o17x880, o17x796, o17x750, o17x799, o17x752,
   o17x755, o17x887, o17x982] q17x1f0_part_0156 q17x1f0_part_0157 q17x1f0_part_0158
    q17x1f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0161 : Tree := (.split [o17x740, o17x783, o17x784, o17x741,
    o17x789, o17x744, o17x797, o17x818, o17x798,
   o17x859, o17x751, o17x860, o17x800, o17x861, o17x862, o17x885, o17x863, o17x947, o17x864,
   o17x834, o17x960, o17x763, o17x764, o17x836, o17x868, o17x768, o17x769, o17x869, o17x837,
   o17x872, o17x951, o17x826, o17x968, o17x827, o17x980, o17x843, o17x979, o17x952]
    q17x1f0_part_0145 q17x1f0_part_0150 q17x1f0_part_0155 q17x1f0_part_0160)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0162 : Tree := (.split [o17x812, o17x739, o17x839, o17x920,
    o17x921, o17x883, o17x922, o17x923, o17x829,
   o17x743, o17x748, o17x817, o17x749, o17x924, o17x819, o17x845, o17x801, o17x833, o17x846,
   o17x925, o17x757, o17x926, o17x927, o17x865, o17x894, o17x771, o17x888, o17x928, o17x876]
    q17x1f0_part_0110 q17x1f0_part_0123 q17x1f0_part_0140 q17x1f0_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0163 : Tree := (.leaf [o17x778, o17x810, o17x899, o17x745,
    o17x998, o17x999, o17x1000])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0164 : Tree := (.leaf [o17x778, o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0165 : Tree := (.leaf [o17x784,o17x848,o17x861,o17x1013])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0166 : Tree := (.leaf
    [o17x778,o17x784,o17x848,o17x745,o17x861])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0167 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0168 : Tree := (.split [o17x1001, o17x1002, o17x1003,
    o17x817, o17x1004, o17x1005, o17x1006, o17x884, o17x841,
   o17x864, o17x1007, o17x1008, o17x770, o17x1009, o17x1010, o17x871, o17x1011, o17x1012]
    q17x1f0_part_0164 q17x1f0_part_0165 q17x1f0_part_0166 q17x1f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0169 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0170 : Tree := (.leaf [o17x784,o17x748,o17x836])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0171 : Tree := (.leaf [o17x784,o17x1017,o17x801,o17x1018])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0172 : Tree := (.leaf [o17x899])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0173 : Tree := (.split [o17x778, o17x786, o17x745, o17x1014,
    o17x1015, o17x1003, o17x817, o17x802, o17x1006,
   o17x884, o17x1016, o17x871, o17x773] q17x1f0_part_0169 q17x1f0_part_0170 q17x1f0_part_0171
    q17x1f0_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0174 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0175 : Tree := (.leaf [o17x1020])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0176 : Tree := (.leaf [o17x778])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0177 : Tree := (.leaf [o17x1021,o17x1022])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0178 : Tree := (.split [o17x810, o17x899, o17x1002, o17x1017,
    o17x1015, o17x802, o17x1006, o17x1019, o17x999,
   o17x770] q17x1f0_part_0174 q17x1f0_part_0175 q17x1f0_part_0176 q17x1f0_part_0177)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0179 : Tree := (.split [o17x847, o17x783, o17x785, o17x787,
    o17x741, o17x742, o17x788, o17x791, o17x743,
   o17x796, o17x746, o17x990, o17x800, o17x752, o17x754, o17x991, o17x854, o17x992, o17x993,
   o17x994, o17x995, o17x996, o17x917, o17x826, o17x827, o17x776, o17x844, o17x997]
    q17x1f0_part_0163 q17x1f0_part_0168 q17x1f0_part_0173 q17x1f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0180 : Tree := (.leaf [o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0181 : Tree := (.leaf [o17x900,o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0182 : Tree := (.leaf [o17x752])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0183 : Tree := (.leaf [o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0184 : Tree := (.split [o17x783, o17x1029, o17x1030, o17x796,
   o17x1005, o17x1011, o17x1031] q17x1f0_part_0180 q17x1f0_part_0181 q17x1f0_part_0182
    q17x1f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0185 : Tree := (.leaf [o17x900,o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0186 : Tree := (.leaf [o17x1030,o17x1031])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0187 : Tree := (.leaf [o17x900])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0188 : Tree := (.leaf [o17x882,o17x1033,o17x1031])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0189 : Tree := (.leaf [o17x900,o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0190 : Tree := (.split
    [o17x783,o17x796,o17x1021,o17x1032,o17x1010] q17x1f0_part_0186 q17x1f0_part_0187
    q17x1f0_part_0188 q17x1f0_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0191 : Tree := (.leaf [o17x900,o17x919])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0192 : Tree := (.split [o17x877, o17x784, o17x853, o17x848,
    o17x880, o17x897, o17x1023, o17x857, o17x858,
   o17x1003, o17x1004, o17x911, o17x859, o17x861, o17x862, o17x1024, o17x1006, o17x1019,
   o17x1025, o17x1013, o17x1026, o17x995, o17x769, o17x1027, o17x871, o17x889, o17x1028, o17x826,
   o17x827, o17x980, o17x873, o17x892, o17x916] q17x1f0_part_0184 q17x1f0_part_0185
    q17x1f0_part_0190 q17x1f0_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0193 : Tree := (.leaf [o17x812, o17x847])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0194 : Tree := (.leaf [o17x848,o17x1006,o17x995,o17x889])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0195 : Tree := (.leaf [o17x812])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0196 : Tree := (.leaf
    [o17x847,o17x848,o17x1006,o17x995,o17x1031])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0197 : Tree := (.split [o17x778, o17x785, o17x787, o17x1015,
    o17x748, o17x751, o17x801, o17x802, o17x754, o17x820,
   o17x917] q17x1f0_part_0193 q17x1f0_part_0194 q17x1f0_part_0195 q17x1f0_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0198 : Tree := (.leaf [o17x897,
   o17x1023, o17x753, o17x995, o17x776])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0199 : Tree := (.leaf [o17x897,o17x1023,o17x995])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0200 : Tree := (.leaf [o17x878,o17x883,o17x797])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0201 : Tree := (.leaf [o17x897,o17x753,o17x995,o17x1031])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0202 : Tree := (.split [o17x877, o17x848, o17x857, o17x1010,
    o17x889, o17x917, o17x892] q17x1f0_part_0198 q17x1f0_part_0199 q17x1f0_part_0200
    q17x1f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0203 : Tree := (.leaf [o17x778, o17x812, o17x785])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0204 : Tree := (.leaf [o17x877,o17x878])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0205 : Tree := (.leaf [o17x812,o17x786,o17x789])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0206 : Tree := (.leaf [o17x1006,o17x996])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0207 : Tree := (.split [o17x787, o17x848, o17x741, o17x1034,
    o17x882, o17x797, o17x748, o17x751, o17x801,
   o17x753, o17x889, o17x979] q17x1f0_part_0203 q17x1f0_part_0204 q17x1f0_part_0205
    q17x1f0_part_0206)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0208 : Tree := (.leaf [o17x778, o17x847, o17x787, o17x745])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0209 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0210 : Tree := (.leaf [o17x778,o17x785,o17x787])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0211 : Tree := (.leaf [o17x778,o17x1002,o17x847])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0212 : Tree := (.split [o17x848, o17x741, o17x1034, o17x897,
    o17x1023, o17x1035, o17x990, o17x1004, o17x753,
   o17x754, o17x1006, o17x995, o17x1036, o17x889, o17x996, o17x917, o17x776, o17x1031]
    q17x1f0_part_0208 q17x1f0_part_0209 q17x1f0_part_0210 q17x1f0_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0213 : Tree := (.split [o17x739, o17x783, o17x784, o17x742,
    o17x788, o17x743, o17x796, o17x817, o17x798,
   o17x859, o17x860, o17x800, o17x752, o17x861, o17x862, o17x884, o17x841, o17x863, o17x864,
   o17x835, o17x1016, o17x763, o17x865, o17x836, o17x867, o17x769, o17x770, o17x837, o17x871,
   o17x773, o17x826, o17x968, o17x1011, o17x827, o17x980, o17x982, o17x844, o17x1012]
    q17x1f0_part_0197 q17x1f0_part_0202 q17x1f0_part_0207 q17x1f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0214 : Tree := (.leaf [o17x1022])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0217 : Tree := (.leaf [o17x1022])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0218 : Tree := (.split [o17x785, o17x993] q17x1f0_part_0214
    q17x1f0_part_0215 q17x1f0_part_0216 q17x1f0_part_0217)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0219 : Tree := (.leaf [o17x877,o17x900,o17x784])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0221 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0224 : Tree := (.split [o17x784,o17x785] q17x1f0_part_0220
    q17x1f0_part_0221 q17x1f0_part_0222 q17x1f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0225 : Tree := (.leaf [o17x1022])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0226 : Tree := (.leaf [o17x877])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0228 : Tree := (.leaf [o17x1022])
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0229 : Tree := (.split [o17x784,o17x785] q17x1f0_part_0225
    q17x1f0_part_0226 q17x1f0_part_0227 q17x1f0_part_0228)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0230 : Tree := (.split [o17x899, o17x1001, o17x1002, o17x788,
    o17x1029, o17x1030, o17x880, o17x897, o17x1023,
   o17x796, o17x746, o17x1035, o17x1020, o17x990, o17x1003, o17x1004, o17x859, o17x1037, o17x754,
   o17x1006, o17x1019, o17x991, o17x1008, o17x992, o17x1013, o17x1026, o17x1038, o17x995,
   o17x1039, o17x770, o17x1027, o17x996, o17x1028, o17x982] q17x1f0_part_0218 q17x1f0_part_0219
    q17x1f0_part_0224 q17x1f0_part_0229)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0231 : Tree := (.split [o17x813, o17x838, o17x740, o17x983,
    o17x984, o17x881, o17x922, o17x923, o17x828,
   o17x744, o17x747, o17x985, o17x816, o17x750, o17x818, o17x850, o17x832, o17x851, o17x852,
   o17x986, o17x759, o17x987, o17x988, o17x765, o17x886, o17x869, o17x896, o17x989, o17x875]
    q17x1f0_part_0179 q17x1f0_part_0192 q17x1f0_part_0213 q17x1f0_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x1f0_part_0232 : Tree := (.split [] q17x1f0_part_0040 q17x1f0_part_0093
    q17x1f0_part_0162 q17x1f0_part_0231)

/-- Generated certificate tree. -/
noncomputable def q17x1f0 : Tree := q17x1f0_part_0232
theorem okq17x1f0 : (covered 17 dirs17 (0, 4, 4) (1, 0, 0) (0, 1, 1) q17x1f0 |||
  (sunMask% [
      "2z34/4z28/4z358/4z145/1z186/8z46/2z234/2z650/2z352/62808a005z10/4z58/12z22/84z",
      "16/24z14/40004z149/4z19/8z263/48000001008z68/4z25/8z12/244z10/1z289/8z63/4z91/",
      "24002008z65/2408z14/8z25/8z18/2z81/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
