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
noncomputable def q17x1f0 : Tree :=
  (.split [] (.split [o17x739, o17x740, o17x741, o17x742, o17x743, o17x744, o17x745, o17x746,
    o17x747, o17x748, o17x749, o17x750, o17x751, o17x752, o17x753, o17x754, o17x755, o17x756,
    o17x757, o17x758, o17x759, o17x760, o17x761, o17x762, o17x763, o17x764, o17x765, o17x766,
    o17x767, o17x768, o17x769, o17x770, o17x771, o17x772, o17x773, o17x774, o17x775, o17x776]
    (.split [o17x777, o17x778, o17x779, o17x780, o17x781, o17x782, o17x783, o17x784, o17x785,
    o17x786, o17x787, o17x788, o17x789, o17x790, o17x791, o17x792, o17x793, o17x794, o17x795,
    o17x796, o17x797, o17x798, o17x799, o17x800, o17x801, o17x802, o17x803, o17x804, o17x805,
    o17x806, o17x807, o17x808, o17x809] (.split [o17x810, o17x811] (.leaf [])
 (.leaf [o17x812])
 (.leaf [o17x812])
 (.leaf [o17x813]))
 (.leaf [o17x812,o17x814])
 (.leaf [o17x815,o17x812])
 (.leaf [o17x810,o17x813]))
 (.split [o17x812, o17x813, o17x783, o17x784, o17x786, o17x787, o17x796, o17x797, o17x816,
   o17x817, o17x818, o17x819, o17x798, o17x799, o17x800, o17x801, o17x820, o17x821, o17x822,
   o17x823, o17x824, o17x825, o17x826, o17x827] (.split [o17x777, o17x778, o17x785, o17x788,
   o17x792, o17x795, o17x828, o17x829, o17x830, o17x808, o17x831, o17x809] (.leaf [])
 (.leaf [])
 (.leaf [])
 (.leaf []))
 (.split [o17x788, o17x789, o17x828, o17x829, o17x832, o17x833, o17x834, o17x835, o17x836,
   o17x837] (.leaf [o17x777, o17x785])
 (.leaf [o17x838,o17x839,o17x840,o17x841])
 (.leaf [o17x777,o17x839,o17x842,o17x843])
 (.leaf [o17x777,o17x838,o17x785,o17x844]))
 (.split [o17x777,o17x778,o17x839,o17x785,o17x789,o17x829] (.leaf [o17x792,o17x828,o17x808])
 (.leaf [o17x836,o17x843])
 (.leaf [o17x836,o17x843])
 (.leaf [o17x828,o17x836]))
 (.split [o17x777,o17x778,o17x838,o17x785,o17x788,o17x828] (.leaf [o17x795,o17x829,o17x809])
 (.leaf [o17x837,o17x844])
 (.leaf [o17x829,o17x837])
 (.leaf [o17x837,o17x844])))
 (.split [o17x777, o17x778, o17x812, o17x814, o17x779, o17x784, o17x785, o17x786, o17x787,
   o17x789, o17x794, o17x829, o17x798, o17x845, o17x801, o17x804, o17x846, o17x824] (.leaf
   [o17x815, o17x847, o17x783, o17x843])
 (.leaf [o17x815,o17x813])
 (.leaf [o17x815,o17x847,o17x848,o17x849])
 (.leaf [o17x813,o17x782,o17x788,o17x795,o17x799]))
 (.split [o17x777, o17x778, o17x813, o17x847, o17x780, o17x783, o17x785, o17x786, o17x787,
   o17x788, o17x791, o17x828, o17x850, o17x851, o17x800, o17x852, o17x802, o17x823] (.leaf
   [o17x810, o17x814, o17x784, o17x844])
 (.leaf [o17x810,o17x812])
 (.leaf [o17x812,o17x781,o17x789,o17x792,o17x801])
 (.leaf [o17x810,o17x814,o17x853,o17x854])))
 (.split [o17x783, o17x784, o17x853, o17x848, o17x855, o17x856, o17x857, o17x858, o17x747,
   o17x749, o17x798, o17x859, o17x860, o17x800, o17x861, o17x862, o17x852, o17x846, o17x863,
   o17x864, o17x763, o17x865, o17x866, o17x867, o17x868, o17x769, o17x869, o17x870, o17x871,
   o17x872, o17x873, o17x874, o17x875, o17x876] (.split [o17x877, o17x739, o17x878, o17x740,
   o17x879, o17x880, o17x881, o17x882, o17x883, o17x743, o17x744, o17x884, o17x885, o17x886,
   o17x887, o17x768, o17x888, o17x889, o17x773, o17x826, o17x827, o17x890, o17x891] (.leaf
   [o17x838, o17x839, o17x796, o17x797, o17x748, o17x750])
 (.leaf [o17x812,o17x813,o17x838,o17x839,o17x892,o17x893])
 (.split [o17x812,o17x839,o17x796,o17x797,o17x748,o17x894] (.leaf [])
 (.leaf [])
 (.leaf [o17x895])
 (.leaf [o17x838]))
 (.split [o17x813,o17x838,o17x796,o17x797,o17x750,o17x896] (.leaf [])
 (.leaf [])
 (.leaf [o17x839])
 (.leaf [o17x897])))
 (.split [o17x877, o17x812, o17x813, o17x739, o17x838, o17x740, o17x839, o17x880, o17x882,
   o17x892, o17x893] (.leaf [o17x898, o17x899])
 (.leaf [o17x900])
 (.leaf [o17x901])
 (.leaf [o17x900]))
 (.split [o17x877, o17x812, o17x739, o17x740, o17x839, o17x882, o17x883, o17x743, o17x902,
   o17x748, o17x833, o17x885, o17x903, o17x904, o17x887, o17x768, o17x894, o17x905, o17x906,
   o17x890, o17x907, o17x893] (.split [o17x895, o17x880] (.leaf [o17x879, o17x797, o17x908])
 (.leaf [o17x901])
 (.leaf [o17x901])
 (.leaf [o17x879,o17x797,o17x827,o17x909,o17x891]))
 (.leaf [o17x901,o17x898])
 (.split [o17x901] (.leaf [o17x910])
 (.leaf [o17x898])
 (.leaf [o17x898])
 (.leaf [o17x898]))
 (.split [o17x813,o17x909,o17x892,o17x891] (.leaf [o17x838])
 (.leaf [o17x901])
 (.leaf [o17x901])
 (.leaf [o17x838])))
 (.split [o17x877, o17x813, o17x739, o17x838, o17x740, o17x880, o17x881, o17x744, o17x911,
   o17x750, o17x832, o17x884, o17x912, o17x913, o17x889, o17x773, o17x896, o17x914, o17x915,
   o17x892, o17x891, o17x916] (.split [o17x897, o17x882] (.leaf [o17x878, o17x796, o17x917])
 (.leaf [o17x900])
 (.leaf [o17x878,o17x796,o17x826,o17x890,o17x918])
 (.leaf [o17x900]))
 (.leaf [o17x900,o17x899])
 (.split [o17x812,o17x890,o17x893,o17x918] (.leaf [o17x839])
 (.leaf [o17x900])
 (.leaf [o17x839])
 (.leaf [o17x900]))
 (.split [o17x900] (.leaf [o17x919])
 (.leaf [o17x899])
 (.leaf [o17x899])
 (.leaf [o17x899]))))
 (.split [o17x812, o17x739, o17x839, o17x920, o17x921, o17x883, o17x922, o17x923, o17x829,
   o17x743, o17x748, o17x817, o17x749, o17x924, o17x819, o17x845, o17x801, o17x833, o17x846,
   o17x925, o17x757, o17x926, o17x927, o17x865, o17x894, o17x771, o17x888, o17x928, o17x876]
   (.split [o17x814, o17x784, o17x842, o17x786, o17x741, o17x742, o17x789, o17x794, o17x744,
   o17x745, o17x797, o17x929, o17x798, o17x751, o17x756, o17x930, o17x849, o17x931, o17x932,
   o17x933, o17x934, o17x935, o17x826, o17x908, o17x827, o17x775, o17x843, o17x936] (.leaf
   [o17x777, o17x898, o17x815, o17x746, o17x937, o17x938, o17x939])
 (.split [o17x940, o17x941, o17x942, o17x943, o17x818, o17x944, o17x945, o17x885, o17x863,
   o17x946, o17x947, o17x764, o17x948, o17x949, o17x868, o17x950, o17x951, o17x952] (.leaf
   [o17x777, o17x898])
 (.leaf [o17x783,o17x853,o17x859,o17x953])
 (.leaf [o17x898])
 (.leaf [o17x777,o17x783,o17x853,o17x746,o17x859]))
 (.split [o17x898, o17x815, o17x941, o17x954, o17x942, o17x804, o17x945, o17x885, o17x938,
   o17x764] (.leaf [o17x777])
 (.leaf [o17x955])
 (.leaf [o17x956,o17x957])
 (.leaf [o17x777]))
 (.split [o17x777, o17x787, o17x746, o17x958, o17x959, o17x943, o17x818, o17x804, o17x945,
   o17x885, o17x960, o17x868, o17x768] (.leaf [o17x898])
 (.leaf [o17x783,o17x750,o17x837])
 (.leaf [o17x898])
 (.leaf [o17x783,o17x954,o17x799,o17x961])))
 (.split [o17x962, o17x783, o17x853, o17x848, o17x895, o17x963, o17x882, o17x857, o17x858,
   o17x942, o17x902, o17x943, o17x859, o17x860, o17x861, o17x964, o17x945, o17x885, o17x763,
   o17x965, o17x887, o17x868, o17x931, o17x953, o17x966, o17x967, o17x935, o17x826, o17x968,
   o17x969, o17x827, o17x907, o17x893] (.split [o17x784, o17x970, o17x971, o17x797, o17x944,
   o17x951, o17x972] (.leaf [o17x910])
 (.leaf [o17x901,o17x910])
 (.leaf [o17x910])
 (.leaf [o17x751]))
 (.leaf [o17x901,o17x910])
 (.leaf [o17x901,o17x910])
 (.split [o17x784,o17x797,o17x956,o17x973,o17x949] (.leaf [o17x971,o17x972])
 (.leaf [o17x901])
 (.leaf [o17x901,o17x910])
 (.leaf [o17x880,o17x974,o17x972])))
 (.split [o17x898, o17x940, o17x941, o17x789, o17x895, o17x963, o17x970, o17x882, o17x971,
   o17x745, o17x797, o17x975, o17x955, o17x942, o17x929, o17x943, o17x861, o17x976, o17x945,
   o17x885, o17x756, o17x930, o17x977, o17x764, o17x965, o17x931, o17x953, o17x966, o17x978,
   o17x950, o17x934, o17x935, o17x969, o17x979] (.split [o17x842, o17x932] (.leaf [o17x957])
 (.leaf [])
 (.leaf [o17x957])
 (.leaf []))
 (.leaf [o17x962,o17x901,o17x783])
 (.split [o17x783,o17x842] (.leaf [o17x957])
 (.leaf [o17x962])
 (.leaf [o17x957])
 (.leaf []))
 (.split [o17x783,o17x842] (.leaf [])
 (.leaf [o17x962])
 (.leaf [])
 (.leaf [])))
 (.split [o17x740, o17x783, o17x784, o17x741, o17x789, o17x744, o17x797, o17x818, o17x798,
   o17x859, o17x751, o17x860, o17x800, o17x861, o17x862, o17x885, o17x863, o17x947, o17x864,
   o17x834, o17x960, o17x763, o17x764, o17x836, o17x868, o17x768, o17x769, o17x869, o17x837,
   o17x872, o17x951, o17x826, o17x968, o17x827, o17x980, o17x843, o17x979, o17x952] (.split
   [o17x777, o17x842, o17x786, o17x959, o17x750, o17x799, o17x752, o17x804, o17x756, o17x821,
   o17x908] (.leaf [o17x813, o17x814])
 (.leaf [o17x853,o17x945,o17x887,o17x935])
 (.leaf [o17x814,o17x853,o17x945,o17x935,o17x972])
 (.leaf [o17x813]))
 (.split [o17x962, o17x853, o17x858, o17x949, o17x887, o17x908, o17x893] (.leaf [o17x895,
   o17x963, o17x755, o17x935, o17x775])
 (.leaf [o17x895,o17x963,o17x935])
 (.leaf [o17x895,o17x755,o17x935,o17x972])
 (.leaf [o17x879,o17x881,o17x796]))
 (.split [o17x853, o17x742, o17x840, o17x895, o17x963, o17x975, o17x942, o17x929, o17x755,
   o17x945, o17x756, o17x981, o17x887, o17x931, o17x935, o17x908, o17x775, o17x972] (.leaf
   [o17x777, o17x814, o17x786, o17x746])
 (.leaf [o17x962])
 (.leaf [o17x777,o17x941,o17x814])
 (.leaf [o17x777,o17x842,o17x786]))
 (.split [o17x786, o17x853, o17x742, o17x840, o17x880, o17x796, o17x750, o17x799, o17x752,
   o17x755, o17x887, o17x982] (.leaf [o17x777, o17x813, o17x842])
 (.leaf [o17x962,o17x879])
 (.leaf [o17x945,o17x931])
 (.leaf [o17x813,o17x787,o17x788]))))
 (.split [o17x813, o17x838, o17x740, o17x983, o17x984, o17x881, o17x922, o17x923, o17x828,
   o17x744, o17x747, o17x985, o17x816, o17x750, o17x818, o17x850, o17x832, o17x851, o17x852,
   o17x986, o17x759, o17x987, o17x988, o17x765, o17x886, o17x869, o17x896, o17x989, o17x875]
   (.split [o17x847, o17x783, o17x785, o17x787, o17x741, o17x742, o17x788, o17x791, o17x743,
   o17x796, o17x746, o17x990, o17x800, o17x752, o17x754, o17x991, o17x854, o17x992, o17x993,
   o17x994, o17x995, o17x996, o17x917, o17x826, o17x827, o17x776, o17x844, o17x997] (.leaf
   [o17x778, o17x810, o17x899, o17x745, o17x998, o17x999, o17x1000])
 (.split [o17x1001, o17x1002, o17x1003, o17x817, o17x1004, o17x1005, o17x1006, o17x884, o17x841,
   o17x864, o17x1007, o17x1008, o17x770, o17x1009, o17x1010, o17x871, o17x1011, o17x1012] (.leaf
   [o17x778, o17x899])
 (.leaf [o17x784,o17x848,o17x861,o17x1013])
 (.leaf [o17x778,o17x784,o17x848,o17x745,o17x861])
 (.leaf [o17x899]))
 (.split [o17x778, o17x786, o17x745, o17x1014, o17x1015, o17x1003, o17x817, o17x802, o17x1006,
   o17x884, o17x1016, o17x871, o17x773] (.leaf [o17x899])
 (.leaf [o17x784,o17x748,o17x836])
 (.leaf [o17x784,o17x1017,o17x801,o17x1018])
 (.leaf [o17x899]))
 (.split [o17x810, o17x899, o17x1002, o17x1017, o17x1015, o17x802, o17x1006, o17x1019, o17x999,
   o17x770] (.leaf [o17x778])
 (.leaf [o17x1020])
 (.leaf [o17x778])
 (.leaf [o17x1021,o17x1022])))
 (.split [o17x877, o17x784, o17x853, o17x848, o17x880, o17x897, o17x1023, o17x857, o17x858,
   o17x1003, o17x1004, o17x911, o17x859, o17x861, o17x862, o17x1024, o17x1006, o17x1019,
   o17x1025, o17x1013, o17x1026, o17x995, o17x769, o17x1027, o17x871, o17x889, o17x1028, o17x826,
   o17x827, o17x980, o17x873, o17x892, o17x916] (.split [o17x783, o17x1029, o17x1030, o17x796,
   o17x1005, o17x1011, o17x1031] (.leaf [o17x919])
 (.leaf [o17x900,o17x919])
 (.leaf [o17x752])
 (.leaf [o17x919]))
 (.leaf [o17x900,o17x919])
 (.split [o17x783,o17x796,o17x1021,o17x1032,o17x1010] (.leaf [o17x1030,o17x1031])
 (.leaf [o17x900])
 (.leaf [o17x882,o17x1033,o17x1031])
 (.leaf [o17x900,o17x919]))
 (.leaf [o17x900,o17x919]))
 (.split [o17x739, o17x783, o17x784, o17x742, o17x788, o17x743, o17x796, o17x817, o17x798,
   o17x859, o17x860, o17x800, o17x752, o17x861, o17x862, o17x884, o17x841, o17x863, o17x864,
   o17x835, o17x1016, o17x763, o17x865, o17x836, o17x867, o17x769, o17x770, o17x837, o17x871,
   o17x773, o17x826, o17x968, o17x1011, o17x827, o17x980, o17x982, o17x844, o17x1012] (.split
   [o17x778, o17x785, o17x787, o17x1015, o17x748, o17x751, o17x801, o17x802, o17x754, o17x820,
   o17x917] (.leaf [o17x812, o17x847])
 (.leaf [o17x848,o17x1006,o17x995,o17x889])
 (.leaf [o17x812])
 (.leaf [o17x847,o17x848,o17x1006,o17x995,o17x1031]))
 (.split [o17x877, o17x848, o17x857, o17x1010, o17x889, o17x917, o17x892] (.leaf [o17x897,
   o17x1023, o17x753, o17x995, o17x776])
 (.leaf [o17x897,o17x1023,o17x995])
 (.leaf [o17x878,o17x883,o17x797])
 (.leaf [o17x897,o17x753,o17x995,o17x1031]))
 (.split [o17x787, o17x848, o17x741, o17x1034, o17x882, o17x797, o17x748, o17x751, o17x801,
   o17x753, o17x889, o17x979] (.leaf [o17x778, o17x812, o17x785])
 (.leaf [o17x877,o17x878])
 (.leaf [o17x812,o17x786,o17x789])
 (.leaf [o17x1006,o17x996]))
 (.split [o17x848, o17x741, o17x1034, o17x897, o17x1023, o17x1035, o17x990, o17x1004, o17x753,
   o17x754, o17x1006, o17x995, o17x1036, o17x889, o17x996, o17x917, o17x776, o17x1031] (.leaf
   [o17x778, o17x847, o17x787, o17x745])
 (.leaf [o17x877])
 (.leaf [o17x778,o17x785,o17x787])
 (.leaf [o17x778,o17x1002,o17x847])))
 (.split [o17x899, o17x1001, o17x1002, o17x788, o17x1029, o17x1030, o17x880, o17x897, o17x1023,
   o17x796, o17x746, o17x1035, o17x1020, o17x990, o17x1003, o17x1004, o17x859, o17x1037, o17x754,
   o17x1006, o17x1019, o17x991, o17x1008, o17x992, o17x1013, o17x1026, o17x1038, o17x995,
   o17x1039, o17x770, o17x1027, o17x996, o17x1028, o17x982] (.split [o17x785, o17x993] (.leaf
   [o17x1022])
 (.leaf [])
 (.leaf [])
 (.leaf [o17x1022]))
 (.leaf [o17x877,o17x900,o17x784])
 (.split [o17x784,o17x785] (.leaf [])
 (.leaf [o17x877])
 (.leaf [])
 (.leaf []))
 (.split [o17x784,o17x785] (.leaf [o17x1022])
 (.leaf [o17x877])
 (.leaf [])
 (.leaf [o17x1022])))))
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
