/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeTransfer.Extensions

/-- The checked degree masks for 4 active vertices, mask 31, and vertex 0. -/
def x4Mask31At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 31
  vertex := 0
  masks := [63, 1087, 16447, 17471, 131135, 132159, 147519, 148543, 524351, 525375, 540735,
    541759, 655423, 656447, 671807, 672831, 1048639, 1049663, 1065023, 1066047, 1179711,
    1180735, 1196095, 1197119, 1572927, 1573951, 1589311, 1590335, 1703999, 1705023, 1720383,
    1721407]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 31, and vertex 1. -/
def x4Mask31At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 31
  vertex := 1
  masks := [1055, 1087, 17439, 17471, 132127, 132159, 148511, 148543, 525343, 525375, 541727,
    541759, 656415, 656447, 672799, 672831, 1049631, 1049663, 1066015, 1066047, 1180703,
    1180735, 1197087, 1197119, 1573919, 1573951, 1590303, 1590335, 1704991, 1705023, 1721375,
    1721407]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 31, and vertex 2. -/
def x4Mask31At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 31
  vertex := 2
  masks := [16415, 16447, 17439, 17471, 147487, 147519, 148511, 148543, 540703, 540735, 541727,
    541759, 671775, 671807, 672799, 672831, 1064991, 1065023, 1066015, 1066047, 1196063,
    1196095, 1197087, 1197119, 1589279, 1589311, 1590303, 1590335, 1720351, 1720383, 1721375,
    1721407]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 31, and vertex 3. -/
def x4Mask31At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 31
  vertex := 3
  masks := [131103, 131135, 132127, 132159, 147487, 147519, 148511, 148543, 655391, 655423,
    656415, 656447, 671775, 671807, 672799, 672831, 1179679, 1179711, 1180703, 1180735, 1196063,
    1196095, 1197087, 1197119, 1703967, 1703999, 1704991, 1705023, 1720351, 1720383, 1721375,
    1721407]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 0. -/
def x4Mask61At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 0
  masks := [125, 1149, 16509, 17533, 131197, 132221, 147581, 148605, 524413, 525437, 540797,
    541821, 655485, 656509, 671869, 672893, 1048701, 1049725, 1065085, 1066109, 1179773,
    1180797, 1196157, 1197181, 1572989, 1574013, 1589373, 1590397, 1704061, 1705085, 1720445,
    1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 1. -/
def x4Mask61At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 1
  masks := [1117, 1149, 17501, 17533, 132189, 132221, 148573, 148605, 525405, 525437, 541789,
    541821, 656477, 656509, 672861, 672893, 1049693, 1049725, 1066077, 1066109, 1180765,
    1180797, 1197149, 1197181, 1573981, 1574013, 1590365, 1590397, 1705053, 1705085, 1721437,
    1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 2. -/
def x4Mask61At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 2
  masks := [16477, 16509, 17501, 17533, 147549, 147581, 148573, 148605, 540765, 540797, 541789,
    541821, 671837, 671869, 672861, 672893, 1065053, 1065085, 1066077, 1066109, 1196125,
    1196157, 1197149, 1197181, 1589341, 1589373, 1590365, 1590397, 1720413, 1720445, 1721437,
    1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 3. -/
def x4Mask61At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 3
  masks := [131165, 131197, 132189, 132221, 147549, 147581, 148573, 148605, 655453, 655485,
    656477, 656509, 671837, 671869, 672861, 672893, 1179741, 1179773, 1180765, 1180797, 1196125,
    1196157, 1197149, 1197181, 1704029, 1704061, 1705053, 1705085, 1720413, 1720445, 1721437,
    1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 4. -/
def x4Mask61At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 4
  masks := [524381, 524413, 525405, 525437, 540765, 540797, 541789, 541821, 655453, 655485,
    656477, 656509, 671837, 671869, 672861, 672893, 1572957, 1572989, 1573981, 1574013, 1589341,
    1589373, 1590365, 1590397, 1704029, 1704061, 1705053, 1705085, 1720413, 1720445, 1721437,
    1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 61, and vertex 5. -/
def x4Mask61At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 61
  vertex := 5
  masks := [1048669, 1048701, 1049693, 1049725, 1065053, 1065085, 1066077, 1066109, 1179741,
    1179773, 1180765, 1180797, 1196125, 1196157, 1197149, 1197181, 1572957, 1572989, 1573981,
    1574013, 1589341, 1589373, 1590365, 1590397, 1704029, 1704061, 1705053, 1705085, 1720413,
    1720445, 1721437, 1721469]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 0. -/
def x4Mask63At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 0
  masks := [127, 1151, 16511, 17535, 131199, 132223, 147583, 148607, 524415, 525439, 540799,
    541823, 655487, 656511, 671871, 672895, 1048703, 1049727, 1065087, 1066111, 1179775,
    1180799, 1196159, 1197183, 1572991, 1574015, 1589375, 1590399, 1704063, 1705087, 1720447,
    1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 1. -/
def x4Mask63At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 1
  masks := [1119, 1151, 17503, 17535, 132191, 132223, 148575, 148607, 525407, 525439, 541791,
    541823, 656479, 656511, 672863, 672895, 1049695, 1049727, 1066079, 1066111, 1180767,
    1180799, 1197151, 1197183, 1573983, 1574015, 1590367, 1590399, 1705055, 1705087, 1721439,
    1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 2. -/
def x4Mask63At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 2
  masks := [16479, 16511, 17503, 17535, 147551, 147583, 148575, 148607, 540767, 540799, 541791,
    541823, 671839, 671871, 672863, 672895, 1065055, 1065087, 1066079, 1066111, 1196127,
    1196159, 1197151, 1197183, 1589343, 1589375, 1590367, 1590399, 1720415, 1720447, 1721439,
    1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 3. -/
def x4Mask63At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 3
  masks := [131167, 131199, 132191, 132223, 147551, 147583, 148575, 148607, 655455, 655487,
    656479, 656511, 671839, 671871, 672863, 672895, 1179743, 1179775, 1180767, 1180799, 1196127,
    1196159, 1197151, 1197183, 1704031, 1704063, 1705055, 1705087, 1720415, 1720447, 1721439,
    1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 4. -/
def x4Mask63At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 4
  masks := [524383, 524415, 525407, 525439, 540767, 540799, 541791, 541823, 655455, 655487,
    656479, 656511, 671839, 671871, 672863, 672895, 1572959, 1572991, 1573983, 1574015, 1589343,
    1589375, 1590367, 1590399, 1704031, 1704063, 1705055, 1705087, 1720415, 1720447, 1721439,
    1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 63, and vertex 5. -/
def x4Mask63At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 63
  vertex := 5
  masks := [1048671, 1048703, 1049695, 1049727, 1065055, 1065087, 1066079, 1066111, 1179743,
    1179775, 1180767, 1180799, 1196127, 1196159, 1197151, 1197183, 1572959, 1572991, 1573983,
    1574015, 1589343, 1589375, 1590367, 1590399, 1704031, 1704063, 1705055, 1705087, 1720415,
    1720447, 1721439, 1721471]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 0. -/
def x4Mask121At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 0
  masks := [249, 1273, 16633, 17657, 131321, 132345, 147705, 148729, 524537, 525561, 540921,
    541945, 655609, 656633, 671993, 673017, 1048825, 1049849, 1065209, 1066233, 1179897,
    1180921, 1196281, 1197305, 1573113, 1574137, 1589497, 1590521, 1704185, 1705209, 1720569,
    1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 2. -/
def x4Mask121At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 2
  masks := [16601, 16633, 17625, 17657, 147673, 147705, 148697, 148729, 540889, 540921, 541913,
    541945, 671961, 671993, 672985, 673017, 1065177, 1065209, 1066201, 1066233, 1196249,
    1196281, 1197273, 1197305, 1589465, 1589497, 1590489, 1590521, 1720537, 1720569, 1721561,
    1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 1. -/
def x4Mask121At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 1
  masks := [1241, 1273, 17625, 17657, 132313, 132345, 148697, 148729, 525529, 525561, 541913,
    541945, 656601, 656633, 672985, 673017, 1049817, 1049849, 1066201, 1066233, 1180889,
    1180921, 1197273, 1197305, 1574105, 1574137, 1590489, 1590521, 1705177, 1705209, 1721561,
    1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 4. -/
def x4Mask121At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 4
  masks := [524505, 524537, 525529, 525561, 540889, 540921, 541913, 541945, 655577, 655609,
    656601, 656633, 671961, 671993, 672985, 673017, 1573081, 1573113, 1574105, 1574137, 1589465,
    1589497, 1590489, 1590521, 1704153, 1704185, 1705177, 1705209, 1720537, 1720569, 1721561,
    1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 5. -/
def x4Mask121At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 5
  masks := [1048793, 1048825, 1049817, 1049849, 1065177, 1065209, 1066201, 1066233, 1179865,
    1179897, 1180889, 1180921, 1196249, 1196281, 1197273, 1197305, 1573081, 1573113, 1574105,
    1574137, 1589465, 1589497, 1590489, 1590521, 1704153, 1704185, 1705177, 1705209, 1720537,
    1720569, 1721561, 1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 121, and vertex 3. -/
def x4Mask121At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 121
  vertex := 3
  masks := [131289, 131321, 132313, 132345, 147673, 147705, 148697, 148729, 655577, 655609,
    656601, 656633, 671961, 671993, 672985, 673017, 1179865, 1179897, 1180889, 1180921, 1196249,
    1196281, 1197273, 1197305, 1704153, 1704185, 1705177, 1705209, 1720537, 1720569, 1721561,
    1721593]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 0. -/
def x4Mask122At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 0
  masks := [250, 1274, 16634, 17658, 131322, 132346, 147706, 148730, 524538, 525562, 540922,
    541946, 655610, 656634, 671994, 673018, 1048826, 1049850, 1065210, 1066234, 1179898,
    1180922, 1196282, 1197306, 1573114, 1574138, 1589498, 1590522, 1704186, 1705210, 1720570,
    1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 1. -/
def x4Mask122At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 1
  masks := [1242, 1274, 17626, 17658, 132314, 132346, 148698, 148730, 525530, 525562, 541914,
    541946, 656602, 656634, 672986, 673018, 1049818, 1049850, 1066202, 1066234, 1180890,
    1180922, 1197274, 1197306, 1574106, 1574138, 1590490, 1590522, 1705178, 1705210, 1721562,
    1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 2. -/
def x4Mask122At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 2
  masks := [16602, 16634, 17626, 17658, 147674, 147706, 148698, 148730, 540890, 540922, 541914,
    541946, 671962, 671994, 672986, 673018, 1065178, 1065210, 1066202, 1066234, 1196250,
    1196282, 1197274, 1197306, 1589466, 1589498, 1590490, 1590522, 1720538, 1720570, 1721562,
    1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 3. -/
def x4Mask122At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 3
  masks := [131290, 131322, 132314, 132346, 147674, 147706, 148698, 148730, 655578, 655610,
    656602, 656634, 671962, 671994, 672986, 673018, 1179866, 1179898, 1180890, 1180922, 1196250,
    1196282, 1197274, 1197306, 1704154, 1704186, 1705178, 1705210, 1720538, 1720570, 1721562,
    1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 4. -/
def x4Mask122At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 4
  masks := [524506, 524538, 525530, 525562, 540890, 540922, 541914, 541946, 655578, 655610,
    656602, 656634, 671962, 671994, 672986, 673018, 1573082, 1573114, 1574106, 1574138, 1589466,
    1589498, 1590490, 1590522, 1704154, 1704186, 1705178, 1705210, 1720538, 1720570, 1721562,
    1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 122, and vertex 5. -/
def x4Mask122At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 122
  vertex := 5
  masks := [1048794, 1048826, 1049818, 1049850, 1065178, 1065210, 1066202, 1066234, 1179866,
    1179898, 1180890, 1180922, 1196250, 1196282, 1197274, 1197306, 1573082, 1573114, 1574106,
    1574138, 1589466, 1589498, 1590490, 1590522, 1704154, 1704186, 1705178, 1705210, 1720538,
    1720570, 1721562, 1721594]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 0. -/
def x4Mask123At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 0
  masks := [251, 1275, 16635, 17659, 131323, 132347, 147707, 148731, 524539, 525563, 540923,
    541947, 655611, 656635, 671995, 673019, 1048827, 1049851, 1065211, 1066235, 1179899,
    1180923, 1196283, 1197307, 1573115, 1574139, 1589499, 1590523, 1704187, 1705211, 1720571,
    1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 1. -/
def x4Mask123At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 1
  masks := [1243, 1275, 17627, 17659, 132315, 132347, 148699, 148731, 525531, 525563, 541915,
    541947, 656603, 656635, 672987, 673019, 1049819, 1049851, 1066203, 1066235, 1180891,
    1180923, 1197275, 1197307, 1574107, 1574139, 1590491, 1590523, 1705179, 1705211, 1721563,
    1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 2. -/
def x4Mask123At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 2
  masks := [16603, 16635, 17627, 17659, 147675, 147707, 148699, 148731, 540891, 540923, 541915,
    541947, 671963, 671995, 672987, 673019, 1065179, 1065211, 1066203, 1066235, 1196251,
    1196283, 1197275, 1197307, 1589467, 1589499, 1590491, 1590523, 1720539, 1720571, 1721563,
    1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 3. -/
def x4Mask123At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 3
  masks := [131291, 131323, 132315, 132347, 147675, 147707, 148699, 148731, 655579, 655611,
    656603, 656635, 671963, 671995, 672987, 673019, 1179867, 1179899, 1180891, 1180923, 1196251,
    1196283, 1197275, 1197307, 1704155, 1704187, 1705179, 1705211, 1720539, 1720571, 1721563,
    1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 4. -/
def x4Mask123At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 4
  masks := [524507, 524539, 525531, 525563, 540891, 540923, 541915, 541947, 655579, 655611,
    656603, 656635, 671963, 671995, 672987, 673019, 1573083, 1573115, 1574107, 1574139, 1589467,
    1589499, 1590491, 1590523, 1704155, 1704187, 1705179, 1705211, 1720539, 1720571, 1721563,
    1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 123, and vertex 5. -/
def x4Mask123At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 123
  vertex := 5
  masks := [1048795, 1048827, 1049819, 1049851, 1065179, 1065211, 1066203, 1066235, 1179867,
    1179899, 1180891, 1180923, 1196251, 1196283, 1197275, 1197307, 1573083, 1573115, 1574107,
    1574139, 1589467, 1589499, 1590491, 1590523, 1704155, 1704187, 1705179, 1705211, 1720539,
    1720571, 1721563, 1721595]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 0. -/
def x4Mask126At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 0
  masks := [254, 1278, 16638, 17662, 131326, 132350, 147710, 148734, 524542, 525566, 540926,
    541950, 655614, 656638, 671998, 673022, 1048830, 1049854, 1065214, 1066238, 1179902,
    1180926, 1196286, 1197310, 1573118, 1574142, 1589502, 1590526, 1704190, 1705214, 1720574,
    1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 1. -/
def x4Mask126At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 1
  masks := [1246, 1278, 17630, 17662, 132318, 132350, 148702, 148734, 525534, 525566, 541918,
    541950, 656606, 656638, 672990, 673022, 1049822, 1049854, 1066206, 1066238, 1180894,
    1180926, 1197278, 1197310, 1574110, 1574142, 1590494, 1590526, 1705182, 1705214, 1721566,
    1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 2. -/
def x4Mask126At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 2
  masks := [16606, 16638, 17630, 17662, 147678, 147710, 148702, 148734, 540894, 540926, 541918,
    541950, 671966, 671998, 672990, 673022, 1065182, 1065214, 1066206, 1066238, 1196254,
    1196286, 1197278, 1197310, 1589470, 1589502, 1590494, 1590526, 1720542, 1720574, 1721566,
    1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 3. -/
def x4Mask126At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 3
  masks := [131294, 131326, 132318, 132350, 147678, 147710, 148702, 148734, 655582, 655614,
    656606, 656638, 671966, 671998, 672990, 673022, 1179870, 1179902, 1180894, 1180926, 1196254,
    1196286, 1197278, 1197310, 1704158, 1704190, 1705182, 1705214, 1720542, 1720574, 1721566,
    1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 4. -/
def x4Mask126At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 4
  masks := [524510, 524542, 525534, 525566, 540894, 540926, 541918, 541950, 655582, 655614,
    656606, 656638, 671966, 671998, 672990, 673022, 1573086, 1573118, 1574110, 1574142, 1589470,
    1589502, 1590494, 1590526, 1704158, 1704190, 1705182, 1705214, 1720542, 1720574, 1721566,
    1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 126, and vertex 5. -/
def x4Mask126At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 126
  vertex := 5
  masks := [1048798, 1048830, 1049822, 1049854, 1065182, 1065214, 1066206, 1066238, 1179870,
    1179902, 1180894, 1180926, 1196254, 1196286, 1197278, 1197310, 1573086, 1573118, 1574110,
    1574142, 1589470, 1589502, 1590494, 1590526, 1704158, 1704190, 1705182, 1705214, 1720542,
    1720574, 1721566, 1721598]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 0. -/
def x4Mask127At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 0
  masks := [255, 1279, 16639, 17663, 131327, 132351, 147711, 148735, 524543, 525567, 540927,
    541951, 655615, 656639, 671999, 673023, 1048831, 1049855, 1065215, 1066239, 1179903,
    1180927, 1196287, 1197311, 1573119, 1574143, 1589503, 1590527, 1704191, 1705215, 1720575,
    1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 1. -/
def x4Mask127At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 1
  masks := [1247, 1279, 17631, 17663, 132319, 132351, 148703, 148735, 525535, 525567, 541919,
    541951, 656607, 656639, 672991, 673023, 1049823, 1049855, 1066207, 1066239, 1180895,
    1180927, 1197279, 1197311, 1574111, 1574143, 1590495, 1590527, 1705183, 1705215, 1721567,
    1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 2. -/
def x4Mask127At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 2
  masks := [16607, 16639, 17631, 17663, 147679, 147711, 148703, 148735, 540895, 540927, 541919,
    541951, 671967, 671999, 672991, 673023, 1065183, 1065215, 1066207, 1066239, 1196255,
    1196287, 1197279, 1197311, 1589471, 1589503, 1590495, 1590527, 1720543, 1720575, 1721567,
    1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 4. -/
def x4Mask127At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 4
  masks := [524511, 524543, 525535, 525567, 540895, 540927, 541919, 541951, 655583, 655615,
    656607, 656639, 671967, 671999, 672991, 673023, 1573087, 1573119, 1574111, 1574143, 1589471,
    1589503, 1590495, 1590527, 1704159, 1704191, 1705183, 1705215, 1720543, 1720575, 1721567,
    1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 3. -/
def x4Mask127At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 3
  masks := [131295, 131327, 132319, 132351, 147679, 147711, 148703, 148735, 655583, 655615,
    656607, 656639, 671967, 671999, 672991, 673023, 1179871, 1179903, 1180895, 1180927, 1196255,
    1196287, 1197279, 1197311, 1704159, 1704191, 1705183, 1705215, 1720543, 1720575, 1721567,
    1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 127, and vertex 5. -/
def x4Mask127At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 127
  vertex := 5
  masks := [1048799, 1048831, 1049823, 1049855, 1065183, 1065215, 1066207, 1066239, 1179871,
    1179903, 1180895, 1180927, 1196255, 1196287, 1197279, 1197311, 1573087, 1573119, 1574111,
    1574143, 1589471, 1589503, 1590495, 1590527, 1704159, 1704191, 1705183, 1705215, 1720543,
    1720575, 1721567, 1721599]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 0. -/
def x4Mask246At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 0
  masks := [502, 1526, 16886, 17910, 131574, 132598, 147958, 148982, 524790, 525814, 541174,
    542198, 655862, 656886, 672246, 673270, 1049078, 1050102, 1065462, 1066486, 1180150,
    1181174, 1196534, 1197558, 1573366, 1574390, 1589750, 1590774, 1704438, 1705462, 1720822,
    1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 1. -/
def x4Mask246At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 1
  masks := [1494, 1526, 17878, 17910, 132566, 132598, 148950, 148982, 525782, 525814, 542166,
    542198, 656854, 656886, 673238, 673270, 1050070, 1050102, 1066454, 1066486, 1181142,
    1181174, 1197526, 1197558, 1574358, 1574390, 1590742, 1590774, 1705430, 1705462, 1721814,
    1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 2. -/
def x4Mask246At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 2
  masks := [16854, 16886, 17878, 17910, 147926, 147958, 148950, 148982, 541142, 541174, 542166,
    542198, 672214, 672246, 673238, 673270, 1065430, 1065462, 1066454, 1066486, 1196502,
    1196534, 1197526, 1197558, 1589718, 1589750, 1590742, 1590774, 1720790, 1720822, 1721814,
    1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 3. -/
def x4Mask246At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 3
  masks := [131542, 131574, 132566, 132598, 147926, 147958, 148950, 148982, 655830, 655862,
    656854, 656886, 672214, 672246, 673238, 673270, 1180118, 1180150, 1181142, 1181174, 1196502,
    1196534, 1197526, 1197558, 1704406, 1704438, 1705430, 1705462, 1720790, 1720822, 1721814,
    1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 4. -/
def x4Mask246At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 4
  masks := [524758, 524790, 525782, 525814, 541142, 541174, 542166, 542198, 655830, 655862,
    656854, 656886, 672214, 672246, 673238, 673270, 1573334, 1573366, 1574358, 1574390, 1589718,
    1589750, 1590742, 1590774, 1704406, 1704438, 1705430, 1705462, 1720790, 1720822, 1721814,
    1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 246, and vertex 5. -/
def x4Mask246At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 246
  vertex := 5
  masks := [1049046, 1049078, 1050070, 1050102, 1065430, 1065462, 1066454, 1066486, 1180118,
    1180150, 1181142, 1181174, 1196502, 1196534, 1197526, 1197558, 1573334, 1573366, 1574358,
    1574390, 1589718, 1589750, 1590742, 1590774, 1704406, 1704438, 1705430, 1705462, 1720790,
    1720822, 1721814, 1721846]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 0. -/
def x4Mask247At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 0
  masks := [503, 1527, 16887, 17911, 131575, 132599, 147959, 148983, 524791, 525815, 541175,
    542199, 655863, 656887, 672247, 673271, 1049079, 1050103, 1065463, 1066487, 1180151,
    1181175, 1196535, 1197559, 1573367, 1574391, 1589751, 1590775, 1704439, 1705463, 1720823,
    1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 2. -/
def x4Mask247At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 2
  masks := [16855, 16887, 17879, 17911, 147927, 147959, 148951, 148983, 541143, 541175, 542167,
    542199, 672215, 672247, 673239, 673271, 1065431, 1065463, 1066455, 1066487, 1196503,
    1196535, 1197527, 1197559, 1589719, 1589751, 1590743, 1590775, 1720791, 1720823, 1721815,
    1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 4. -/
def x4Mask247At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 4
  masks := [524759, 524791, 525783, 525815, 541143, 541175, 542167, 542199, 655831, 655863,
    656855, 656887, 672215, 672247, 673239, 673271, 1573335, 1573367, 1574359, 1574391, 1589719,
    1589751, 1590743, 1590775, 1704407, 1704439, 1705431, 1705463, 1720791, 1720823, 1721815,
    1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 1. -/
def x4Mask247At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 1
  masks := [1495, 1527, 17879, 17911, 132567, 132599, 148951, 148983, 525783, 525815, 542167,
    542199, 656855, 656887, 673239, 673271, 1050071, 1050103, 1066455, 1066487, 1181143,
    1181175, 1197527, 1197559, 1574359, 1574391, 1590743, 1590775, 1705431, 1705463, 1721815,
    1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 3. -/
def x4Mask247At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 3
  masks := [131543, 131575, 132567, 132599, 147927, 147959, 148951, 148983, 655831, 655863,
    656855, 656887, 672215, 672247, 673239, 673271, 1180119, 1180151, 1181143, 1181175, 1196503,
    1196535, 1197527, 1197559, 1704407, 1704439, 1705431, 1705463, 1720791, 1720823, 1721815,
    1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 247, and vertex 5. -/
def x4Mask247At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 247
  vertex := 5
  masks := [1049047, 1049079, 1050071, 1050103, 1065431, 1065463, 1066455, 1066487, 1180119,
    1180151, 1181143, 1181175, 1196503, 1196535, 1197527, 1197559, 1573335, 1573367, 1574359,
    1574391, 1589719, 1589751, 1590743, 1590775, 1704407, 1704439, 1705431, 1705463, 1720791,
    1720823, 1721815, 1721847]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 0. -/
def x4Mask254At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 0
  masks := [510, 1534, 16894, 17918, 131582, 132606, 147966, 148990, 524798, 525822, 541182,
    542206, 655870, 656894, 672254, 673278, 1049086, 1050110, 1065470, 1066494, 1180158,
    1181182, 1196542, 1197566, 1573374, 1574398, 1589758, 1590782, 1704446, 1705470, 1720830,
    1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 1. -/
def x4Mask254At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 1
  masks := [1502, 1534, 17886, 17918, 132574, 132606, 148958, 148990, 525790, 525822, 542174,
    542206, 656862, 656894, 673246, 673278, 1050078, 1050110, 1066462, 1066494, 1181150,
    1181182, 1197534, 1197566, 1574366, 1574398, 1590750, 1590782, 1705438, 1705470, 1721822,
    1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 2. -/
def x4Mask254At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 2
  masks := [16862, 16894, 17886, 17918, 147934, 147966, 148958, 148990, 541150, 541182, 542174,
    542206, 672222, 672254, 673246, 673278, 1065438, 1065470, 1066462, 1066494, 1196510,
    1196542, 1197534, 1197566, 1589726, 1589758, 1590750, 1590782, 1720798, 1720830, 1721822,
    1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 3. -/
def x4Mask254At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 3
  masks := [131550, 131582, 132574, 132606, 147934, 147966, 148958, 148990, 655838, 655870,
    656862, 656894, 672222, 672254, 673246, 673278, 1180126, 1180158, 1181150, 1181182, 1196510,
    1196542, 1197534, 1197566, 1704414, 1704446, 1705438, 1705470, 1720798, 1720830, 1721822,
    1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 5. -/
def x4Mask254At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 5
  masks := [1049054, 1049086, 1050078, 1050110, 1065438, 1065470, 1066462, 1066494, 1180126,
    1180158, 1181150, 1181182, 1196510, 1196542, 1197534, 1197566, 1573342, 1573374, 1574366,
    1574398, 1589726, 1589758, 1590750, 1590782, 1704414, 1704446, 1705438, 1705470, 1720798,
    1720830, 1721822, 1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 254, and vertex 4. -/
def x4Mask254At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 254
  vertex := 4
  masks := [524766, 524798, 525790, 525822, 541150, 541182, 542174, 542206, 655838, 655870,
    656862, 656894, 672222, 672254, 673246, 673278, 1573342, 1573374, 1574366, 1574398, 1589726,
    1589758, 1590750, 1590782, 1704414, 1704446, 1705438, 1705470, 1720798, 1720830, 1721822,
    1721854]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 0. -/
def x4Mask255At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 0
  masks := [511, 1535, 16895, 17919, 131583, 132607, 147967, 148991, 524799, 525823, 541183,
    542207, 655871, 656895, 672255, 673279, 1049087, 1050111, 1065471, 1066495, 1180159,
    1181183, 1196543, 1197567, 1573375, 1574399, 1589759, 1590783, 1704447, 1705471, 1720831,
    1721855]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 1. -/
def x4Mask255At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 1
  masks := [1503, 1535, 17887, 17919, 132575, 132607, 148959, 148991, 525791, 525823, 542175,
    542207, 656863, 656895, 673247, 673279, 1050079, 1050111, 1066463, 1066495, 1181151,
    1181183, 1197535, 1197567, 1574367, 1574399, 1590751, 1590783, 1705439, 1705471, 1721823,
    1721855]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 2. -/
def x4Mask255At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 2
  masks := [16863, 16895, 17887, 17919, 147935, 147967, 148959, 148991, 541151, 541183, 542175,
    542207, 672223, 672255, 673247, 673279, 1065439, 1065471, 1066463, 1066495, 1196511,
    1196543, 1197535, 1197567, 1589727, 1589759, 1590751, 1590783, 1720799, 1720831, 1721823,
    1721855]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 5. -/
def x4Mask255At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 5
  masks := [1049055, 1049087, 1050079, 1050111, 1065439, 1065471, 1066463, 1066495, 1180127,
    1180159, 1181151, 1181183, 1196511, 1196543, 1197535, 1197567, 1573343, 1573375, 1574367,
    1574399, 1589727, 1589759, 1590751, 1590783, 1704415, 1704447, 1705439, 1705471, 1720799,
    1720831, 1721823, 1721855]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 3. -/
def x4Mask255At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 3
  masks := [131551, 131583, 132575, 132607, 147935, 147967, 148959, 148991, 655839, 655871,
    656863, 656895, 672223, 672255, 673247, 673279, 1180127, 1180159, 1181151, 1181183, 1196511,
    1196543, 1197535, 1197567, 1704415, 1704447, 1705439, 1705471, 1720799, 1720831, 1721823,
    1721855]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 255, and vertex 4. -/
def x4Mask255At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 255
  vertex := 4
  masks := [524767, 524799, 525791, 525823, 541151, 541183, 542175, 542207, 655839, 655871,
    656863, 656895, 672223, 672255, 673247, 673279, 1573343, 1573375, 1574367, 1574399, 1589727,
    1589759, 1590751, 1590783, 1704415, 1704447, 1705439, 1705471, 1720799, 1720831, 1721823,
    1721855]
  verified := by decide +kernel

end EN.Certificate.DegreeTransfer.Extensions
