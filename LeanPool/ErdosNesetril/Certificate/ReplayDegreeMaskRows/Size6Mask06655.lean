/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Verify degree-certificate rows for the specified graph masks. -/

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 0
  masks := [41983, 43007, 58367, 59391, 173055, 174079, 189439, 190463, 566271, 567295, 582655,
    583679, 697343, 698367, 713727, 714751, 1090559, 1091583, 1106943, 1107967, 1221631,
    1222655, 1238015, 1239039, 1614847, 1615871, 1631231, 1632255, 1745919, 1746943, 1762303,
    1763327]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 1
  masks := [42975, 43007, 59359, 59391, 174047, 174079, 190431, 190463, 567263, 567295, 583647,
    583679, 698335, 698367, 714719, 714751, 1091551, 1091583, 1107935, 1107967, 1222623,
    1222655, 1239007, 1239039, 1615839, 1615871, 1632223, 1632255, 1746911, 1746943, 1763295,
    1763327]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 2
  masks := [58335, 58367, 59359, 59391, 189407, 189439, 190431, 190463, 582623, 582655, 583647,
    583679, 713695, 713727, 714719, 714751, 1106911, 1106943, 1107935, 1107967, 1237983,
    1238015, 1239007, 1239039, 1631199, 1631231, 1632223, 1632255, 1762271, 1762303, 1763295,
    1763327]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 3
  masks := [173023, 173055, 174047, 174079, 189407, 189439, 190431, 190463, 697311, 697343,
    698335, 698367, 713695, 713727, 714719, 714751, 1221599, 1221631, 1222623, 1222655, 1237983,
    1238015, 1239007, 1239039, 1745887, 1745919, 1746911, 1746943, 1762271, 1762303, 1763295,
    1763327]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 4
  masks := [566239, 566271, 567263, 567295, 582623, 582655, 583647, 583679, 697311, 697343,
    698335, 698367, 713695, 713727, 714719, 714751, 1614815, 1614847, 1615839, 1615871, 1631199,
    1631231, 1632223, 1632255, 1745887, 1745919, 1746911, 1746943, 1762271, 1762303, 1763295,
    1763327]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 6655
  vertex := 5
  masks := [1090527, 1090559, 1091551, 1091583, 1106911, 1106943, 1107935, 1107967, 1221599,
    1221631, 1222623, 1222655, 1237983, 1238015, 1239007, 1239039, 1614815, 1614847, 1615839,
    1615871, 1631199, 1631231, 1632223, 1632255, 1745887, 1745919, 1746911, 1746943, 1762271,
    1762303, 1763295, 1763327]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 0
  masks := [43839, 44863, 60223, 61247, 174911, 175935, 191295, 192319, 568127, 569151, 584511,
    585535, 699199, 700223, 715583, 716607, 1092415, 1093439, 1108799, 1109823, 1223487,
    1224511, 1239871, 1240895, 1616703, 1617727, 1633087, 1634111, 1747775, 1748799, 1764159,
    1765183]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 1
  masks := [44831, 44863, 61215, 61247, 175903, 175935, 192287, 192319, 569119, 569151, 585503,
    585535, 700191, 700223, 716575, 716607, 1093407, 1093439, 1109791, 1109823, 1224479,
    1224511, 1240863, 1240895, 1617695, 1617727, 1634079, 1634111, 1748767, 1748799, 1765151,
    1765183]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 2
  masks := [60191, 60223, 61215, 61247, 191263, 191295, 192287, 192319, 584479, 584511, 585503,
    585535, 715551, 715583, 716575, 716607, 1108767, 1108799, 1109791, 1109823, 1239839,
    1239871, 1240863, 1240895, 1633055, 1633087, 1634079, 1634111, 1764127, 1764159, 1765151,
    1765183]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 3
  masks := [174879, 174911, 175903, 175935, 191263, 191295, 192287, 192319, 699167, 699199,
    700191, 700223, 715551, 715583, 716575, 716607, 1223455, 1223487, 1224479, 1224511, 1239839,
    1239871, 1240863, 1240895, 1747743, 1747775, 1748767, 1748799, 1764127, 1764159, 1765151,
    1765183]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 4
  masks := [568095, 568127, 569119, 569151, 584479, 584511, 585503, 585535, 699167, 699199,
    700191, 700223, 715551, 715583, 716575, 716607, 1616671, 1616703, 1617695, 1617727, 1633055,
    1633087, 1634079, 1634111, 1747743, 1747775, 1748767, 1748799, 1764127, 1764159, 1765151,
    1765183]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7071
  vertex := 5
  masks := [1092383, 1092415, 1093407, 1093439, 1108767, 1108799, 1109791, 1109823, 1223455,
    1223487, 1224479, 1224511, 1239839, 1239871, 1240863, 1240895, 1616671, 1616703, 1617695,
    1617727, 1633055, 1633087, 1634079, 1634111, 1747743, 1747775, 1748767, 1748799, 1764127,
    1764159, 1765151, 1765183]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 0
  masks := [43900, 44924, 60284, 61308, 174972, 175996, 191356, 192380, 568188, 569212, 584572,
    585596, 699260, 700284, 715644, 716668, 1092476, 1093500, 1108860, 1109884, 1223548,
    1224572, 1239932, 1240956, 1616764, 1617788, 1633148, 1634172, 1747836, 1748860, 1764220,
    1765244]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 1
  masks := [44892, 44924, 61276, 61308, 175964, 175996, 192348, 192380, 569180, 569212, 585564,
    585596, 700252, 700284, 716636, 716668, 1093468, 1093500, 1109852, 1109884, 1224540,
    1224572, 1240924, 1240956, 1617756, 1617788, 1634140, 1634172, 1748828, 1748860, 1765212,
    1765244]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 2
  masks := [60252, 60284, 61276, 61308, 191324, 191356, 192348, 192380, 584540, 584572, 585564,
    585596, 715612, 715644, 716636, 716668, 1108828, 1108860, 1109852, 1109884, 1239900,
    1239932, 1240924, 1240956, 1633116, 1633148, 1634140, 1634172, 1764188, 1764220, 1765212,
    1765244]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 3
  masks := [174940, 174972, 175964, 175996, 191324, 191356, 192348, 192380, 699228, 699260,
    700252, 700284, 715612, 715644, 716636, 716668, 1223516, 1223548, 1224540, 1224572, 1239900,
    1239932, 1240924, 1240956, 1747804, 1747836, 1748828, 1748860, 1764188, 1764220, 1765212,
    1765244]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 4
  masks := [568156, 568188, 569180, 569212, 584540, 584572, 585564, 585596, 699228, 699260,
    700252, 700284, 715612, 715644, 716636, 716668, 1616732, 1616764, 1617756, 1617788, 1633116,
    1633148, 1634140, 1634172, 1747804, 1747836, 1748828, 1748860, 1764188, 1764220, 1765212,
    1765244]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7100
  vertex := 5
  masks := [1092444, 1092476, 1093468, 1093500, 1108828, 1108860, 1109852, 1109884, 1223516,
    1223548, 1224540, 1224572, 1239900, 1239932, 1240924, 1240956, 1616732, 1616764, 1617756,
    1617788, 1633116, 1633148, 1634140, 1634172, 1747804, 1747836, 1748828, 1748860, 1764188,
    1764220, 1765212, 1765244]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 0
  masks := [43901, 44925, 60285, 61309, 174973, 175997, 191357, 192381, 568189, 569213, 584573,
    585597, 699261, 700285, 715645, 716669, 1092477, 1093501, 1108861, 1109885, 1223549,
    1224573, 1239933, 1240957, 1616765, 1617789, 1633149, 1634173, 1747837, 1748861, 1764221,
    1765245]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 1
  masks := [44893, 44925, 61277, 61309, 175965, 175997, 192349, 192381, 569181, 569213, 585565,
    585597, 700253, 700285, 716637, 716669, 1093469, 1093501, 1109853, 1109885, 1224541,
    1224573, 1240925, 1240957, 1617757, 1617789, 1634141, 1634173, 1748829, 1748861, 1765213,
    1765245]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 2
  masks := [60253, 60285, 61277, 61309, 191325, 191357, 192349, 192381, 584541, 584573, 585565,
    585597, 715613, 715645, 716637, 716669, 1108829, 1108861, 1109853, 1109885, 1239901,
    1239933, 1240925, 1240957, 1633117, 1633149, 1634141, 1634173, 1764189, 1764221, 1765213,
    1765245]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 3
  masks := [174941, 174973, 175965, 175997, 191325, 191357, 192349, 192381, 699229, 699261,
    700253, 700285, 715613, 715645, 716637, 716669, 1223517, 1223549, 1224541, 1224573, 1239901,
    1239933, 1240925, 1240957, 1747805, 1747837, 1748829, 1748861, 1764189, 1764221, 1765213,
    1765245]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 4
  masks := [568157, 568189, 569181, 569213, 584541, 584573, 585565, 585597, 699229, 699261,
    700253, 700285, 715613, 715645, 716637, 716669, 1616733, 1616765, 1617757, 1617789, 1633117,
    1633149, 1634141, 1634173, 1747805, 1747837, 1748829, 1748861, 1764189, 1764221, 1765213,
    1765245]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7101
  vertex := 5
  masks := [1092445, 1092477, 1093469, 1093501, 1108829, 1108861, 1109853, 1109885, 1223517,
    1223549, 1224541, 1224573, 1239901, 1239933, 1240925, 1240957, 1616733, 1616765, 1617757,
    1617789, 1633117, 1633149, 1634141, 1634173, 1747805, 1747837, 1748829, 1748861, 1764189,
    1764221, 1765213, 1765245]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 0
  masks := [43903, 44927, 60287, 61311, 174975, 175999, 191359, 192383, 568191, 569215, 584575,
    585599, 699263, 700287, 715647, 716671, 1092479, 1093503, 1108863, 1109887, 1223551,
    1224575, 1239935, 1240959, 1616767, 1617791, 1633151, 1634175, 1747839, 1748863, 1764223,
    1765247]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 1
  masks := [44895, 44927, 61279, 61311, 175967, 175999, 192351, 192383, 569183, 569215, 585567,
    585599, 700255, 700287, 716639, 716671, 1093471, 1093503, 1109855, 1109887, 1224543,
    1224575, 1240927, 1240959, 1617759, 1617791, 1634143, 1634175, 1748831, 1748863, 1765215,
    1765247]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 2
  masks := [60255, 60287, 61279, 61311, 191327, 191359, 192351, 192383, 584543, 584575, 585567,
    585599, 715615, 715647, 716639, 716671, 1108831, 1108863, 1109855, 1109887, 1239903,
    1239935, 1240927, 1240959, 1633119, 1633151, 1634143, 1634175, 1764191, 1764223, 1765215,
    1765247]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 3
  masks := [174943, 174975, 175967, 175999, 191327, 191359, 192351, 192383, 699231, 699263,
    700255, 700287, 715615, 715647, 716639, 716671, 1223519, 1223551, 1224543, 1224575, 1239903,
    1239935, 1240927, 1240959, 1747807, 1747839, 1748831, 1748863, 1764191, 1764223, 1765215,
    1765247]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 4
  masks := [568159, 568191, 569183, 569215, 584543, 584575, 585567, 585599, 699231, 699263,
    700255, 700287, 715615, 715647, 716639, 716671, 1616735, 1616767, 1617759, 1617791, 1633119,
    1633151, 1634143, 1634175, 1747807, 1747839, 1748831, 1748863, 1764191, 1764223, 1765215,
    1765247]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7103
  vertex := 5
  masks := [1092447, 1092479, 1093471, 1093503, 1108831, 1108863, 1109855, 1109887, 1223519,
    1223551, 1224543, 1224575, 1239903, 1239935, 1240927, 1240959, 1616735, 1616767, 1617759,
    1617791, 1633119, 1633151, 1634143, 1634175, 1747807, 1747839, 1748831, 1748863, 1764191,
    1764223, 1765215, 1765247]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 0
  masks := [44030, 45054, 60414, 61438, 175102, 176126, 191486, 192510, 568318, 569342, 584702,
    585726, 699390, 700414, 715774, 716798, 1092606, 1093630, 1108990, 1110014, 1223678,
    1224702, 1240062, 1241086, 1616894, 1617918, 1633278, 1634302, 1747966, 1748990, 1764350,
    1765374]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 1
  masks := [45022, 45054, 61406, 61438, 176094, 176126, 192478, 192510, 569310, 569342, 585694,
    585726, 700382, 700414, 716766, 716798, 1093598, 1093630, 1109982, 1110014, 1224670,
    1224702, 1241054, 1241086, 1617886, 1617918, 1634270, 1634302, 1748958, 1748990, 1765342,
    1765374]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 2
  masks := [60382, 60414, 61406, 61438, 191454, 191486, 192478, 192510, 584670, 584702, 585694,
    585726, 715742, 715774, 716766, 716798, 1108958, 1108990, 1109982, 1110014, 1240030,
    1240062, 1241054, 1241086, 1633246, 1633278, 1634270, 1634302, 1764318, 1764350, 1765342,
    1765374]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 3
  masks := [175070, 175102, 176094, 176126, 191454, 191486, 192478, 192510, 699358, 699390,
    700382, 700414, 715742, 715774, 716766, 716798, 1223646, 1223678, 1224670, 1224702, 1240030,
    1240062, 1241054, 1241086, 1747934, 1747966, 1748958, 1748990, 1764318, 1764350, 1765342,
    1765374]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 4
  masks := [568286, 568318, 569310, 569342, 584670, 584702, 585694, 585726, 699358, 699390,
    700382, 700414, 715742, 715774, 716766, 716798, 1616862, 1616894, 1617886, 1617918, 1633246,
    1633278, 1634270, 1634302, 1747934, 1747966, 1748958, 1748990, 1764318, 1764350, 1765342,
    1765374]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7166
  vertex := 5
  masks := [1092574, 1092606, 1093598, 1093630, 1108958, 1108990, 1109982, 1110014, 1223646,
    1223678, 1224670, 1224702, 1240030, 1240062, 1241054, 1241086, 1616862, 1616894, 1617886,
    1617918, 1633246, 1633278, 1634270, 1634302, 1747934, 1747966, 1748958, 1748990, 1764318,
    1764350, 1765342, 1765374]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 0
  masks := [44031, 45055, 60415, 61439, 175103, 176127, 191487, 192511, 568319, 569343, 584703,
    585727, 699391, 700415, 715775, 716799, 1092607, 1093631, 1108991, 1110015, 1223679,
    1224703, 1240063, 1241087, 1616895, 1617919, 1633279, 1634303, 1747967, 1748991, 1764351,
    1765375]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 1
  masks := [45023, 45055, 61407, 61439, 176095, 176127, 192479, 192511, 569311, 569343, 585695,
    585727, 700383, 700415, 716767, 716799, 1093599, 1093631, 1109983, 1110015, 1224671,
    1224703, 1241055, 1241087, 1617887, 1617919, 1634271, 1634303, 1748959, 1748991, 1765343,
    1765375]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 2
  masks := [60383, 60415, 61407, 61439, 191455, 191487, 192479, 192511, 584671, 584703, 585695,
    585727, 715743, 715775, 716767, 716799, 1108959, 1108991, 1109983, 1110015, 1240031,
    1240063, 1241055, 1241087, 1633247, 1633279, 1634271, 1634303, 1764319, 1764351, 1765343,
    1765375]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 3
  masks := [175071, 175103, 176095, 176127, 191455, 191487, 192479, 192511, 699359, 699391,
    700383, 700415, 715743, 715775, 716767, 716799, 1223647, 1223679, 1224671, 1224703, 1240031,
    1240063, 1241055, 1241087, 1747935, 1747967, 1748959, 1748991, 1764319, 1764351, 1765343,
    1765375]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 4
  masks := [568287, 568319, 569311, 569343, 584671, 584703, 585695, 585727, 699359, 699391,
    700383, 700415, 715743, 715775, 716767, 716799, 1616863, 1616895, 1617887, 1617919, 1633247,
    1633279, 1634271, 1634303, 1747935, 1747967, 1748959, 1748991, 1764319, 1764351, 1765343,
    1765375]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 7167
  vertex := 5
  masks := [1092575, 1092607, 1093599, 1093631, 1108959, 1108991, 1109983, 1110015, 1223647,
    1223679, 1224671, 1224703, 1240031, 1240063, 1241055, 1241087, 1616863, 1616895, 1617887,
    1617919, 1633247, 1633279, 1634271, 1634303, 1747935, 1747967, 1748959, 1748991, 1764319,
    1764351, 1765343, 1765375]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 0
  masks := [48061, 49085, 64445, 65469, 179133, 180157, 195517, 196541, 572349, 573373, 588733,
    589757, 703421, 704445, 719805, 720829, 1096637, 1097661, 1113021, 1114045, 1227709,
    1228733, 1244093, 1245117, 1620925, 1621949, 1637309, 1638333, 1751997, 1753021, 1768381,
    1769405]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 1
  masks := [49053, 49085, 65437, 65469, 180125, 180157, 196509, 196541, 573341, 573373, 589725,
    589757, 704413, 704445, 720797, 720829, 1097629, 1097661, 1114013, 1114045, 1228701,
    1228733, 1245085, 1245117, 1621917, 1621949, 1638301, 1638333, 1752989, 1753021, 1769373,
    1769405]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 2
  masks := [64413, 64445, 65437, 65469, 195485, 195517, 196509, 196541, 588701, 588733, 589725,
    589757, 719773, 719805, 720797, 720829, 1112989, 1113021, 1114013, 1114045, 1244061,
    1244093, 1245085, 1245117, 1637277, 1637309, 1638301, 1638333, 1768349, 1768381, 1769373,
    1769405]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 3
  masks := [179101, 179133, 180125, 180157, 195485, 195517, 196509, 196541, 703389, 703421,
    704413, 704445, 719773, 719805, 720797, 720829, 1227677, 1227709, 1228701, 1228733, 1244061,
    1244093, 1245085, 1245117, 1751965, 1751997, 1752989, 1753021, 1768349, 1768381, 1769373,
    1769405]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 4
  masks := [572317, 572349, 573341, 573373, 588701, 588733, 589725, 589757, 703389, 703421,
    704413, 704445, 719773, 719805, 720797, 720829, 1620893, 1620925, 1621917, 1621949, 1637277,
    1637309, 1638301, 1638333, 1751965, 1751997, 1752989, 1753021, 1768349, 1768381, 1769373,
    1769405]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8157
  vertex := 5
  masks := [1096605, 1096637, 1097629, 1097661, 1112989, 1113021, 1114013, 1114045, 1227677,
    1227709, 1228701, 1228733, 1244061, 1244093, 1245085, 1245117, 1620893, 1620925, 1621917,
    1621949, 1637277, 1637309, 1638301, 1638333, 1751965, 1751997, 1752989, 1753021, 1768349,
    1768381, 1769373, 1769405]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 0
  masks := [48063, 49087, 64447, 65471, 179135, 180159, 195519, 196543, 572351, 573375, 588735,
    589759, 703423, 704447, 719807, 720831, 1096639, 1097663, 1113023, 1114047, 1227711,
    1228735, 1244095, 1245119, 1620927, 1621951, 1637311, 1638335, 1751999, 1753023, 1768383,
    1769407]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 1
  masks := [49055, 49087, 65439, 65471, 180127, 180159, 196511, 196543, 573343, 573375, 589727,
    589759, 704415, 704447, 720799, 720831, 1097631, 1097663, 1114015, 1114047, 1228703,
    1228735, 1245087, 1245119, 1621919, 1621951, 1638303, 1638335, 1752991, 1753023, 1769375,
    1769407]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 2
  masks := [64415, 64447, 65439, 65471, 195487, 195519, 196511, 196543, 588703, 588735, 589727,
    589759, 719775, 719807, 720799, 720831, 1112991, 1113023, 1114015, 1114047, 1244063,
    1244095, 1245087, 1245119, 1637279, 1637311, 1638303, 1638335, 1768351, 1768383, 1769375,
    1769407]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 3
  masks := [179103, 179135, 180127, 180159, 195487, 195519, 196511, 196543, 703391, 703423,
    704415, 704447, 719775, 719807, 720799, 720831, 1227679, 1227711, 1228703, 1228735, 1244063,
    1244095, 1245087, 1245119, 1751967, 1751999, 1752991, 1753023, 1768351, 1768383, 1769375,
    1769407]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 4
  masks := [572319, 572351, 573343, 573375, 588703, 588735, 589727, 589759, 703391, 703423,
    704415, 704447, 719775, 719807, 720799, 720831, 1620895, 1620927, 1621919, 1621951, 1637279,
    1637311, 1638303, 1638335, 1751967, 1751999, 1752991, 1753023, 1768351, 1768383, 1769375,
    1769407]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8159
  vertex := 5
  masks := [1096607, 1096639, 1097631, 1097663, 1112991, 1113023, 1114015, 1114047, 1227679,
    1227711, 1228703, 1228735, 1244063, 1244095, 1245087, 1245119, 1620895, 1620927, 1621919,
    1621951, 1637279, 1637311, 1638303, 1638335, 1751967, 1751999, 1752991, 1753023, 1768351,
    1768383, 1769375, 1769407]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 0
  masks := [48127, 49151, 64511, 65535, 179199, 180223, 195583, 196607, 572415, 573439, 588799,
    589823, 703487, 704511, 719871, 720895, 1096703, 1097727, 1113087, 1114111, 1227775,
    1228799, 1244159, 1245183, 1620991, 1622015, 1637375, 1638399, 1752063, 1753087, 1768447,
    1769471]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 1
  masks := [49119, 49151, 65503, 65535, 180191, 180223, 196575, 196607, 573407, 573439, 589791,
    589823, 704479, 704511, 720863, 720895, 1097695, 1097727, 1114079, 1114111, 1228767,
    1228799, 1245151, 1245183, 1621983, 1622015, 1638367, 1638399, 1753055, 1753087, 1769439,
    1769471]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 2
  masks := [64479, 64511, 65503, 65535, 195551, 195583, 196575, 196607, 588767, 588799, 589791,
    589823, 719839, 719871, 720863, 720895, 1113055, 1113087, 1114079, 1114111, 1244127,
    1244159, 1245151, 1245183, 1637343, 1637375, 1638367, 1638399, 1768415, 1768447, 1769439,
    1769471]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 3
  masks := [179167, 179199, 180191, 180223, 195551, 195583, 196575, 196607, 703455, 703487,
    704479, 704511, 719839, 719871, 720863, 720895, 1227743, 1227775, 1228767, 1228799, 1244127,
    1244159, 1245151, 1245183, 1752031, 1752063, 1753055, 1753087, 1768415, 1768447, 1769439,
    1769471]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 4
  masks := [572383, 572415, 573407, 573439, 588767, 588799, 589791, 589823, 703455, 703487,
    704479, 704511, 719839, 719871, 720863, 720895, 1620959, 1620991, 1621983, 1622015, 1637343,
    1637375, 1638367, 1638399, 1752031, 1752063, 1753055, 1753087, 1768415, 1768447, 1769439,
    1769471]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 8191
  vertex := 5
  masks := [1096671, 1096703, 1097695, 1097727, 1113055, 1113087, 1114079, 1114111, 1227743,
    1227775, 1228767, 1228799, 1244127, 1244159, 1245151, 1245183, 1620959, 1620991, 1621983,
    1622015, 1637343, 1637375, 1638367, 1638399, 1752031, 1752063, 1753055, 1753087, 1768415,
    1768447, 1769439, 1769471]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 0
  masks := [111614, 112638, 127998, 129022, 242686, 243710, 259070, 260094, 635902, 636926,
    652286, 653310, 766974, 767998, 783358, 784382, 1160190, 1161214, 1176574, 1177598, 1291262,
    1292286, 1307646, 1308670, 1684478, 1685502, 1700862, 1701886, 1815550, 1816574, 1831934,
    1832958]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 1
  masks := [112606, 112638, 128990, 129022, 243678, 243710, 260062, 260094, 636894, 636926,
    653278, 653310, 767966, 767998, 784350, 784382, 1161182, 1161214, 1177566, 1177598, 1292254,
    1292286, 1308638, 1308670, 1685470, 1685502, 1701854, 1701886, 1816542, 1816574, 1832926,
    1832958]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 2
  masks := [127966, 127998, 128990, 129022, 259038, 259070, 260062, 260094, 652254, 652286,
    653278, 653310, 783326, 783358, 784350, 784382, 1176542, 1176574, 1177566, 1177598, 1307614,
    1307646, 1308638, 1308670, 1700830, 1700862, 1701854, 1701886, 1831902, 1831934, 1832926,
    1832958]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 3
  masks := [242654, 242686, 243678, 243710, 259038, 259070, 260062, 260094, 766942, 766974,
    767966, 767998, 783326, 783358, 784350, 784382, 1291230, 1291262, 1292254, 1292286, 1307614,
    1307646, 1308638, 1308670, 1815518, 1815550, 1816542, 1816574, 1831902, 1831934, 1832926,
    1832958]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 4
  masks := [635870, 635902, 636894, 636926, 652254, 652286, 653278, 653310, 766942, 766974,
    767966, 767998, 783326, 783358, 784350, 784382, 1684446, 1684478, 1685470, 1685502, 1700830,
    1700862, 1701854, 1701886, 1815518, 1815550, 1816542, 1816574, 1831902, 1831934, 1832926,
    1832958]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15870
  vertex := 5
  masks := [1160158, 1160190, 1161182, 1161214, 1176542, 1176574, 1177566, 1177598, 1291230,
    1291262, 1292254, 1292286, 1307614, 1307646, 1308638, 1308670, 1684446, 1684478, 1685470,
    1685502, 1700830, 1700862, 1701854, 1701886, 1815518, 1815550, 1816542, 1816574, 1831902,
    1831934, 1832926, 1832958]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 0
  masks := [111615, 112639, 127999, 129023, 242687, 243711, 259071, 260095, 635903, 636927,
    652287, 653311, 766975, 767999, 783359, 784383, 1160191, 1161215, 1176575, 1177599, 1291263,
    1292287, 1307647, 1308671, 1684479, 1685503, 1700863, 1701887, 1815551, 1816575, 1831935,
    1832959]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 1
  masks := [112607, 112639, 128991, 129023, 243679, 243711, 260063, 260095, 636895, 636927,
    653279, 653311, 767967, 767999, 784351, 784383, 1161183, 1161215, 1177567, 1177599, 1292255,
    1292287, 1308639, 1308671, 1685471, 1685503, 1701855, 1701887, 1816543, 1816575, 1832927,
    1832959]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 2
  masks := [127967, 127999, 128991, 129023, 259039, 259071, 260063, 260095, 652255, 652287,
    653279, 653311, 783327, 783359, 784351, 784383, 1176543, 1176575, 1177567, 1177599, 1307615,
    1307647, 1308639, 1308671, 1700831, 1700863, 1701855, 1701887, 1831903, 1831935, 1832927,
    1832959]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 3
  masks := [242655, 242687, 243679, 243711, 259039, 259071, 260063, 260095, 766943, 766975,
    767967, 767999, 783327, 783359, 784351, 784383, 1291231, 1291263, 1292255, 1292287, 1307615,
    1307647, 1308639, 1308671, 1815519, 1815551, 1816543, 1816575, 1831903, 1831935, 1832927,
    1832959]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 4
  masks := [635871, 635903, 636895, 636927, 652255, 652287, 653279, 653311, 766943, 766975,
    767967, 767999, 783327, 783359, 784351, 784383, 1684447, 1684479, 1685471, 1685503, 1700831,
    1700863, 1701855, 1701887, 1815519, 1815551, 1816543, 1816575, 1831903, 1831935, 1832927,
    1832959]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 15871
  vertex := 5
  masks := [1160159, 1160191, 1161183, 1161215, 1176543, 1176575, 1177567, 1177599, 1291231,
    1291263, 1292255, 1292287, 1307615, 1307647, 1308639, 1308671, 1684447, 1684479, 1685471,
    1685503, 1700831, 1700863, 1701855, 1701887, 1815519, 1815551, 1816543, 1816575, 1831903,
    1831935, 1832927, 1832959]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 0
  masks := [113663, 114687, 130047, 131071, 244735, 245759, 261119, 262143, 637951, 638975,
    654335, 655359, 769023, 770047, 785407, 786431, 1162239, 1163263, 1178623, 1179647, 1293311,
    1294335, 1309695, 1310719, 1686527, 1687551, 1702911, 1703935, 1817599, 1818623, 1833983,
    1835007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 1
  masks := [114655, 114687, 131039, 131071, 245727, 245759, 262111, 262143, 638943, 638975,
    655327, 655359, 770015, 770047, 786399, 786431, 1163231, 1163263, 1179615, 1179647, 1294303,
    1294335, 1310687, 1310719, 1687519, 1687551, 1703903, 1703935, 1818591, 1818623, 1834975,
    1835007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 2
  masks := [130015, 130047, 131039, 131071, 261087, 261119, 262111, 262143, 654303, 654335,
    655327, 655359, 785375, 785407, 786399, 786431, 1178591, 1178623, 1179615, 1179647, 1309663,
    1309695, 1310687, 1310719, 1702879, 1702911, 1703903, 1703935, 1833951, 1833983, 1834975,
    1835007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 3
  masks := [244703, 244735, 245727, 245759, 261087, 261119, 262111, 262143, 768991, 769023,
    770015, 770047, 785375, 785407, 786399, 786431, 1293279, 1293311, 1294303, 1294335, 1309663,
    1309695, 1310687, 1310719, 1817567, 1817599, 1818591, 1818623, 1833951, 1833983, 1834975,
    1835007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 4
  masks := [637919, 637951, 638943, 638975, 654303, 654335, 655327, 655359, 768991, 769023,
    770015, 770047, 785375, 785407, 786399, 786431, 1686495, 1686527, 1687519, 1687551, 1702879,
    1702911, 1703903, 1703935, 1817567, 1817599, 1818591, 1818623, 1833951, 1833983, 1834975,
    1835007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 16383
  vertex := 5
  masks := [1162207, 1162239, 1163231, 1163263, 1178591, 1178623, 1179615, 1179647, 1293279,
    1293311, 1294303, 1294335, 1309663, 1309695, 1310687, 1310719, 1686495, 1686527, 1687519,
    1687551, 1702879, 1702911, 1703903, 1703935, 1817567, 1817599, 1818591, 1818623, 1833951,
    1833983, 1834975, 1835007]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 0
  masks := [375807, 376831, 392191, 393215, 506879, 507903, 523263, 524287, 900095, 901119,
    916479, 917503, 1031167, 1032191, 1047551, 1048575, 1424383, 1425407, 1440767, 1441791,
    1555455, 1556479, 1571839, 1572863, 1948671, 1949695, 1965055, 1966079, 2079743, 2080767,
    2096127, 2097151]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 1
  masks := [376799, 376831, 393183, 393215, 507871, 507903, 524255, 524287, 901087, 901119,
    917471, 917503, 1032159, 1032191, 1048543, 1048575, 1425375, 1425407, 1441759, 1441791,
    1556447, 1556479, 1572831, 1572863, 1949663, 1949695, 1966047, 1966079, 2080735, 2080767,
    2097119, 2097151]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 2
  masks := [392159, 392191, 393183, 393215, 523231, 523263, 524255, 524287, 916447, 916479,
    917471, 917503, 1047519, 1047551, 1048543, 1048575, 1440735, 1440767, 1441759, 1441791,
    1571807, 1571839, 1572831, 1572863, 1965023, 1965055, 1966047, 1966079, 2096095, 2096127,
    2097119, 2097151]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 3
  masks := [506847, 506879, 507871, 507903, 523231, 523263, 524255, 524287, 1031135, 1031167,
    1032159, 1032191, 1047519, 1047551, 1048543, 1048575, 1555423, 1555455, 1556447, 1556479,
    1571807, 1571839, 1572831, 1572863, 2079711, 2079743, 2080735, 2080767, 2096095, 2096127,
    2097119, 2097151]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 4
  masks := [900063, 900095, 901087, 901119, 916447, 916479, 917471, 917503, 1031135, 1031167,
    1032159, 1032191, 1047519, 1047551, 1048543, 1048575, 1948639, 1948671, 1949663, 1949695,
    1965023, 1965055, 1966047, 1966079, 2079711, 2079743, 2080735, 2080767, 2096095, 2096127,
    2097119, 2097151]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 32767
  vertex := 5
  masks := [1424351, 1424383, 1425375, 1425407, 1440735, 1440767, 1441759, 1441791, 1555423,
    1555455, 1556447, 1556479, 1571807, 1571839, 1572831, 1572863, 1948639, 1948671, 1949663,
    1949695, 1965023, 1965055, 1966047, 1966079, 2079711, 2079743, 2080735, 2080767, 2096095,
    2096127, 2097119, 2097151]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767
end
