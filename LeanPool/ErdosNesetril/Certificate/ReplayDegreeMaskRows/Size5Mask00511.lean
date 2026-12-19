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
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 511
  vertex := 0
  masks := [1791, 2047, 3839, 4095, 9983, 10239, 12031, 12287, 18175, 18431, 20223, 20479,
    26367, 26623, 28415, 28671]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 511
  vertex := 1
  masks := [2031, 2047, 4079, 4095, 10223, 10239, 12271, 12287, 18415, 18431, 20463, 20479,
    26607, 26623, 28655, 28671]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 511
  vertex := 2
  masks := [3823, 3839, 4079, 4095, 12015, 12031, 12271, 12287, 20207, 20223, 20463, 20479,
    28399, 28415, 28655, 28671]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 511
  vertex := 3
  masks := [9967, 9983, 10223, 10239, 12015, 12031, 12271, 12287, 26351, 26367, 26607, 26623,
    28399, 28415, 28655, 28671]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 511
  vertex := 4
  masks := [18159, 18175, 18415, 18431, 20207, 20223, 20463, 20479, 26351, 26367, 26607, 26623,
    28399, 28415, 28655, 28671]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 1023
  vertex := 0
  masks := [5887, 6143, 7935, 8191, 14079, 14335, 16127, 16383, 22271, 22527, 24319, 24575,
    30463, 30719, 32511, 32767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 1023
  vertex := 1
  masks := [6127, 6143, 8175, 8191, 14319, 14335, 16367, 16383, 22511, 22527, 24559, 24575,
    30703, 30719, 32751, 32767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 1023
  vertex := 2
  masks := [7919, 7935, 8175, 8191, 16111, 16127, 16367, 16383, 24303, 24319, 24559, 24575,
    32495, 32511, 32751, 32767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 1023
  vertex := 3
  masks := [14063, 14079, 14319, 14335, 16111, 16127, 16367, 16383, 30447, 30463, 30703, 30719,
    32495, 32511, 32751, 32767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 1023
  vertex := 4
  masks := [22255, 22271, 22511, 22527, 24303, 24319, 24559, 24575, 30447, 30463, 30703, 30719,
    32495, 32511, 32751, 32767]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 0
  masks := [2303, 3327, 18687, 19711, 133375, 134399, 149759, 150783, 526591, 527615, 542975,
    543999, 657663, 658687, 674047, 675071, 1050879, 1051903, 1067263, 1068287, 1181951,
    1182975, 1198335, 1199359, 1575167, 1576191, 1591551, 1592575, 1706239, 1707263, 1722623,
    1723647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 1
  masks := [3295, 3327, 19679, 19711, 134367, 134399, 150751, 150783, 527583, 527615, 543967,
    543999, 658655, 658687, 675039, 675071, 1051871, 1051903, 1068255, 1068287, 1182943,
    1182975, 1199327, 1199359, 1576159, 1576191, 1592543, 1592575, 1707231, 1707263, 1723615,
    1723647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 2
  masks := [18655, 18687, 19679, 19711, 149727, 149759, 150751, 150783, 542943, 542975, 543967,
    543999, 674015, 674047, 675039, 675071, 1067231, 1067263, 1068255, 1068287, 1198303,
    1198335, 1199327, 1199359, 1591519, 1591551, 1592543, 1592575, 1722591, 1722623, 1723615,
    1723647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 3
  masks := [133343, 133375, 134367, 134399, 149727, 149759, 150751, 150783, 657631, 657663,
    658655, 658687, 674015, 674047, 675039, 675071, 1181919, 1181951, 1182943, 1182975, 1198303,
    1198335, 1199327, 1199359, 1706207, 1706239, 1707231, 1707263, 1722591, 1722623, 1723615,
    1723647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 4
  masks := [526559, 526591, 527583, 527615, 542943, 542975, 543967, 543999, 657631, 657663,
    658655, 658687, 674015, 674047, 675039, 675071, 1575135, 1575167, 1576159, 1576191, 1591519,
    1591551, 1592543, 1592575, 1706207, 1706239, 1707231, 1707263, 1722591, 1722623, 1723615,
    1723647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 639
  vertex := 5
  masks := [1050847, 1050879, 1051871, 1051903, 1067231, 1067263, 1068255, 1068287, 1181919,
    1181951, 1182943, 1182975, 1198303, 1198335, 1199327, 1199359, 1575135, 1575167, 1576159,
    1576191, 1591519, 1591551, 1592543, 1592575, 1706207, 1706239, 1707231, 1707263, 1722591,
    1722623, 1723615, 1723647]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 0
  masks := [2355, 3379, 18739, 19763, 133427, 134451, 149811, 150835, 526643, 527667, 543027,
    544051, 657715, 658739, 674099, 675123, 1050931, 1051955, 1067315, 1068339, 1182003,
    1183027, 1198387, 1199411, 1575219, 1576243, 1591603, 1592627, 1706291, 1707315, 1722675,
    1723699]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 1
  masks := [3347, 3379, 19731, 19763, 134419, 134451, 150803, 150835, 527635, 527667, 544019,
    544051, 658707, 658739, 675091, 675123, 1051923, 1051955, 1068307, 1068339, 1182995,
    1183027, 1199379, 1199411, 1576211, 1576243, 1592595, 1592627, 1707283, 1707315, 1723667,
    1723699]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 2
  masks := [18707, 18739, 19731, 19763, 149779, 149811, 150803, 150835, 542995, 543027, 544019,
    544051, 674067, 674099, 675091, 675123, 1067283, 1067315, 1068307, 1068339, 1198355,
    1198387, 1199379, 1199411, 1591571, 1591603, 1592595, 1592627, 1722643, 1722675, 1723667,
    1723699]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 3
  masks := [133395, 133427, 134419, 134451, 149779, 149811, 150803, 150835, 657683, 657715,
    658707, 658739, 674067, 674099, 675091, 675123, 1181971, 1182003, 1182995, 1183027, 1198355,
    1198387, 1199379, 1199411, 1706259, 1706291, 1707283, 1707315, 1722643, 1722675, 1723667,
    1723699]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 4
  masks := [526611, 526643, 527635, 527667, 542995, 543027, 544019, 544051, 657683, 657715,
    658707, 658739, 674067, 674099, 675091, 675123, 1575187, 1575219, 1576211, 1576243, 1591571,
    1591603, 1592595, 1592627, 1706259, 1706291, 1707283, 1707315, 1722643, 1722675, 1723667,
    1723699]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 659
  vertex := 5
  masks := [1050899, 1050931, 1051923, 1051955, 1067283, 1067315, 1068307, 1068339, 1181971,
    1182003, 1182995, 1183027, 1198355, 1198387, 1199379, 1199411, 1575187, 1575219, 1576211,
    1576243, 1591571, 1591603, 1592595, 1592627, 1706259, 1706291, 1707283, 1707315, 1722643,
    1722675, 1723667, 1723699]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 0
  masks := [2359, 3383, 18743, 19767, 133431, 134455, 149815, 150839, 526647, 527671, 543031,
    544055, 657719, 658743, 674103, 675127, 1050935, 1051959, 1067319, 1068343, 1182007,
    1183031, 1198391, 1199415, 1575223, 1576247, 1591607, 1592631, 1706295, 1707319, 1722679,
    1723703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 1
  masks := [3351, 3383, 19735, 19767, 134423, 134455, 150807, 150839, 527639, 527671, 544023,
    544055, 658711, 658743, 675095, 675127, 1051927, 1051959, 1068311, 1068343, 1182999,
    1183031, 1199383, 1199415, 1576215, 1576247, 1592599, 1592631, 1707287, 1707319, 1723671,
    1723703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 2
  masks := [18711, 18743, 19735, 19767, 149783, 149815, 150807, 150839, 542999, 543031, 544023,
    544055, 674071, 674103, 675095, 675127, 1067287, 1067319, 1068311, 1068343, 1198359,
    1198391, 1199383, 1199415, 1591575, 1591607, 1592599, 1592631, 1722647, 1722679, 1723671,
    1723703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 3
  masks := [133399, 133431, 134423, 134455, 149783, 149815, 150807, 150839, 657687, 657719,
    658711, 658743, 674071, 674103, 675095, 675127, 1181975, 1182007, 1182999, 1183031, 1198359,
    1198391, 1199383, 1199415, 1706263, 1706295, 1707287, 1707319, 1722647, 1722679, 1723671,
    1723703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 4
  masks := [526615, 526647, 527639, 527671, 542999, 543031, 544023, 544055, 657687, 657719,
    658711, 658743, 674071, 674103, 675095, 675127, 1575191, 1575223, 1576215, 1576247, 1591575,
    1591607, 1592599, 1592631, 1706263, 1706295, 1707287, 1707319, 1722647, 1722679, 1723671,
    1723703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 663
  vertex := 5
  masks := [1050903, 1050935, 1051927, 1051959, 1067287, 1067319, 1068311, 1068343, 1181975,
    1182007, 1182999, 1183031, 1198359, 1198391, 1199383, 1199415, 1575191, 1575223, 1576215,
    1576247, 1591575, 1591607, 1592599, 1592631, 1706263, 1706295, 1707287, 1707319, 1722647,
    1722679, 1723671, 1723703]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 0
  masks := [2367, 3391, 18751, 19775, 133439, 134463, 149823, 150847, 526655, 527679, 543039,
    544063, 657727, 658751, 674111, 675135, 1050943, 1051967, 1067327, 1068351, 1182015,
    1183039, 1198399, 1199423, 1575231, 1576255, 1591615, 1592639, 1706303, 1707327, 1722687,
    1723711]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 1
  masks := [3359, 3391, 19743, 19775, 134431, 134463, 150815, 150847, 527647, 527679, 544031,
    544063, 658719, 658751, 675103, 675135, 1051935, 1051967, 1068319, 1068351, 1183007,
    1183039, 1199391, 1199423, 1576223, 1576255, 1592607, 1592639, 1707295, 1707327, 1723679,
    1723711]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 2
  masks := [18719, 18751, 19743, 19775, 149791, 149823, 150815, 150847, 543007, 543039, 544031,
    544063, 674079, 674111, 675103, 675135, 1067295, 1067327, 1068319, 1068351, 1198367,
    1198399, 1199391, 1199423, 1591583, 1591615, 1592607, 1592639, 1722655, 1722687, 1723679,
    1723711]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 3
  masks := [133407, 133439, 134431, 134463, 149791, 149823, 150815, 150847, 657695, 657727,
    658719, 658751, 674079, 674111, 675103, 675135, 1181983, 1182015, 1183007, 1183039, 1198367,
    1198399, 1199391, 1199423, 1706271, 1706303, 1707295, 1707327, 1722655, 1722687, 1723679,
    1723711]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 4
  masks := [526623, 526655, 527647, 527679, 543007, 543039, 544031, 544063, 657695, 657727,
    658719, 658751, 674079, 674111, 675103, 675135, 1575199, 1575231, 1576223, 1576255, 1591583,
    1591615, 1592607, 1592639, 1706271, 1706303, 1707295, 1707327, 1722655, 1722687, 1723679,
    1723711]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 671
  vertex := 5
  masks := [1050911, 1050943, 1051935, 1051967, 1067295, 1067327, 1068319, 1068351, 1181983,
    1182015, 1183007, 1183039, 1198367, 1198399, 1199391, 1199423, 1575199, 1575231, 1576223,
    1576255, 1591583, 1591615, 1592607, 1592639, 1706271, 1706303, 1707295, 1707327, 1722655,
    1722687, 1723679, 1723711]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 0
  masks := [2419, 3443, 18803, 19827, 133491, 134515, 149875, 150899, 526707, 527731, 543091,
    544115, 657779, 658803, 674163, 675187, 1050995, 1052019, 1067379, 1068403, 1182067,
    1183091, 1198451, 1199475, 1575283, 1576307, 1591667, 1592691, 1706355, 1707379, 1722739,
    1723763]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 1
  masks := [3411, 3443, 19795, 19827, 134483, 134515, 150867, 150899, 527699, 527731, 544083,
    544115, 658771, 658803, 675155, 675187, 1051987, 1052019, 1068371, 1068403, 1183059,
    1183091, 1199443, 1199475, 1576275, 1576307, 1592659, 1592691, 1707347, 1707379, 1723731,
    1723763]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 2
  masks := [18771, 18803, 19795, 19827, 149843, 149875, 150867, 150899, 543059, 543091, 544083,
    544115, 674131, 674163, 675155, 675187, 1067347, 1067379, 1068371, 1068403, 1198419,
    1198451, 1199443, 1199475, 1591635, 1591667, 1592659, 1592691, 1722707, 1722739, 1723731,
    1723763]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 3
  masks := [133459, 133491, 134483, 134515, 149843, 149875, 150867, 150899, 657747, 657779,
    658771, 658803, 674131, 674163, 675155, 675187, 1182035, 1182067, 1183059, 1183091, 1198419,
    1198451, 1199443, 1199475, 1706323, 1706355, 1707347, 1707379, 1722707, 1722739, 1723731,
    1723763]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 4
  masks := [526675, 526707, 527699, 527731, 543059, 543091, 544083, 544115, 657747, 657779,
    658771, 658803, 674131, 674163, 675155, 675187, 1575251, 1575283, 1576275, 1576307, 1591635,
    1591667, 1592659, 1592691, 1706323, 1706355, 1707347, 1707379, 1722707, 1722739, 1723731,
    1723763]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 691
  vertex := 5
  masks := [1050963, 1050995, 1051987, 1052019, 1067347, 1067379, 1068371, 1068403, 1182035,
    1182067, 1183059, 1183091, 1198419, 1198451, 1199443, 1199475, 1575251, 1575283, 1576275,
    1576307, 1591635, 1591667, 1592659, 1592691, 1706323, 1706355, 1707347, 1707379, 1722707,
    1722739, 1723731, 1723763]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 0
  masks := [2420, 3444, 18804, 19828, 133492, 134516, 149876, 150900, 526708, 527732, 543092,
    544116, 657780, 658804, 674164, 675188, 1050996, 1052020, 1067380, 1068404, 1182068,
    1183092, 1198452, 1199476, 1575284, 1576308, 1591668, 1592692, 1706356, 1707380, 1722740,
    1723764]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 1
  masks := [3412, 3444, 19796, 19828, 134484, 134516, 150868, 150900, 527700, 527732, 544084,
    544116, 658772, 658804, 675156, 675188, 1051988, 1052020, 1068372, 1068404, 1183060,
    1183092, 1199444, 1199476, 1576276, 1576308, 1592660, 1592692, 1707348, 1707380, 1723732,
    1723764]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 2
  masks := [18772, 18804, 19796, 19828, 149844, 149876, 150868, 150900, 543060, 543092, 544084,
    544116, 674132, 674164, 675156, 675188, 1067348, 1067380, 1068372, 1068404, 1198420,
    1198452, 1199444, 1199476, 1591636, 1591668, 1592660, 1592692, 1722708, 1722740, 1723732,
    1723764]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 3
  masks := [133460, 133492, 134484, 134516, 149844, 149876, 150868, 150900, 657748, 657780,
    658772, 658804, 674132, 674164, 675156, 675188, 1182036, 1182068, 1183060, 1183092, 1198420,
    1198452, 1199444, 1199476, 1706324, 1706356, 1707348, 1707380, 1722708, 1722740, 1723732,
    1723764]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 4
  masks := [526676, 526708, 527700, 527732, 543060, 543092, 544084, 544116, 657748, 657780,
    658772, 658804, 674132, 674164, 675156, 675188, 1575252, 1575284, 1576276, 1576308, 1591636,
    1591668, 1592660, 1592692, 1706324, 1706356, 1707348, 1707380, 1722708, 1722740, 1723732,
    1723764]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 692
  vertex := 5
  masks := [1050964, 1050996, 1051988, 1052020, 1067348, 1067380, 1068372, 1068404, 1182036,
    1182068, 1183060, 1183092, 1198420, 1198452, 1199444, 1199476, 1575252, 1575284, 1576276,
    1576308, 1591636, 1591668, 1592660, 1592692, 1706324, 1706356, 1707348, 1707380, 1722708,
    1722740, 1723732, 1723764]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 0
  masks := [2421, 3445, 18805, 19829, 133493, 134517, 149877, 150901, 526709, 527733, 543093,
    544117, 657781, 658805, 674165, 675189, 1050997, 1052021, 1067381, 1068405, 1182069,
    1183093, 1198453, 1199477, 1575285, 1576309, 1591669, 1592693, 1706357, 1707381, 1722741,
    1723765]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 1
  masks := [3413, 3445, 19797, 19829, 134485, 134517, 150869, 150901, 527701, 527733, 544085,
    544117, 658773, 658805, 675157, 675189, 1051989, 1052021, 1068373, 1068405, 1183061,
    1183093, 1199445, 1199477, 1576277, 1576309, 1592661, 1592693, 1707349, 1707381, 1723733,
    1723765]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 2
  masks := [18773, 18805, 19797, 19829, 149845, 149877, 150869, 150901, 543061, 543093, 544085,
    544117, 674133, 674165, 675157, 675189, 1067349, 1067381, 1068373, 1068405, 1198421,
    1198453, 1199445, 1199477, 1591637, 1591669, 1592661, 1592693, 1722709, 1722741, 1723733,
    1723765]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 3
  masks := [133461, 133493, 134485, 134517, 149845, 149877, 150869, 150901, 657749, 657781,
    658773, 658805, 674133, 674165, 675157, 675189, 1182037, 1182069, 1183061, 1183093, 1198421,
    1198453, 1199445, 1199477, 1706325, 1706357, 1707349, 1707381, 1722709, 1722741, 1723733,
    1723765]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 4
  masks := [526677, 526709, 527701, 527733, 543061, 543093, 544085, 544117, 657749, 657781,
    658773, 658805, 674133, 674165, 675157, 675189, 1575253, 1575285, 1576277, 1576309, 1591637,
    1591669, 1592661, 1592693, 1706325, 1706357, 1707349, 1707381, 1722709, 1722741, 1723733,
    1723765]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 693
  vertex := 5
  masks := [1050965, 1050997, 1051989, 1052021, 1067349, 1067381, 1068373, 1068405, 1182037,
    1182069, 1183061, 1183093, 1198421, 1198453, 1199445, 1199477, 1575253, 1575285, 1576277,
    1576309, 1591637, 1591669, 1592661, 1592693, 1706325, 1706357, 1707349, 1707381, 1722709,
    1722741, 1723733, 1723765]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 0
  masks := [2422, 3446, 18806, 19830, 133494, 134518, 149878, 150902, 526710, 527734, 543094,
    544118, 657782, 658806, 674166, 675190, 1050998, 1052022, 1067382, 1068406, 1182070,
    1183094, 1198454, 1199478, 1575286, 1576310, 1591670, 1592694, 1706358, 1707382, 1722742,
    1723766]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 1
  masks := [3414, 3446, 19798, 19830, 134486, 134518, 150870, 150902, 527702, 527734, 544086,
    544118, 658774, 658806, 675158, 675190, 1051990, 1052022, 1068374, 1068406, 1183062,
    1183094, 1199446, 1199478, 1576278, 1576310, 1592662, 1592694, 1707350, 1707382, 1723734,
    1723766]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 2
  masks := [18774, 18806, 19798, 19830, 149846, 149878, 150870, 150902, 543062, 543094, 544086,
    544118, 674134, 674166, 675158, 675190, 1067350, 1067382, 1068374, 1068406, 1198422,
    1198454, 1199446, 1199478, 1591638, 1591670, 1592662, 1592694, 1722710, 1722742, 1723734,
    1723766]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 3
  masks := [133462, 133494, 134486, 134518, 149846, 149878, 150870, 150902, 657750, 657782,
    658774, 658806, 674134, 674166, 675158, 675190, 1182038, 1182070, 1183062, 1183094, 1198422,
    1198454, 1199446, 1199478, 1706326, 1706358, 1707350, 1707382, 1722710, 1722742, 1723734,
    1723766]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 4
  masks := [526678, 526710, 527702, 527734, 543062, 543094, 544086, 544118, 657750, 657782,
    658774, 658806, 674134, 674166, 675158, 675190, 1575254, 1575286, 1576278, 1576310, 1591638,
    1591670, 1592662, 1592694, 1706326, 1706358, 1707350, 1707382, 1722710, 1722742, 1723734,
    1723766]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 694
  vertex := 5
  masks := [1050966, 1050998, 1051990, 1052022, 1067350, 1067382, 1068374, 1068406, 1182038,
    1182070, 1183062, 1183094, 1198422, 1198454, 1199446, 1199478, 1575254, 1575286, 1576278,
    1576310, 1591638, 1591670, 1592662, 1592694, 1706326, 1706358, 1707350, 1707382, 1722710,
    1722742, 1723734, 1723766]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 0
  masks := [2423, 3447, 18807, 19831, 133495, 134519, 149879, 150903, 526711, 527735, 543095,
    544119, 657783, 658807, 674167, 675191, 1050999, 1052023, 1067383, 1068407, 1182071,
    1183095, 1198455, 1199479, 1575287, 1576311, 1591671, 1592695, 1706359, 1707383, 1722743,
    1723767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 1
  masks := [3415, 3447, 19799, 19831, 134487, 134519, 150871, 150903, 527703, 527735, 544087,
    544119, 658775, 658807, 675159, 675191, 1051991, 1052023, 1068375, 1068407, 1183063,
    1183095, 1199447, 1199479, 1576279, 1576311, 1592663, 1592695, 1707351, 1707383, 1723735,
    1723767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 2
  masks := [18775, 18807, 19799, 19831, 149847, 149879, 150871, 150903, 543063, 543095, 544087,
    544119, 674135, 674167, 675159, 675191, 1067351, 1067383, 1068375, 1068407, 1198423,
    1198455, 1199447, 1199479, 1591639, 1591671, 1592663, 1592695, 1722711, 1722743, 1723735,
    1723767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 3
  masks := [133463, 133495, 134487, 134519, 149847, 149879, 150871, 150903, 657751, 657783,
    658775, 658807, 674135, 674167, 675159, 675191, 1182039, 1182071, 1183063, 1183095, 1198423,
    1198455, 1199447, 1199479, 1706327, 1706359, 1707351, 1707383, 1722711, 1722743, 1723735,
    1723767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 4
  masks := [526679, 526711, 527703, 527735, 543063, 543095, 544087, 544119, 657751, 657783,
    658775, 658807, 674135, 674167, 675159, 675191, 1575255, 1575287, 1576279, 1576311, 1591639,
    1591671, 1592663, 1592695, 1706327, 1706359, 1707351, 1707383, 1722711, 1722743, 1723735,
    1723767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 695
  vertex := 5
  masks := [1050967, 1050999, 1051991, 1052023, 1067351, 1067383, 1068375, 1068407, 1182039,
    1182071, 1183063, 1183095, 1198423, 1198455, 1199447, 1199479, 1575255, 1575287, 1576279,
    1576311, 1591639, 1591671, 1592663, 1592695, 1706327, 1706359, 1707351, 1707383, 1722711,
    1722743, 1723735, 1723767]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 0
  masks := [2428, 3452, 18812, 19836, 133500, 134524, 149884, 150908, 526716, 527740, 543100,
    544124, 657788, 658812, 674172, 675196, 1051004, 1052028, 1067388, 1068412, 1182076,
    1183100, 1198460, 1199484, 1575292, 1576316, 1591676, 1592700, 1706364, 1707388, 1722748,
    1723772]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 1
  masks := [3420, 3452, 19804, 19836, 134492, 134524, 150876, 150908, 527708, 527740, 544092,
    544124, 658780, 658812, 675164, 675196, 1051996, 1052028, 1068380, 1068412, 1183068,
    1183100, 1199452, 1199484, 1576284, 1576316, 1592668, 1592700, 1707356, 1707388, 1723740,
    1723772]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 2
  masks := [18780, 18812, 19804, 19836, 149852, 149884, 150876, 150908, 543068, 543100, 544092,
    544124, 674140, 674172, 675164, 675196, 1067356, 1067388, 1068380, 1068412, 1198428,
    1198460, 1199452, 1199484, 1591644, 1591676, 1592668, 1592700, 1722716, 1722748, 1723740,
    1723772]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 3
  masks := [133468, 133500, 134492, 134524, 149852, 149884, 150876, 150908, 657756, 657788,
    658780, 658812, 674140, 674172, 675164, 675196, 1182044, 1182076, 1183068, 1183100, 1198428,
    1198460, 1199452, 1199484, 1706332, 1706364, 1707356, 1707388, 1722716, 1722748, 1723740,
    1723772]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 4
  masks := [526684, 526716, 527708, 527740, 543068, 543100, 544092, 544124, 657756, 657788,
    658780, 658812, 674140, 674172, 675164, 675196, 1575260, 1575292, 1576284, 1576316, 1591644,
    1591676, 1592668, 1592700, 1706332, 1706364, 1707356, 1707388, 1722716, 1722748, 1723740,
    1723772]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 700
  vertex := 5
  masks := [1050972, 1051004, 1051996, 1052028, 1067356, 1067388, 1068380, 1068412, 1182044,
    1182076, 1183068, 1183100, 1198428, 1198460, 1199452, 1199484, 1575260, 1575292, 1576284,
    1576316, 1591644, 1591676, 1592668, 1592700, 1706332, 1706364, 1707356, 1707388, 1722716,
    1722748, 1723740, 1723772]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 0
  masks := [2429, 3453, 18813, 19837, 133501, 134525, 149885, 150909, 526717, 527741, 543101,
    544125, 657789, 658813, 674173, 675197, 1051005, 1052029, 1067389, 1068413, 1182077,
    1183101, 1198461, 1199485, 1575293, 1576317, 1591677, 1592701, 1706365, 1707389, 1722749,
    1723773]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 1
  masks := [3421, 3453, 19805, 19837, 134493, 134525, 150877, 150909, 527709, 527741, 544093,
    544125, 658781, 658813, 675165, 675197, 1051997, 1052029, 1068381, 1068413, 1183069,
    1183101, 1199453, 1199485, 1576285, 1576317, 1592669, 1592701, 1707357, 1707389, 1723741,
    1723773]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 2
  masks := [18781, 18813, 19805, 19837, 149853, 149885, 150877, 150909, 543069, 543101, 544093,
    544125, 674141, 674173, 675165, 675197, 1067357, 1067389, 1068381, 1068413, 1198429,
    1198461, 1199453, 1199485, 1591645, 1591677, 1592669, 1592701, 1722717, 1722749, 1723741,
    1723773]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 3
  masks := [133469, 133501, 134493, 134525, 149853, 149885, 150877, 150909, 657757, 657789,
    658781, 658813, 674141, 674173, 675165, 675197, 1182045, 1182077, 1183069, 1183101, 1198429,
    1198461, 1199453, 1199485, 1706333, 1706365, 1707357, 1707389, 1722717, 1722749, 1723741,
    1723773]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 4
  masks := [526685, 526717, 527709, 527741, 543069, 543101, 544093, 544125, 657757, 657789,
    658781, 658813, 674141, 674173, 675165, 675197, 1575261, 1575293, 1576285, 1576317, 1591645,
    1591677, 1592669, 1592701, 1706333, 1706365, 1707357, 1707389, 1722717, 1722749, 1723741,
    1723773]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 701
  vertex := 5
  masks := [1050973, 1051005, 1051997, 1052029, 1067357, 1067389, 1068381, 1068413, 1182045,
    1182077, 1183069, 1183101, 1198429, 1198461, 1199453, 1199485, 1575261, 1575293, 1576285,
    1576317, 1591645, 1591677, 1592669, 1592701, 1706333, 1706365, 1707357, 1707389, 1722717,
    1722749, 1723741, 1723773]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 0
  masks := [2431, 3455, 18815, 19839, 133503, 134527, 149887, 150911, 526719, 527743, 543103,
    544127, 657791, 658815, 674175, 675199, 1051007, 1052031, 1067391, 1068415, 1182079,
    1183103, 1198463, 1199487, 1575295, 1576319, 1591679, 1592703, 1706367, 1707391, 1722751,
    1723775]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 1
  masks := [3423, 3455, 19807, 19839, 134495, 134527, 150879, 150911, 527711, 527743, 544095,
    544127, 658783, 658815, 675167, 675199, 1051999, 1052031, 1068383, 1068415, 1183071,
    1183103, 1199455, 1199487, 1576287, 1576319, 1592671, 1592703, 1707359, 1707391, 1723743,
    1723775]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 2
  masks := [18783, 18815, 19807, 19839, 149855, 149887, 150879, 150911, 543071, 543103, 544095,
    544127, 674143, 674175, 675167, 675199, 1067359, 1067391, 1068383, 1068415, 1198431,
    1198463, 1199455, 1199487, 1591647, 1591679, 1592671, 1592703, 1722719, 1722751, 1723743,
    1723775]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 3
  masks := [133471, 133503, 134495, 134527, 149855, 149887, 150879, 150911, 657759, 657791,
    658783, 658815, 674143, 674175, 675167, 675199, 1182047, 1182079, 1183071, 1183103, 1198431,
    1198463, 1199455, 1199487, 1706335, 1706367, 1707359, 1707391, 1722719, 1722751, 1723743,
    1723775]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 4
  masks := [526687, 526719, 527711, 527743, 543071, 543103, 544095, 544127, 657759, 657791,
    658783, 658815, 674143, 674175, 675167, 675199, 1575263, 1575295, 1576287, 1576319, 1591647,
    1591679, 1592671, 1592703, 1706335, 1706367, 1707359, 1707391, 1722719, 1722751, 1723743,
    1723775]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 703
  vertex := 5
  masks := [1050975, 1051007, 1051999, 1052031, 1067359, 1067391, 1068383, 1068415, 1182047,
    1182079, 1183071, 1183103, 1198431, 1198463, 1199455, 1199487, 1575263, 1575295, 1576287,
    1576319, 1591647, 1591679, 1592671, 1592703, 1706335, 1706367, 1707359, 1707391, 1722719,
    1722751, 1723743, 1723775]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
end
