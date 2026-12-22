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
namespace EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 0
  smaller := by decide
  mask := 1
  vertex := 0
  masks := [3, 7]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 0
  smaller := by decide
  mask := 1
  vertex := 1
  masks := [5, 7]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 3
  vertex := 0
  masks := [7, 23, 39, 55]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 3
  vertex := 1
  masks := [19, 23, 51, 55]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 3
  vertex := 2
  masks := [35, 39, 51, 55]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 7
  vertex := 0
  masks := [15, 31, 47, 63]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 7
  vertex := 1
  masks := [27, 31, 59, 63]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 1
  smaller := by decide
  mask := 7
  vertex := 2
  masks := [43, 47, 59, 63]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 7
  vertex := 0
  masks := [15, 79, 271, 335, 527, 591, 783, 847]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 7
  vertex := 1
  masks := [71, 79, 327, 335, 583, 591, 839, 847]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 7
  vertex := 2
  masks := [263, 271, 327, 335, 775, 783, 839, 847]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 7
  vertex := 3
  masks := [519, 527, 583, 591, 775, 783, 839, 847]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 13
  vertex := 0
  masks := [29, 93, 285, 349, 541, 605, 797, 861]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 13
  vertex := 1
  masks := [85, 93, 341, 349, 597, 605, 853, 861]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 13
  vertex := 2
  masks := [277, 285, 341, 349, 789, 797, 853, 861]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 13
  vertex := 3
  masks := [533, 541, 597, 605, 789, 797, 853, 861]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 15
  vertex := 0
  masks := [31, 95, 287, 351, 543, 607, 799, 863]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 15
  vertex := 1
  masks := [87, 95, 343, 351, 599, 607, 855, 863]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 15
  vertex := 2
  masks := [279, 287, 343, 351, 791, 799, 855, 863]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 15
  vertex := 3
  masks := [535, 543, 599, 607, 791, 799, 855, 863]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 30
  vertex := 0
  masks := [62, 126, 318, 382, 574, 638, 830, 894]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 30
  vertex := 1
  masks := [118, 126, 374, 382, 630, 638, 886, 894]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 30
  vertex := 2
  masks := [310, 318, 374, 382, 822, 830, 886, 894]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 30
  vertex := 3
  masks := [566, 574, 630, 638, 822, 830, 886, 894]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 31
  vertex := 0
  masks := [63, 127, 319, 383, 575, 639, 831, 895]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 31
  vertex := 1
  masks := [119, 127, 375, 383, 631, 639, 887, 895]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 31
  vertex := 2
  masks := [311, 319, 375, 383, 823, 831, 887, 895]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 31
  vertex := 3
  masks := [567, 575, 631, 639, 823, 831, 887, 895]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 63
  vertex := 0
  masks := [191, 255, 447, 511, 703, 767, 959, 1023]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 63
  vertex := 1
  masks := [247, 255, 503, 511, 759, 767, 1015, 1023]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 63
  vertex := 2
  masks := [439, 447, 503, 511, 951, 959, 1015, 1023]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 2
  smaller := by decide
  mask := 63
  vertex := 3
  masks := [695, 703, 759, 767, 951, 959, 1015, 1023]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 15
  vertex := 0
  masks := [31, 287, 2079, 2335, 8223, 8479, 10271, 10527, 16415, 16671, 18463, 18719, 24607,
    24863, 26655, 26911]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 15
  vertex := 1
  masks := [271, 287, 2319, 2335, 8463, 8479, 10511, 10527, 16655, 16671, 18703, 18719, 24847,
    24863, 26895, 26911]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 15
  vertex := 2
  masks := [2063, 2079, 2319, 2335, 10255, 10271, 10511, 10527, 18447, 18463, 18703, 18719,
    26639, 26655, 26895, 26911]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 15
  vertex := 3
  masks := [8207, 8223, 8463, 8479, 10255, 10271, 10511, 10527, 24591, 24607, 24847, 24863,
    26639, 26655, 26895, 26911]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 15
  vertex := 4
  masks := [16399, 16415, 16655, 16671, 18447, 18463, 18703, 18719, 24591, 24607, 24847, 24863,
    26639, 26655, 26895, 26911]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 29
  vertex := 0
  masks := [61, 317, 2109, 2365, 8253, 8509, 10301, 10557, 16445, 16701, 18493, 18749, 24637,
    24893, 26685, 26941]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 29
  vertex := 1
  masks := [301, 317, 2349, 2365, 8493, 8509, 10541, 10557, 16685, 16701, 18733, 18749, 24877,
    24893, 26925, 26941]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 29
  vertex := 2
  masks := [2093, 2109, 2349, 2365, 10285, 10301, 10541, 10557, 18477, 18493, 18733, 18749,
    26669, 26685, 26925, 26941]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 29
  vertex := 3
  masks := [8237, 8253, 8493, 8509, 10285, 10301, 10541, 10557, 24621, 24637, 24877, 24893,
    26669, 26685, 26925, 26941]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 29
  vertex := 4
  masks := [16429, 16445, 16685, 16701, 18477, 18493, 18733, 18749, 24621, 24637, 24877, 24893,
    26669, 26685, 26925, 26941]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 31
  vertex := 0
  masks := [63, 319, 2111, 2367, 8255, 8511, 10303, 10559, 16447, 16703, 18495, 18751, 24639,
    24895, 26687, 26943]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 31
  vertex := 1
  masks := [303, 319, 2351, 2367, 8495, 8511, 10543, 10559, 16687, 16703, 18735, 18751, 24879,
    24895, 26927, 26943]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 31
  vertex := 2
  masks := [2095, 2111, 2351, 2367, 10287, 10303, 10543, 10559, 18479, 18495, 18735, 18751,
    26671, 26687, 26927, 26943]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 31
  vertex := 3
  masks := [8239, 8255, 8495, 8511, 10287, 10303, 10543, 10559, 24623, 24639, 24879, 24895,
    26671, 26687, 26927, 26943]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 31
  vertex := 4
  masks := [16431, 16447, 16687, 16703, 18479, 18495, 18735, 18751, 24623, 24639, 24879, 24895,
    26671, 26687, 26927, 26943]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 58
  vertex := 0
  masks := [122, 378, 2170, 2426, 8314, 8570, 10362, 10618, 16506, 16762, 18554, 18810, 24698,
    24954, 26746, 27002]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 58
  vertex := 1
  masks := [362, 378, 2410, 2426, 8554, 8570, 10602, 10618, 16746, 16762, 18794, 18810, 24938,
    24954, 26986, 27002]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 58
  vertex := 2
  masks := [2154, 2170, 2410, 2426, 10346, 10362, 10602, 10618, 18538, 18554, 18794, 18810,
    26730, 26746, 26986, 27002]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 58
  vertex := 3
  masks := [8298, 8314, 8554, 8570, 10346, 10362, 10602, 10618, 24682, 24698, 24938, 24954,
    26730, 26746, 26986, 27002]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 58
  vertex := 4
  masks := [16490, 16506, 16746, 16762, 18538, 18554, 18794, 18810, 24682, 24698, 24938, 24954,
    26730, 26746, 26986, 27002]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 59
  vertex := 0
  masks := [123, 379, 2171, 2427, 8315, 8571, 10363, 10619, 16507, 16763, 18555, 18811, 24699,
    24955, 26747, 27003]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 59
  vertex := 1
  masks := [363, 379, 2411, 2427, 8555, 8571, 10603, 10619, 16747, 16763, 18795, 18811, 24939,
    24955, 26987, 27003]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 59
  vertex := 2
  masks := [2155, 2171, 2411, 2427, 10347, 10363, 10603, 10619, 18539, 18555, 18795, 18811,
    26731, 26747, 26987, 27003]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 59
  vertex := 3
  masks := [8299, 8315, 8555, 8571, 10347, 10363, 10603, 10619, 24683, 24699, 24939, 24955,
    26731, 26747, 26987, 27003]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 59
  vertex := 4
  masks := [16491, 16507, 16747, 16763, 18539, 18555, 18795, 18811, 24683, 24699, 24939, 24955,
    26731, 26747, 26987, 27003]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
end
