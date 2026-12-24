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
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 62
  vertex := 0
  masks := [126, 382, 2174, 2430, 8318, 8574, 10366, 10622, 16510, 16766, 18558, 18814, 24702,
    24958, 26750, 27006]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 62
  vertex := 1
  masks := [366, 382, 2414, 2430, 8558, 8574, 10606, 10622, 16750, 16766, 18798, 18814, 24942,
    24958, 26990, 27006]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 62
  vertex := 2
  masks := [2158, 2174, 2414, 2430, 10350, 10366, 10606, 10622, 18542, 18558, 18798, 18814,
    26734, 26750, 26990, 27006]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 62
  vertex := 3
  masks := [8302, 8318, 8558, 8574, 10350, 10366, 10606, 10622, 24686, 24702, 24942, 24958,
    26734, 26750, 26990, 27006]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 62
  vertex := 4
  masks := [16494, 16510, 16750, 16766, 18542, 18558, 18798, 18814, 24686, 24702, 24942, 24958,
    26734, 26750, 26990, 27006]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 63
  vertex := 0
  masks := [127, 383, 2175, 2431, 8319, 8575, 10367, 10623, 16511, 16767, 18559, 18815, 24703,
    24959, 26751, 27007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 63
  vertex := 1
  masks := [367, 383, 2415, 2431, 8559, 8575, 10607, 10623, 16751, 16767, 18799, 18815, 24943,
    24959, 26991, 27007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 63
  vertex := 2
  masks := [2159, 2175, 2415, 2431, 10351, 10367, 10607, 10623, 18543, 18559, 18799, 18815,
    26735, 26751, 26991, 27007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 63
  vertex := 3
  masks := [8303, 8319, 8559, 8575, 10351, 10367, 10607, 10623, 24687, 24703, 24943, 24959,
    26735, 26751, 26991, 27007]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 63
  vertex := 4
  masks := [16495, 16511, 16751, 16767, 18543, 18559, 18799, 18815, 24687, 24703, 24943, 24959,
    26735, 26751, 26991, 27007]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 126
  vertex := 0
  masks := [254, 510, 2302, 2558, 8446, 8702, 10494, 10750, 16638, 16894, 18686, 18942, 24830,
    25086, 26878, 27134]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 126
  vertex := 1
  masks := [494, 510, 2542, 2558, 8686, 8702, 10734, 10750, 16878, 16894, 18926, 18942, 25070,
    25086, 27118, 27134]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 126
  vertex := 2
  masks := [2286, 2302, 2542, 2558, 10478, 10494, 10734, 10750, 18670, 18686, 18926, 18942,
    26862, 26878, 27118, 27134]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 126
  vertex := 3
  masks := [8430, 8446, 8686, 8702, 10478, 10494, 10734, 10750, 24814, 24830, 25070, 25086,
    26862, 26878, 27118, 27134]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 126
  vertex := 4
  masks := [16622, 16638, 16878, 16894, 18670, 18686, 18926, 18942, 24814, 24830, 25070, 25086,
    26862, 26878, 27118, 27134]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 127
  vertex := 0
  masks := [255, 511, 2303, 2559, 8447, 8703, 10495, 10751, 16639, 16895, 18687, 18943, 24831,
    25087, 26879, 27135]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 127
  vertex := 1
  masks := [495, 511, 2543, 2559, 8687, 8703, 10735, 10751, 16879, 16895, 18927, 18943, 25071,
    25087, 27119, 27135]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 127
  vertex := 2
  masks := [2287, 2303, 2543, 2559, 10479, 10495, 10735, 10751, 18671, 18687, 18927, 18943,
    26863, 26879, 27119, 27135]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 127
  vertex := 3
  masks := [8431, 8447, 8687, 8703, 10479, 10495, 10735, 10751, 24815, 24831, 25071, 25087,
    26863, 26879, 27119, 27135]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 127
  vertex := 4
  masks := [16623, 16639, 16879, 16895, 18671, 18687, 18927, 18943, 24815, 24831, 25071, 25087,
    26863, 26879, 27119, 27135]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 185
  vertex := 0
  masks := [633, 889, 2681, 2937, 8825, 9081, 10873, 11129, 17017, 17273, 19065, 19321, 25209,
    25465, 27257, 27513]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 185
  vertex := 1
  masks := [873, 889, 2921, 2937, 9065, 9081, 11113, 11129, 17257, 17273, 19305, 19321, 25449,
    25465, 27497, 27513]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 185
  vertex := 2
  masks := [2665, 2681, 2921, 2937, 10857, 10873, 11113, 11129, 19049, 19065, 19305, 19321,
    27241, 27257, 27497, 27513]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 185
  vertex := 3
  masks := [8809, 8825, 9065, 9081, 10857, 10873, 11113, 11129, 25193, 25209, 25449, 25465,
    27241, 27257, 27497, 27513]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 185
  vertex := 4
  masks := [17001, 17017, 17257, 17273, 19049, 19065, 19305, 19321, 25193, 25209, 25449, 25465,
    27241, 27257, 27497, 27513]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 187
  vertex := 0
  masks := [635, 891, 2683, 2939, 8827, 9083, 10875, 11131, 17019, 17275, 19067, 19323, 25211,
    25467, 27259, 27515]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 187
  vertex := 1
  masks := [875, 891, 2923, 2939, 9067, 9083, 11115, 11131, 17259, 17275, 19307, 19323, 25451,
    25467, 27499, 27515]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 187
  vertex := 2
  masks := [2667, 2683, 2923, 2939, 10859, 10875, 11115, 11131, 19051, 19067, 19307, 19323,
    27243, 27259, 27499, 27515]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 187
  vertex := 3
  masks := [8811, 8827, 9067, 9083, 10859, 10875, 11115, 11131, 25195, 25211, 25451, 25467,
    27243, 27259, 27499, 27515]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 187
  vertex := 4
  masks := [17003, 17019, 17259, 17275, 19051, 19067, 19307, 19323, 25195, 25211, 25451, 25467,
    27243, 27259, 27499, 27515]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 191
  vertex := 0
  masks := [639, 895, 2687, 2943, 8831, 9087, 10879, 11135, 17023, 17279, 19071, 19327, 25215,
    25471, 27263, 27519]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 191
  vertex := 1
  masks := [879, 895, 2927, 2943, 9071, 9087, 11119, 11135, 17263, 17279, 19311, 19327, 25455,
    25471, 27503, 27519]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 191
  vertex := 2
  masks := [2671, 2687, 2927, 2943, 10863, 10879, 11119, 11135, 19055, 19071, 19311, 19327,
    27247, 27263, 27503, 27519]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 191
  vertex := 3
  masks := [8815, 8831, 9071, 9087, 10863, 10879, 11119, 11135, 25199, 25215, 25455, 25471,
    27247, 27263, 27503, 27519]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 191
  vertex := 4
  masks := [17007, 17023, 17263, 17279, 19055, 19071, 19311, 19327, 25199, 25215, 25455, 25471,
    27247, 27263, 27503, 27519]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 207
  vertex := 0
  masks := [671, 927, 2719, 2975, 8863, 9119, 10911, 11167, 17055, 17311, 19103, 19359, 25247,
    25503, 27295, 27551]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 207
  vertex := 1
  masks := [911, 927, 2959, 2975, 9103, 9119, 11151, 11167, 17295, 17311, 19343, 19359, 25487,
    25503, 27535, 27551]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 207
  vertex := 2
  masks := [2703, 2719, 2959, 2975, 10895, 10911, 11151, 11167, 19087, 19103, 19343, 19359,
    27279, 27295, 27535, 27551]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 207
  vertex := 3
  masks := [8847, 8863, 9103, 9119, 10895, 10911, 11151, 11167, 25231, 25247, 25487, 25503,
    27279, 27295, 27535, 27551]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 207
  vertex := 4
  masks := [17039, 17055, 17295, 17311, 19087, 19103, 19343, 19359, 25231, 25247, 25487, 25503,
    27279, 27295, 27535, 27551]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 220
  vertex := 0
  masks := [700, 956, 2748, 3004, 8892, 9148, 10940, 11196, 17084, 17340, 19132, 19388, 25276,
    25532, 27324, 27580]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 220
  vertex := 1
  masks := [940, 956, 2988, 3004, 9132, 9148, 11180, 11196, 17324, 17340, 19372, 19388, 25516,
    25532, 27564, 27580]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 220
  vertex := 2
  masks := [2732, 2748, 2988, 3004, 10924, 10940, 11180, 11196, 19116, 19132, 19372, 19388,
    27308, 27324, 27564, 27580]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 220
  vertex := 3
  masks := [8876, 8892, 9132, 9148, 10924, 10940, 11180, 11196, 25260, 25276, 25516, 25532,
    27308, 27324, 27564, 27580]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 220
  vertex := 4
  masks := [17068, 17084, 17324, 17340, 19116, 19132, 19372, 19388, 25260, 25276, 25516, 25532,
    27308, 27324, 27564, 27580]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 221
  vertex := 0
  masks := [701, 957, 2749, 3005, 8893, 9149, 10941, 11197, 17085, 17341, 19133, 19389, 25277,
    25533, 27325, 27581]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 221
  vertex := 1
  masks := [941, 957, 2989, 3005, 9133, 9149, 11181, 11197, 17325, 17341, 19373, 19389, 25517,
    25533, 27565, 27581]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 221
  vertex := 2
  masks := [2733, 2749, 2989, 3005, 10925, 10941, 11181, 11197, 19117, 19133, 19373, 19389,
    27309, 27325, 27565, 27581]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 221
  vertex := 3
  masks := [8877, 8893, 9133, 9149, 10925, 10941, 11181, 11197, 25261, 25277, 25517, 25533,
    27309, 27325, 27565, 27581]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 221
  vertex := 4
  masks := [17069, 17085, 17325, 17341, 19117, 19133, 19373, 19389, 25261, 25277, 25517, 25533,
    27309, 27325, 27565, 27581]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 223
  vertex := 0
  masks := [703, 959, 2751, 3007, 8895, 9151, 10943, 11199, 17087, 17343, 19135, 19391, 25279,
    25535, 27327, 27583]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 223
  vertex := 1
  masks := [943, 959, 2991, 3007, 9135, 9151, 11183, 11199, 17327, 17343, 19375, 19391, 25519,
    25535, 27567, 27583]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 223
  vertex := 2
  masks := [2735, 2751, 2991, 3007, 10927, 10943, 11183, 11199, 19119, 19135, 19375, 19391,
    27311, 27327, 27567, 27583]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 223
  vertex := 3
  masks := [8879, 8895, 9135, 9151, 10927, 10943, 11183, 11199, 25263, 25279, 25519, 25535,
    27311, 27327, 27567, 27583]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 223
  vertex := 4
  masks := [17071, 17087, 17327, 17343, 19119, 19135, 19375, 19391, 25263, 25279, 25519, 25535,
    27311, 27327, 27567, 27583]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 254
  vertex := 0
  masks := [766, 1022, 2814, 3070, 8958, 9214, 11006, 11262, 17150, 17406, 19198, 19454, 25342,
    25598, 27390, 27646]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 254
  vertex := 1
  masks := [1006, 1022, 3054, 3070, 9198, 9214, 11246, 11262, 17390, 17406, 19438, 19454, 25582,
    25598, 27630, 27646]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 254
  vertex := 2
  masks := [2798, 2814, 3054, 3070, 10990, 11006, 11246, 11262, 19182, 19198, 19438, 19454,
    27374, 27390, 27630, 27646]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 254
  vertex := 3
  masks := [8942, 8958, 9198, 9214, 10990, 11006, 11246, 11262, 25326, 25342, 25582, 25598,
    27374, 27390, 27630, 27646]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 254
  vertex := 4
  masks := [17134, 17150, 17390, 17406, 19182, 19198, 19438, 19454, 25326, 25342, 25582, 25598,
    27374, 27390, 27630, 27646]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 255
  vertex := 0
  masks := [767, 1023, 2815, 3071, 8959, 9215, 11007, 11263, 17151, 17407, 19199, 19455, 25343,
    25599, 27391, 27647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 255
  vertex := 1
  masks := [1007, 1023, 3055, 3071, 9199, 9215, 11247, 11263, 17391, 17407, 19439, 19455, 25583,
    25599, 27631, 27647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 255
  vertex := 2
  masks := [2799, 2815, 3055, 3071, 10991, 11007, 11247, 11263, 19183, 19199, 19439, 19455,
    27375, 27391, 27631, 27647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 255
  vertex := 3
  masks := [8943, 8959, 9199, 9215, 10991, 11007, 11247, 11263, 25327, 25343, 25583, 25599,
    27375, 27391, 27631, 27647]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 255
  vertex := 4
  masks := [17135, 17151, 17391, 17407, 19183, 19199, 19439, 19455, 25327, 25343, 25583, 25599,
    27375, 27391, 27631, 27647]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 495
  vertex := 0
  masks := [1759, 2015, 3807, 4063, 9951, 10207, 11999, 12255, 18143, 18399, 20191, 20447,
    26335, 26591, 28383, 28639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 495
  vertex := 1
  masks := [1999, 2015, 4047, 4063, 10191, 10207, 12239, 12255, 18383, 18399, 20431, 20447,
    26575, 26591, 28623, 28639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 495
  vertex := 2
  masks := [3791, 3807, 4047, 4063, 11983, 11999, 12239, 12255, 20175, 20191, 20431, 20447,
    28367, 28383, 28623, 28639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 495
  vertex := 3
  masks := [9935, 9951, 10191, 10207, 11983, 11999, 12239, 12255, 26319, 26335, 26575, 26591,
    28367, 28383, 28623, 28639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 3
  smaller := by decide
  mask := 495
  vertex := 4
  masks := [18127, 18143, 18383, 18399, 20175, 20191, 20431, 20447, 26319, 26335, 26575, 26591,
    28367, 28383, 28623, 28639]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
end
