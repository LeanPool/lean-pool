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
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 0
  masks := [6655, 7679, 23039, 24063, 137727, 138751, 154111, 155135, 530943, 531967, 547327,
    548351, 662015, 663039, 678399, 679423, 1055231, 1056255, 1071615, 1072639, 1186303,
    1187327, 1202687, 1203711, 1579519, 1580543, 1595903, 1596927, 1710591, 1711615, 1726975,
    1727999]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 1
  masks := [7647, 7679, 24031, 24063, 138719, 138751, 155103, 155135, 531935, 531967, 548319,
    548351, 663007, 663039, 679391, 679423, 1056223, 1056255, 1072607, 1072639, 1187295,
    1187327, 1203679, 1203711, 1580511, 1580543, 1596895, 1596927, 1711583, 1711615, 1727967,
    1727999]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 2
  masks := [23007, 23039, 24031, 24063, 154079, 154111, 155103, 155135, 547295, 547327, 548319,
    548351, 678367, 678399, 679391, 679423, 1071583, 1071615, 1072607, 1072639, 1202655,
    1202687, 1203679, 1203711, 1595871, 1595903, 1596895, 1596927, 1726943, 1726975, 1727967,
    1727999]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 3
  masks := [137695, 137727, 138719, 138751, 154079, 154111, 155103, 155135, 661983, 662015,
    663007, 663039, 678367, 678399, 679391, 679423, 1186271, 1186303, 1187295, 1187327, 1202655,
    1202687, 1203679, 1203711, 1710559, 1710591, 1711583, 1711615, 1726943, 1726975, 1727967,
    1727999]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 4
  masks := [530911, 530943, 531935, 531967, 547295, 547327, 548319, 548351, 661983, 662015,
    663007, 663039, 678367, 678399, 679391, 679423, 1579487, 1579519, 1580511, 1580543, 1595871,
    1595903, 1596895, 1596927, 1710559, 1710591, 1711583, 1711615, 1726943, 1726975, 1727967,
    1727999]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1791
  vertex := 5
  masks := [1055199, 1055231, 1056223, 1056255, 1071583, 1071615, 1072607, 1072639, 1186271,
    1186303, 1187295, 1187327, 1202655, 1202687, 1203679, 1203711, 1579487, 1579519, 1580511,
    1580543, 1595871, 1595903, 1596895, 1596927, 1710559, 1710591, 1711583, 1711615, 1726943,
    1726975, 1727967, 1727999]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 0
  masks := [6840, 7864, 23224, 24248, 137912, 138936, 154296, 155320, 531128, 532152, 547512,
    548536, 662200, 663224, 678584, 679608, 1055416, 1056440, 1071800, 1072824, 1186488,
    1187512, 1202872, 1203896, 1579704, 1580728, 1596088, 1597112, 1710776, 1711800, 1727160,
    1728184]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 1
  masks := [7832, 7864, 24216, 24248, 138904, 138936, 155288, 155320, 532120, 532152, 548504,
    548536, 663192, 663224, 679576, 679608, 1056408, 1056440, 1072792, 1072824, 1187480,
    1187512, 1203864, 1203896, 1580696, 1580728, 1597080, 1597112, 1711768, 1711800, 1728152,
    1728184]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 2
  masks := [23192, 23224, 24216, 24248, 154264, 154296, 155288, 155320, 547480, 547512, 548504,
    548536, 678552, 678584, 679576, 679608, 1071768, 1071800, 1072792, 1072824, 1202840,
    1202872, 1203864, 1203896, 1596056, 1596088, 1597080, 1597112, 1727128, 1727160, 1728152,
    1728184]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 3
  masks := [137880, 137912, 138904, 138936, 154264, 154296, 155288, 155320, 662168, 662200,
    663192, 663224, 678552, 678584, 679576, 679608, 1186456, 1186488, 1187480, 1187512, 1202840,
    1202872, 1203864, 1203896, 1710744, 1710776, 1711768, 1711800, 1727128, 1727160, 1728152,
    1728184]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 4
  masks := [531096, 531128, 532120, 532152, 547480, 547512, 548504, 548536, 662168, 662200,
    663192, 663224, 678552, 678584, 679576, 679608, 1579672, 1579704, 1580696, 1580728, 1596056,
    1596088, 1597080, 1597112, 1710744, 1710776, 1711768, 1711800, 1727128, 1727160, 1728152,
    1728184]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1880
  vertex := 5
  masks := [1055384, 1055416, 1056408, 1056440, 1071768, 1071800, 1072792, 1072824, 1186456,
    1186488, 1187480, 1187512, 1202840, 1202872, 1203864, 1203896, 1579672, 1579704, 1580696,
    1580728, 1596056, 1596088, 1597080, 1597112, 1710744, 1710776, 1711768, 1711800, 1727128,
    1727160, 1728152, 1728184]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 0
  masks := [6841, 7865, 23225, 24249, 137913, 138937, 154297, 155321, 531129, 532153, 547513,
    548537, 662201, 663225, 678585, 679609, 1055417, 1056441, 1071801, 1072825, 1186489,
    1187513, 1202873, 1203897, 1579705, 1580729, 1596089, 1597113, 1710777, 1711801, 1727161,
    1728185]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 1
  masks := [7833, 7865, 24217, 24249, 138905, 138937, 155289, 155321, 532121, 532153, 548505,
    548537, 663193, 663225, 679577, 679609, 1056409, 1056441, 1072793, 1072825, 1187481,
    1187513, 1203865, 1203897, 1580697, 1580729, 1597081, 1597113, 1711769, 1711801, 1728153,
    1728185]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 2
  masks := [23193, 23225, 24217, 24249, 154265, 154297, 155289, 155321, 547481, 547513, 548505,
    548537, 678553, 678585, 679577, 679609, 1071769, 1071801, 1072793, 1072825, 1202841,
    1202873, 1203865, 1203897, 1596057, 1596089, 1597081, 1597113, 1727129, 1727161, 1728153,
    1728185]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 3
  masks := [137881, 137913, 138905, 138937, 154265, 154297, 155289, 155321, 662169, 662201,
    663193, 663225, 678553, 678585, 679577, 679609, 1186457, 1186489, 1187481, 1187513, 1202841,
    1202873, 1203865, 1203897, 1710745, 1710777, 1711769, 1711801, 1727129, 1727161, 1728153,
    1728185]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 4
  masks := [531097, 531129, 532121, 532153, 547481, 547513, 548505, 548537, 662169, 662201,
    663193, 663225, 678553, 678585, 679577, 679609, 1579673, 1579705, 1580697, 1580729, 1596057,
    1596089, 1597081, 1597113, 1710745, 1710777, 1711769, 1711801, 1727129, 1727161, 1728153,
    1728185]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1881
  vertex := 5
  masks := [1055385, 1055417, 1056409, 1056441, 1071769, 1071801, 1072793, 1072825, 1186457,
    1186489, 1187481, 1187513, 1202841, 1202873, 1203865, 1203897, 1579673, 1579705, 1580697,
    1580729, 1596057, 1596089, 1597081, 1597113, 1710745, 1710777, 1711769, 1711801, 1727129,
    1727161, 1728153, 1728185]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 0
  masks := [6843, 7867, 23227, 24251, 137915, 138939, 154299, 155323, 531131, 532155, 547515,
    548539, 662203, 663227, 678587, 679611, 1055419, 1056443, 1071803, 1072827, 1186491,
    1187515, 1202875, 1203899, 1579707, 1580731, 1596091, 1597115, 1710779, 1711803, 1727163,
    1728187]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 1
  masks := [7835, 7867, 24219, 24251, 138907, 138939, 155291, 155323, 532123, 532155, 548507,
    548539, 663195, 663227, 679579, 679611, 1056411, 1056443, 1072795, 1072827, 1187483,
    1187515, 1203867, 1203899, 1580699, 1580731, 1597083, 1597115, 1711771, 1711803, 1728155,
    1728187]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 2
  masks := [23195, 23227, 24219, 24251, 154267, 154299, 155291, 155323, 547483, 547515, 548507,
    548539, 678555, 678587, 679579, 679611, 1071771, 1071803, 1072795, 1072827, 1202843,
    1202875, 1203867, 1203899, 1596059, 1596091, 1597083, 1597115, 1727131, 1727163, 1728155,
    1728187]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 3
  masks := [137883, 137915, 138907, 138939, 154267, 154299, 155291, 155323, 662171, 662203,
    663195, 663227, 678555, 678587, 679579, 679611, 1186459, 1186491, 1187483, 1187515, 1202843,
    1202875, 1203867, 1203899, 1710747, 1710779, 1711771, 1711803, 1727131, 1727163, 1728155,
    1728187]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 4
  masks := [531099, 531131, 532123, 532155, 547483, 547515, 548507, 548539, 662171, 662203,
    663195, 663227, 678555, 678587, 679579, 679611, 1579675, 1579707, 1580699, 1580731, 1596059,
    1596091, 1597083, 1597115, 1710747, 1710779, 1711771, 1711803, 1727131, 1727163, 1728155,
    1728187]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1883
  vertex := 5
  masks := [1055387, 1055419, 1056411, 1056443, 1071771, 1071803, 1072795, 1072827, 1186459,
    1186491, 1187483, 1187515, 1202843, 1202875, 1203867, 1203899, 1579675, 1579707, 1580699,
    1580731, 1596059, 1596091, 1597083, 1597115, 1710747, 1710779, 1711771, 1711803, 1727131,
    1727163, 1728155, 1728187]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 0
  masks := [6844, 7868, 23228, 24252, 137916, 138940, 154300, 155324, 531132, 532156, 547516,
    548540, 662204, 663228, 678588, 679612, 1055420, 1056444, 1071804, 1072828, 1186492,
    1187516, 1202876, 1203900, 1579708, 1580732, 1596092, 1597116, 1710780, 1711804, 1727164,
    1728188]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 1
  masks := [7836, 7868, 24220, 24252, 138908, 138940, 155292, 155324, 532124, 532156, 548508,
    548540, 663196, 663228, 679580, 679612, 1056412, 1056444, 1072796, 1072828, 1187484,
    1187516, 1203868, 1203900, 1580700, 1580732, 1597084, 1597116, 1711772, 1711804, 1728156,
    1728188]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 2
  masks := [23196, 23228, 24220, 24252, 154268, 154300, 155292, 155324, 547484, 547516, 548508,
    548540, 678556, 678588, 679580, 679612, 1071772, 1071804, 1072796, 1072828, 1202844,
    1202876, 1203868, 1203900, 1596060, 1596092, 1597084, 1597116, 1727132, 1727164, 1728156,
    1728188]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 3
  masks := [137884, 137916, 138908, 138940, 154268, 154300, 155292, 155324, 662172, 662204,
    663196, 663228, 678556, 678588, 679580, 679612, 1186460, 1186492, 1187484, 1187516, 1202844,
    1202876, 1203868, 1203900, 1710748, 1710780, 1711772, 1711804, 1727132, 1727164, 1728156,
    1728188]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 4
  masks := [531100, 531132, 532124, 532156, 547484, 547516, 548508, 548540, 662172, 662204,
    663196, 663228, 678556, 678588, 679580, 679612, 1579676, 1579708, 1580700, 1580732, 1596060,
    1596092, 1597084, 1597116, 1710748, 1710780, 1711772, 1711804, 1727132, 1727164, 1728156,
    1728188]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1884
  vertex := 5
  masks := [1055388, 1055420, 1056412, 1056444, 1071772, 1071804, 1072796, 1072828, 1186460,
    1186492, 1187484, 1187516, 1202844, 1202876, 1203868, 1203900, 1579676, 1579708, 1580700,
    1580732, 1596060, 1596092, 1597084, 1597116, 1710748, 1710780, 1711772, 1711804, 1727132,
    1727164, 1728156, 1728188]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 0
  masks := [6845, 7869, 23229, 24253, 137917, 138941, 154301, 155325, 531133, 532157, 547517,
    548541, 662205, 663229, 678589, 679613, 1055421, 1056445, 1071805, 1072829, 1186493,
    1187517, 1202877, 1203901, 1579709, 1580733, 1596093, 1597117, 1710781, 1711805, 1727165,
    1728189]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 1
  masks := [7837, 7869, 24221, 24253, 138909, 138941, 155293, 155325, 532125, 532157, 548509,
    548541, 663197, 663229, 679581, 679613, 1056413, 1056445, 1072797, 1072829, 1187485,
    1187517, 1203869, 1203901, 1580701, 1580733, 1597085, 1597117, 1711773, 1711805, 1728157,
    1728189]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 2
  masks := [23197, 23229, 24221, 24253, 154269, 154301, 155293, 155325, 547485, 547517, 548509,
    548541, 678557, 678589, 679581, 679613, 1071773, 1071805, 1072797, 1072829, 1202845,
    1202877, 1203869, 1203901, 1596061, 1596093, 1597085, 1597117, 1727133, 1727165, 1728157,
    1728189]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 3
  masks := [137885, 137917, 138909, 138941, 154269, 154301, 155293, 155325, 662173, 662205,
    663197, 663229, 678557, 678589, 679581, 679613, 1186461, 1186493, 1187485, 1187517, 1202845,
    1202877, 1203869, 1203901, 1710749, 1710781, 1711773, 1711805, 1727133, 1727165, 1728157,
    1728189]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 4
  masks := [531101, 531133, 532125, 532157, 547485, 547517, 548509, 548541, 662173, 662205,
    663197, 663229, 678557, 678589, 679581, 679613, 1579677, 1579709, 1580701, 1580733, 1596061,
    1596093, 1597085, 1597117, 1710749, 1710781, 1711773, 1711805, 1727133, 1727165, 1728157,
    1728189]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1885
  vertex := 5
  masks := [1055389, 1055421, 1056413, 1056445, 1071773, 1071805, 1072797, 1072829, 1186461,
    1186493, 1187485, 1187517, 1202845, 1202877, 1203869, 1203901, 1579677, 1579709, 1580701,
    1580733, 1596061, 1596093, 1597085, 1597117, 1710749, 1710781, 1711773, 1711805, 1727133,
    1727165, 1728157, 1728189]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 0
  masks := [6847, 7871, 23231, 24255, 137919, 138943, 154303, 155327, 531135, 532159, 547519,
    548543, 662207, 663231, 678591, 679615, 1055423, 1056447, 1071807, 1072831, 1186495,
    1187519, 1202879, 1203903, 1579711, 1580735, 1596095, 1597119, 1710783, 1711807, 1727167,
    1728191]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 1
  masks := [7839, 7871, 24223, 24255, 138911, 138943, 155295, 155327, 532127, 532159, 548511,
    548543, 663199, 663231, 679583, 679615, 1056415, 1056447, 1072799, 1072831, 1187487,
    1187519, 1203871, 1203903, 1580703, 1580735, 1597087, 1597119, 1711775, 1711807, 1728159,
    1728191]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 2
  masks := [23199, 23231, 24223, 24255, 154271, 154303, 155295, 155327, 547487, 547519, 548511,
    548543, 678559, 678591, 679583, 679615, 1071775, 1071807, 1072799, 1072831, 1202847,
    1202879, 1203871, 1203903, 1596063, 1596095, 1597087, 1597119, 1727135, 1727167, 1728159,
    1728191]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 3
  masks := [137887, 137919, 138911, 138943, 154271, 154303, 155295, 155327, 662175, 662207,
    663199, 663231, 678559, 678591, 679583, 679615, 1186463, 1186495, 1187487, 1187519, 1202847,
    1202879, 1203871, 1203903, 1710751, 1710783, 1711775, 1711807, 1727135, 1727167, 1728159,
    1728191]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 4
  masks := [531103, 531135, 532127, 532159, 547487, 547519, 548511, 548543, 662175, 662207,
    663199, 663231, 678559, 678591, 679583, 679615, 1579679, 1579711, 1580703, 1580735, 1596063,
    1596095, 1597087, 1597119, 1710751, 1710783, 1711775, 1711807, 1727135, 1727167, 1728159,
    1728191]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1887
  vertex := 5
  masks := [1055391, 1055423, 1056415, 1056447, 1071775, 1071807, 1072799, 1072831, 1186463,
    1186495, 1187487, 1187519, 1202847, 1202879, 1203871, 1203903, 1579679, 1579711, 1580703,
    1580735, 1596063, 1596095, 1597087, 1597119, 1710751, 1710783, 1711775, 1711807, 1727135,
    1727167, 1728159, 1728191]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 0
  masks := [6907, 7931, 23291, 24315, 137979, 139003, 154363, 155387, 531195, 532219, 547579,
    548603, 662267, 663291, 678651, 679675, 1055483, 1056507, 1071867, 1072891, 1186555,
    1187579, 1202939, 1203963, 1579771, 1580795, 1596155, 1597179, 1710843, 1711867, 1727227,
    1728251]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 1
  masks := [7899, 7931, 24283, 24315, 138971, 139003, 155355, 155387, 532187, 532219, 548571,
    548603, 663259, 663291, 679643, 679675, 1056475, 1056507, 1072859, 1072891, 1187547,
    1187579, 1203931, 1203963, 1580763, 1580795, 1597147, 1597179, 1711835, 1711867, 1728219,
    1728251]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 2
  masks := [23259, 23291, 24283, 24315, 154331, 154363, 155355, 155387, 547547, 547579, 548571,
    548603, 678619, 678651, 679643, 679675, 1071835, 1071867, 1072859, 1072891, 1202907,
    1202939, 1203931, 1203963, 1596123, 1596155, 1597147, 1597179, 1727195, 1727227, 1728219,
    1728251]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 3
  masks := [137947, 137979, 138971, 139003, 154331, 154363, 155355, 155387, 662235, 662267,
    663259, 663291, 678619, 678651, 679643, 679675, 1186523, 1186555, 1187547, 1187579, 1202907,
    1202939, 1203931, 1203963, 1710811, 1710843, 1711835, 1711867, 1727195, 1727227, 1728219,
    1728251]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 4
  masks := [531163, 531195, 532187, 532219, 547547, 547579, 548571, 548603, 662235, 662267,
    663259, 663291, 678619, 678651, 679643, 679675, 1579739, 1579771, 1580763, 1580795, 1596123,
    1596155, 1597147, 1597179, 1710811, 1710843, 1711835, 1711867, 1727195, 1727227, 1728219,
    1728251]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1915
  vertex := 5
  masks := [1055451, 1055483, 1056475, 1056507, 1071835, 1071867, 1072859, 1072891, 1186523,
    1186555, 1187547, 1187579, 1202907, 1202939, 1203931, 1203963, 1579739, 1579771, 1580763,
    1580795, 1596123, 1596155, 1597147, 1597179, 1710811, 1710843, 1711835, 1711867, 1727195,
    1727227, 1728219, 1728251]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 0
  masks := [6908, 7932, 23292, 24316, 137980, 139004, 154364, 155388, 531196, 532220, 547580,
    548604, 662268, 663292, 678652, 679676, 1055484, 1056508, 1071868, 1072892, 1186556,
    1187580, 1202940, 1203964, 1579772, 1580796, 1596156, 1597180, 1710844, 1711868, 1727228,
    1728252]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 1
  masks := [7900, 7932, 24284, 24316, 138972, 139004, 155356, 155388, 532188, 532220, 548572,
    548604, 663260, 663292, 679644, 679676, 1056476, 1056508, 1072860, 1072892, 1187548,
    1187580, 1203932, 1203964, 1580764, 1580796, 1597148, 1597180, 1711836, 1711868, 1728220,
    1728252]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 2
  masks := [23260, 23292, 24284, 24316, 154332, 154364, 155356, 155388, 547548, 547580, 548572,
    548604, 678620, 678652, 679644, 679676, 1071836, 1071868, 1072860, 1072892, 1202908,
    1202940, 1203932, 1203964, 1596124, 1596156, 1597148, 1597180, 1727196, 1727228, 1728220,
    1728252]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 3
  masks := [137948, 137980, 138972, 139004, 154332, 154364, 155356, 155388, 662236, 662268,
    663260, 663292, 678620, 678652, 679644, 679676, 1186524, 1186556, 1187548, 1187580, 1202908,
    1202940, 1203932, 1203964, 1710812, 1710844, 1711836, 1711868, 1727196, 1727228, 1728220,
    1728252]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 4
  masks := [531164, 531196, 532188, 532220, 547548, 547580, 548572, 548604, 662236, 662268,
    663260, 663292, 678620, 678652, 679644, 679676, 1579740, 1579772, 1580764, 1580796, 1596124,
    1596156, 1597148, 1597180, 1710812, 1710844, 1711836, 1711868, 1727196, 1727228, 1728220,
    1728252]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1916
  vertex := 5
  masks := [1055452, 1055484, 1056476, 1056508, 1071836, 1071868, 1072860, 1072892, 1186524,
    1186556, 1187548, 1187580, 1202908, 1202940, 1203932, 1203964, 1579740, 1579772, 1580764,
    1580796, 1596124, 1596156, 1597148, 1597180, 1710812, 1710844, 1711836, 1711868, 1727196,
    1727228, 1728220, 1728252]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 0
  masks := [6909, 7933, 23293, 24317, 137981, 139005, 154365, 155389, 531197, 532221, 547581,
    548605, 662269, 663293, 678653, 679677, 1055485, 1056509, 1071869, 1072893, 1186557,
    1187581, 1202941, 1203965, 1579773, 1580797, 1596157, 1597181, 1710845, 1711869, 1727229,
    1728253]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 1
  masks := [7901, 7933, 24285, 24317, 138973, 139005, 155357, 155389, 532189, 532221, 548573,
    548605, 663261, 663293, 679645, 679677, 1056477, 1056509, 1072861, 1072893, 1187549,
    1187581, 1203933, 1203965, 1580765, 1580797, 1597149, 1597181, 1711837, 1711869, 1728221,
    1728253]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 2
  masks := [23261, 23293, 24285, 24317, 154333, 154365, 155357, 155389, 547549, 547581, 548573,
    548605, 678621, 678653, 679645, 679677, 1071837, 1071869, 1072861, 1072893, 1202909,
    1202941, 1203933, 1203965, 1596125, 1596157, 1597149, 1597181, 1727197, 1727229, 1728221,
    1728253]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 3
  masks := [137949, 137981, 138973, 139005, 154333, 154365, 155357, 155389, 662237, 662269,
    663261, 663293, 678621, 678653, 679645, 679677, 1186525, 1186557, 1187549, 1187581, 1202909,
    1202941, 1203933, 1203965, 1710813, 1710845, 1711837, 1711869, 1727197, 1727229, 1728221,
    1728253]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 4
  masks := [531165, 531197, 532189, 532221, 547549, 547581, 548573, 548605, 662237, 662269,
    663261, 663293, 678621, 678653, 679645, 679677, 1579741, 1579773, 1580765, 1580797, 1596125,
    1596157, 1597149, 1597181, 1710813, 1710845, 1711837, 1711869, 1727197, 1727229, 1728221,
    1728253]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1917
  vertex := 5
  masks := [1055453, 1055485, 1056477, 1056509, 1071837, 1071869, 1072861, 1072893, 1186525,
    1186557, 1187549, 1187581, 1202909, 1202941, 1203933, 1203965, 1579741, 1579773, 1580765,
    1580797, 1596125, 1596157, 1597149, 1597181, 1710813, 1710845, 1711837, 1711869, 1727197,
    1727229, 1728221, 1728253]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 0
  masks := [6911, 7935, 23295, 24319, 137983, 139007, 154367, 155391, 531199, 532223, 547583,
    548607, 662271, 663295, 678655, 679679, 1055487, 1056511, 1071871, 1072895, 1186559,
    1187583, 1202943, 1203967, 1579775, 1580799, 1596159, 1597183, 1710847, 1711871, 1727231,
    1728255]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 1
  masks := [7903, 7935, 24287, 24319, 138975, 139007, 155359, 155391, 532191, 532223, 548575,
    548607, 663263, 663295, 679647, 679679, 1056479, 1056511, 1072863, 1072895, 1187551,
    1187583, 1203935, 1203967, 1580767, 1580799, 1597151, 1597183, 1711839, 1711871, 1728223,
    1728255]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 2
  masks := [23263, 23295, 24287, 24319, 154335, 154367, 155359, 155391, 547551, 547583, 548575,
    548607, 678623, 678655, 679647, 679679, 1071839, 1071871, 1072863, 1072895, 1202911,
    1202943, 1203935, 1203967, 1596127, 1596159, 1597151, 1597183, 1727199, 1727231, 1728223,
    1728255]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 3
  masks := [137951, 137983, 138975, 139007, 154335, 154367, 155359, 155391, 662239, 662271,
    663263, 663295, 678623, 678655, 679647, 679679, 1186527, 1186559, 1187551, 1187583, 1202911,
    1202943, 1203935, 1203967, 1710815, 1710847, 1711839, 1711871, 1727199, 1727231, 1728223,
    1728255]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 4
  masks := [531167, 531199, 532191, 532223, 547551, 547583, 548575, 548607, 662239, 662271,
    663263, 663295, 678623, 678655, 679647, 679679, 1579743, 1579775, 1580767, 1580799, 1596127,
    1596159, 1597151, 1597183, 1710815, 1710847, 1711839, 1711871, 1727199, 1727231, 1728223,
    1728255]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 1919
  vertex := 5
  masks := [1055455, 1055487, 1056479, 1056511, 1071839, 1071871, 1072863, 1072895, 1186527,
    1186559, 1187551, 1187583, 1202911, 1202943, 1203935, 1203967, 1579743, 1579775, 1580767,
    1580799, 1596127, 1596159, 1597151, 1597183, 1710815, 1710847, 1711839, 1711871, 1727199,
    1727231, 1728223, 1728255]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 0
  masks := [7100, 8124, 23484, 24508, 138172, 139196, 154556, 155580, 531388, 532412, 547772,
    548796, 662460, 663484, 678844, 679868, 1055676, 1056700, 1072060, 1073084, 1186748,
    1187772, 1203132, 1204156, 1579964, 1580988, 1596348, 1597372, 1711036, 1712060, 1727420,
    1728444]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 1
  masks := [8092, 8124, 24476, 24508, 139164, 139196, 155548, 155580, 532380, 532412, 548764,
    548796, 663452, 663484, 679836, 679868, 1056668, 1056700, 1073052, 1073084, 1187740,
    1187772, 1204124, 1204156, 1580956, 1580988, 1597340, 1597372, 1712028, 1712060, 1728412,
    1728444]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 2
  masks := [23452, 23484, 24476, 24508, 154524, 154556, 155548, 155580, 547740, 547772, 548764,
    548796, 678812, 678844, 679836, 679868, 1072028, 1072060, 1073052, 1073084, 1203100,
    1203132, 1204124, 1204156, 1596316, 1596348, 1597340, 1597372, 1727388, 1727420, 1728412,
    1728444]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 3
  masks := [138140, 138172, 139164, 139196, 154524, 154556, 155548, 155580, 662428, 662460,
    663452, 663484, 678812, 678844, 679836, 679868, 1186716, 1186748, 1187740, 1187772, 1203100,
    1203132, 1204124, 1204156, 1711004, 1711036, 1712028, 1712060, 1727388, 1727420, 1728412,
    1728444]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 4
  masks := [531356, 531388, 532380, 532412, 547740, 547772, 548764, 548796, 662428, 662460,
    663452, 663484, 678812, 678844, 679836, 679868, 1579932, 1579964, 1580956, 1580988, 1596316,
    1596348, 1597340, 1597372, 1711004, 1711036, 1712028, 1712060, 1727388, 1727420, 1728412,
    1728444]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2012
  vertex := 5
  masks := [1055644, 1055676, 1056668, 1056700, 1072028, 1072060, 1073052, 1073084, 1186716,
    1186748, 1187740, 1187772, 1203100, 1203132, 1204124, 1204156, 1579932, 1579964, 1580956,
    1580988, 1596316, 1596348, 1597340, 1597372, 1711004, 1711036, 1712028, 1712060, 1727388,
    1727420, 1728412, 1728444]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 0
  masks := [7101, 8125, 23485, 24509, 138173, 139197, 154557, 155581, 531389, 532413, 547773,
    548797, 662461, 663485, 678845, 679869, 1055677, 1056701, 1072061, 1073085, 1186749,
    1187773, 1203133, 1204157, 1579965, 1580989, 1596349, 1597373, 1711037, 1712061, 1727421,
    1728445]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 1
  masks := [8093, 8125, 24477, 24509, 139165, 139197, 155549, 155581, 532381, 532413, 548765,
    548797, 663453, 663485, 679837, 679869, 1056669, 1056701, 1073053, 1073085, 1187741,
    1187773, 1204125, 1204157, 1580957, 1580989, 1597341, 1597373, 1712029, 1712061, 1728413,
    1728445]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 2
  masks := [23453, 23485, 24477, 24509, 154525, 154557, 155549, 155581, 547741, 547773, 548765,
    548797, 678813, 678845, 679837, 679869, 1072029, 1072061, 1073053, 1073085, 1203101,
    1203133, 1204125, 1204157, 1596317, 1596349, 1597341, 1597373, 1727389, 1727421, 1728413,
    1728445]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 3
  masks := [138141, 138173, 139165, 139197, 154525, 154557, 155549, 155581, 662429, 662461,
    663453, 663485, 678813, 678845, 679837, 679869, 1186717, 1186749, 1187741, 1187773, 1203101,
    1203133, 1204125, 1204157, 1711005, 1711037, 1712029, 1712061, 1727389, 1727421, 1728413,
    1728445]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 4
  masks := [531357, 531389, 532381, 532413, 547741, 547773, 548765, 548797, 662429, 662461,
    663453, 663485, 678813, 678845, 679837, 679869, 1579933, 1579965, 1580957, 1580989, 1596317,
    1596349, 1597341, 1597373, 1711005, 1711037, 1712029, 1712061, 1727389, 1727421, 1728413,
    1728445]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2013
  vertex := 5
  masks := [1055645, 1055677, 1056669, 1056701, 1072029, 1072061, 1073053, 1073085, 1186717,
    1186749, 1187741, 1187773, 1203101, 1203133, 1204125, 1204157, 1579933, 1579965, 1580957,
    1580989, 1596317, 1596349, 1597341, 1597373, 1711005, 1711037, 1712029, 1712061, 1727389,
    1727421, 1728413, 1728445]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 0
  masks := [7102, 8126, 23486, 24510, 138174, 139198, 154558, 155582, 531390, 532414, 547774,
    548798, 662462, 663486, 678846, 679870, 1055678, 1056702, 1072062, 1073086, 1186750,
    1187774, 1203134, 1204158, 1579966, 1580990, 1596350, 1597374, 1711038, 1712062, 1727422,
    1728446]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 1
  masks := [8094, 8126, 24478, 24510, 139166, 139198, 155550, 155582, 532382, 532414, 548766,
    548798, 663454, 663486, 679838, 679870, 1056670, 1056702, 1073054, 1073086, 1187742,
    1187774, 1204126, 1204158, 1580958, 1580990, 1597342, 1597374, 1712030, 1712062, 1728414,
    1728446]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 2
  masks := [23454, 23486, 24478, 24510, 154526, 154558, 155550, 155582, 547742, 547774, 548766,
    548798, 678814, 678846, 679838, 679870, 1072030, 1072062, 1073054, 1073086, 1203102,
    1203134, 1204126, 1204158, 1596318, 1596350, 1597342, 1597374, 1727390, 1727422, 1728414,
    1728446]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 3
  masks := [138142, 138174, 139166, 139198, 154526, 154558, 155550, 155582, 662430, 662462,
    663454, 663486, 678814, 678846, 679838, 679870, 1186718, 1186750, 1187742, 1187774, 1203102,
    1203134, 1204126, 1204158, 1711006, 1711038, 1712030, 1712062, 1727390, 1727422, 1728414,
    1728446]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 4
  masks := [531358, 531390, 532382, 532414, 547742, 547774, 548766, 548798, 662430, 662462,
    663454, 663486, 678814, 678846, 679838, 679870, 1579934, 1579966, 1580958, 1580990, 1596318,
    1596350, 1597342, 1597374, 1711006, 1711038, 1712030, 1712062, 1727390, 1727422, 1728414,
    1728446]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2014
  vertex := 5
  masks := [1055646, 1055678, 1056670, 1056702, 1072030, 1072062, 1073054, 1073086, 1186718,
    1186750, 1187742, 1187774, 1203102, 1203134, 1204126, 1204158, 1579934, 1579966, 1580958,
    1580990, 1596318, 1596350, 1597342, 1597374, 1711006, 1711038, 1712030, 1712062, 1727390,
    1727422, 1728414, 1728446]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014
end
