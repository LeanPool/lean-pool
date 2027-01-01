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
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 0
  masks := [7103, 8127, 23487, 24511, 138175, 139199, 154559, 155583, 531391, 532415, 547775,
    548799, 662463, 663487, 678847, 679871, 1055679, 1056703, 1072063, 1073087, 1186751,
    1187775, 1203135, 1204159, 1579967, 1580991, 1596351, 1597375, 1711039, 1712063, 1727423,
    1728447]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 1
  masks := [8095, 8127, 24479, 24511, 139167, 139199, 155551, 155583, 532383, 532415, 548767,
    548799, 663455, 663487, 679839, 679871, 1056671, 1056703, 1073055, 1073087, 1187743,
    1187775, 1204127, 1204159, 1580959, 1580991, 1597343, 1597375, 1712031, 1712063, 1728415,
    1728447]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 2
  masks := [23455, 23487, 24479, 24511, 154527, 154559, 155551, 155583, 547743, 547775, 548767,
    548799, 678815, 678847, 679839, 679871, 1072031, 1072063, 1073055, 1073087, 1203103,
    1203135, 1204127, 1204159, 1596319, 1596351, 1597343, 1597375, 1727391, 1727423, 1728415,
    1728447]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 3
  masks := [138143, 138175, 139167, 139199, 154527, 154559, 155551, 155583, 662431, 662463,
    663455, 663487, 678815, 678847, 679839, 679871, 1186719, 1186751, 1187743, 1187775, 1203103,
    1203135, 1204127, 1204159, 1711007, 1711039, 1712031, 1712063, 1727391, 1727423, 1728415,
    1728447]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 4
  masks := [531359, 531391, 532383, 532415, 547743, 547775, 548767, 548799, 662431, 662463,
    663455, 663487, 678815, 678847, 679839, 679871, 1579935, 1579967, 1580959, 1580991, 1596319,
    1596351, 1597343, 1597375, 1711007, 1711039, 1712031, 1712063, 1727391, 1727423, 1728415,
    1728447]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2015
  vertex := 5
  masks := [1055647, 1055679, 1056671, 1056703, 1072031, 1072063, 1073055, 1073087, 1186719,
    1186751, 1187743, 1187775, 1203103, 1203135, 1204127, 1204159, 1579935, 1579967, 1580959,
    1580991, 1596319, 1596351, 1597343, 1597375, 1711007, 1711039, 1712031, 1712063, 1727391,
    1727423, 1728415, 1728447]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 0
  masks := [7166, 8190, 23550, 24574, 138238, 139262, 154622, 155646, 531454, 532478, 547838,
    548862, 662526, 663550, 678910, 679934, 1055742, 1056766, 1072126, 1073150, 1186814,
    1187838, 1203198, 1204222, 1580030, 1581054, 1596414, 1597438, 1711102, 1712126, 1727486,
    1728510]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 1
  masks := [8158, 8190, 24542, 24574, 139230, 139262, 155614, 155646, 532446, 532478, 548830,
    548862, 663518, 663550, 679902, 679934, 1056734, 1056766, 1073118, 1073150, 1187806,
    1187838, 1204190, 1204222, 1581022, 1581054, 1597406, 1597438, 1712094, 1712126, 1728478,
    1728510]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 2
  masks := [23518, 23550, 24542, 24574, 154590, 154622, 155614, 155646, 547806, 547838, 548830,
    548862, 678878, 678910, 679902, 679934, 1072094, 1072126, 1073118, 1073150, 1203166,
    1203198, 1204190, 1204222, 1596382, 1596414, 1597406, 1597438, 1727454, 1727486, 1728478,
    1728510]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 3
  masks := [138206, 138238, 139230, 139262, 154590, 154622, 155614, 155646, 662494, 662526,
    663518, 663550, 678878, 678910, 679902, 679934, 1186782, 1186814, 1187806, 1187838, 1203166,
    1203198, 1204190, 1204222, 1711070, 1711102, 1712094, 1712126, 1727454, 1727486, 1728478,
    1728510]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 4
  masks := [531422, 531454, 532446, 532478, 547806, 547838, 548830, 548862, 662494, 662526,
    663518, 663550, 678878, 678910, 679902, 679934, 1579998, 1580030, 1581022, 1581054, 1596382,
    1596414, 1597406, 1597438, 1711070, 1711102, 1712094, 1712126, 1727454, 1727486, 1728478,
    1728510]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2046
  vertex := 5
  masks := [1055710, 1055742, 1056734, 1056766, 1072094, 1072126, 1073118, 1073150, 1186782,
    1186814, 1187806, 1187838, 1203166, 1203198, 1204190, 1204222, 1579998, 1580030, 1581022,
    1581054, 1596382, 1596414, 1597406, 1597438, 1711070, 1711102, 1712094, 1712126, 1727454,
    1727486, 1728478, 1728510]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 0
  masks := [7167, 8191, 23551, 24575, 138239, 139263, 154623, 155647, 531455, 532479, 547839,
    548863, 662527, 663551, 678911, 679935, 1055743, 1056767, 1072127, 1073151, 1186815,
    1187839, 1203199, 1204223, 1580031, 1581055, 1596415, 1597439, 1711103, 1712127, 1727487,
    1728511]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 1
  masks := [8159, 8191, 24543, 24575, 139231, 139263, 155615, 155647, 532447, 532479, 548831,
    548863, 663519, 663551, 679903, 679935, 1056735, 1056767, 1073119, 1073151, 1187807,
    1187839, 1204191, 1204223, 1581023, 1581055, 1597407, 1597439, 1712095, 1712127, 1728479,
    1728511]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 2
  masks := [23519, 23551, 24543, 24575, 154591, 154623, 155615, 155647, 547807, 547839, 548831,
    548863, 678879, 678911, 679903, 679935, 1072095, 1072127, 1073119, 1073151, 1203167,
    1203199, 1204191, 1204223, 1596383, 1596415, 1597407, 1597439, 1727455, 1727487, 1728479,
    1728511]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 3
  masks := [138207, 138239, 139231, 139263, 154591, 154623, 155615, 155647, 662495, 662527,
    663519, 663551, 678879, 678911, 679903, 679935, 1186783, 1186815, 1187807, 1187839, 1203167,
    1203199, 1204191, 1204223, 1711071, 1711103, 1712095, 1712127, 1727455, 1727487, 1728479,
    1728511]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 4
  masks := [531423, 531455, 532447, 532479, 547807, 547839, 548831, 548863, 662495, 662527,
    663519, 663551, 678879, 678911, 679903, 679935, 1579999, 1580031, 1581023, 1581055, 1596383,
    1596415, 1597407, 1597439, 1711071, 1711103, 1712095, 1712127, 1727455, 1727487, 1728479,
    1728511]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 2047
  vertex := 5
  masks := [1055711, 1055743, 1056735, 1056767, 1072095, 1072127, 1073119, 1073151, 1186783,
    1186815, 1187807, 1187839, 1203167, 1203199, 1204191, 1204223, 1579999, 1580031, 1581023,
    1581055, 1596383, 1596415, 1597407, 1597439, 1711071, 1711103, 1712095, 1712127, 1727455,
    1727487, 1728479, 1728511]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 0
  masks := [15292, 16316, 31676, 32700, 146364, 147388, 162748, 163772, 539580, 540604, 555964,
    556988, 670652, 671676, 687036, 688060, 1063868, 1064892, 1080252, 1081276, 1194940,
    1195964, 1211324, 1212348, 1588156, 1589180, 1604540, 1605564, 1719228, 1720252, 1735612,
    1736636]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 1
  masks := [16284, 16316, 32668, 32700, 147356, 147388, 163740, 163772, 540572, 540604, 556956,
    556988, 671644, 671676, 688028, 688060, 1064860, 1064892, 1081244, 1081276, 1195932,
    1195964, 1212316, 1212348, 1589148, 1589180, 1605532, 1605564, 1720220, 1720252, 1736604,
    1736636]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 2
  masks := [31644, 31676, 32668, 32700, 162716, 162748, 163740, 163772, 555932, 555964, 556956,
    556988, 687004, 687036, 688028, 688060, 1080220, 1080252, 1081244, 1081276, 1211292,
    1211324, 1212316, 1212348, 1604508, 1604540, 1605532, 1605564, 1735580, 1735612, 1736604,
    1736636]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 3
  masks := [146332, 146364, 147356, 147388, 162716, 162748, 163740, 163772, 670620, 670652,
    671644, 671676, 687004, 687036, 688028, 688060, 1194908, 1194940, 1195932, 1195964, 1211292,
    1211324, 1212316, 1212348, 1719196, 1719228, 1720220, 1720252, 1735580, 1735612, 1736604,
    1736636]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 4
  masks := [539548, 539580, 540572, 540604, 555932, 555964, 556956, 556988, 670620, 670652,
    671644, 671676, 687004, 687036, 688028, 688060, 1588124, 1588156, 1589148, 1589180, 1604508,
    1604540, 1605532, 1605564, 1719196, 1719228, 1720220, 1720252, 1735580, 1735612, 1736604,
    1736636]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4060
  vertex := 5
  masks := [1063836, 1063868, 1064860, 1064892, 1080220, 1080252, 1081244, 1081276, 1194908,
    1194940, 1195932, 1195964, 1211292, 1211324, 1212316, 1212348, 1588124, 1588156, 1589148,
    1589180, 1604508, 1604540, 1605532, 1605564, 1719196, 1719228, 1720220, 1720252, 1735580,
    1735612, 1736604, 1736636]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 0
  masks := [15293, 16317, 31677, 32701, 146365, 147389, 162749, 163773, 539581, 540605, 555965,
    556989, 670653, 671677, 687037, 688061, 1063869, 1064893, 1080253, 1081277, 1194941,
    1195965, 1211325, 1212349, 1588157, 1589181, 1604541, 1605565, 1719229, 1720253, 1735613,
    1736637]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 1
  masks := [16285, 16317, 32669, 32701, 147357, 147389, 163741, 163773, 540573, 540605, 556957,
    556989, 671645, 671677, 688029, 688061, 1064861, 1064893, 1081245, 1081277, 1195933,
    1195965, 1212317, 1212349, 1589149, 1589181, 1605533, 1605565, 1720221, 1720253, 1736605,
    1736637]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 2
  masks := [31645, 31677, 32669, 32701, 162717, 162749, 163741, 163773, 555933, 555965, 556957,
    556989, 687005, 687037, 688029, 688061, 1080221, 1080253, 1081245, 1081277, 1211293,
    1211325, 1212317, 1212349, 1604509, 1604541, 1605533, 1605565, 1735581, 1735613, 1736605,
    1736637]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 3
  masks := [146333, 146365, 147357, 147389, 162717, 162749, 163741, 163773, 670621, 670653,
    671645, 671677, 687005, 687037, 688029, 688061, 1194909, 1194941, 1195933, 1195965, 1211293,
    1211325, 1212317, 1212349, 1719197, 1719229, 1720221, 1720253, 1735581, 1735613, 1736605,
    1736637]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 4
  masks := [539549, 539581, 540573, 540605, 555933, 555965, 556957, 556989, 670621, 670653,
    671645, 671677, 687005, 687037, 688029, 688061, 1588125, 1588157, 1589149, 1589181, 1604509,
    1604541, 1605533, 1605565, 1719197, 1719229, 1720221, 1720253, 1735581, 1735613, 1736605,
    1736637]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4061
  vertex := 5
  masks := [1063837, 1063869, 1064861, 1064893, 1080221, 1080253, 1081245, 1081277, 1194909,
    1194941, 1195933, 1195965, 1211293, 1211325, 1212317, 1212349, 1588125, 1588157, 1589149,
    1589181, 1604509, 1604541, 1605533, 1605565, 1719197, 1719229, 1720221, 1720253, 1735581,
    1735613, 1736605, 1736637]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 0
  masks := [15295, 16319, 31679, 32703, 146367, 147391, 162751, 163775, 539583, 540607, 555967,
    556991, 670655, 671679, 687039, 688063, 1063871, 1064895, 1080255, 1081279, 1194943,
    1195967, 1211327, 1212351, 1588159, 1589183, 1604543, 1605567, 1719231, 1720255, 1735615,
    1736639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 1
  masks := [16287, 16319, 32671, 32703, 147359, 147391, 163743, 163775, 540575, 540607, 556959,
    556991, 671647, 671679, 688031, 688063, 1064863, 1064895, 1081247, 1081279, 1195935,
    1195967, 1212319, 1212351, 1589151, 1589183, 1605535, 1605567, 1720223, 1720255, 1736607,
    1736639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 2
  masks := [31647, 31679, 32671, 32703, 162719, 162751, 163743, 163775, 555935, 555967, 556959,
    556991, 687007, 687039, 688031, 688063, 1080223, 1080255, 1081247, 1081279, 1211295,
    1211327, 1212319, 1212351, 1604511, 1604543, 1605535, 1605567, 1735583, 1735615, 1736607,
    1736639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 3
  masks := [146335, 146367, 147359, 147391, 162719, 162751, 163743, 163775, 670623, 670655,
    671647, 671679, 687007, 687039, 688031, 688063, 1194911, 1194943, 1195935, 1195967, 1211295,
    1211327, 1212319, 1212351, 1719199, 1719231, 1720223, 1720255, 1735583, 1735615, 1736607,
    1736639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 4
  masks := [539551, 539583, 540575, 540607, 555935, 555967, 556959, 556991, 670623, 670655,
    671647, 671679, 687007, 687039, 688031, 688063, 1588127, 1588159, 1589151, 1589183, 1604511,
    1604543, 1605535, 1605567, 1719199, 1719231, 1720223, 1720255, 1735583, 1735615, 1736607,
    1736639]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4063
  vertex := 5
  masks := [1063839, 1063871, 1064863, 1064895, 1080223, 1080255, 1081247, 1081279, 1194911,
    1194943, 1195935, 1195967, 1211295, 1211327, 1212319, 1212351, 1588127, 1588159, 1589151,
    1589183, 1604511, 1604543, 1605535, 1605567, 1719199, 1719231, 1720223, 1720255, 1735583,
    1735615, 1736607, 1736639]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 0
  masks := [15359, 16383, 31743, 32767, 146431, 147455, 162815, 163839, 539647, 540671, 556031,
    557055, 670719, 671743, 687103, 688127, 1063935, 1064959, 1080319, 1081343, 1195007,
    1196031, 1211391, 1212415, 1588223, 1589247, 1604607, 1605631, 1719295, 1720319, 1735679,
    1736703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 1
  masks := [16351, 16383, 32735, 32767, 147423, 147455, 163807, 163839, 540639, 540671, 557023,
    557055, 671711, 671743, 688095, 688127, 1064927, 1064959, 1081311, 1081343, 1195999,
    1196031, 1212383, 1212415, 1589215, 1589247, 1605599, 1605631, 1720287, 1720319, 1736671,
    1736703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 2
  masks := [31711, 31743, 32735, 32767, 162783, 162815, 163807, 163839, 555999, 556031, 557023,
    557055, 687071, 687103, 688095, 688127, 1080287, 1080319, 1081311, 1081343, 1211359,
    1211391, 1212383, 1212415, 1604575, 1604607, 1605599, 1605631, 1735647, 1735679, 1736671,
    1736703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 3
  masks := [146399, 146431, 147423, 147455, 162783, 162815, 163807, 163839, 670687, 670719,
    671711, 671743, 687071, 687103, 688095, 688127, 1194975, 1195007, 1195999, 1196031, 1211359,
    1211391, 1212383, 1212415, 1719263, 1719295, 1720287, 1720319, 1735647, 1735679, 1736671,
    1736703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 4
  masks := [539615, 539647, 540639, 540671, 555999, 556031, 557023, 557055, 670687, 670719,
    671711, 671743, 687071, 687103, 688095, 688127, 1588191, 1588223, 1589215, 1589247, 1604575,
    1604607, 1605599, 1605631, 1719263, 1719295, 1720287, 1720319, 1735647, 1735679, 1736671,
    1736703]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 4095
  vertex := 5
  masks := [1063903, 1063935, 1064927, 1064959, 1080287, 1080319, 1081311, 1081343, 1194975,
    1195007, 1195999, 1196031, 1211359, 1211391, 1212383, 1212415, 1588191, 1588223, 1589215,
    1589247, 1604575, 1604607, 1605599, 1605631, 1719263, 1719295, 1720287, 1720319, 1735647,
    1735679, 1736671, 1736703]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 0
  masks := [39409, 40433, 55793, 56817, 170481, 171505, 186865, 187889, 563697, 564721, 580081,
    581105, 694769, 695793, 711153, 712177, 1087985, 1089009, 1104369, 1105393, 1219057,
    1220081, 1235441, 1236465, 1612273, 1613297, 1628657, 1629681, 1743345, 1744369, 1759729,
    1760753]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 1
  masks := [40401, 40433, 56785, 56817, 171473, 171505, 187857, 187889, 564689, 564721, 581073,
    581105, 695761, 695793, 712145, 712177, 1088977, 1089009, 1105361, 1105393, 1220049,
    1220081, 1236433, 1236465, 1613265, 1613297, 1629649, 1629681, 1744337, 1744369, 1760721,
    1760753]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 2
  masks := [55761, 55793, 56785, 56817, 186833, 186865, 187857, 187889, 580049, 580081, 581073,
    581105, 711121, 711153, 712145, 712177, 1104337, 1104369, 1105361, 1105393, 1235409,
    1235441, 1236433, 1236465, 1628625, 1628657, 1629649, 1629681, 1759697, 1759729, 1760721,
    1760753]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 3
  masks := [170449, 170481, 171473, 171505, 186833, 186865, 187857, 187889, 694737, 694769,
    695761, 695793, 711121, 711153, 712145, 712177, 1219025, 1219057, 1220049, 1220081, 1235409,
    1235441, 1236433, 1236465, 1743313, 1743345, 1744337, 1744369, 1759697, 1759729, 1760721,
    1760753]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 4
  masks := [563665, 563697, 564689, 564721, 580049, 580081, 581073, 581105, 694737, 694769,
    695761, 695793, 711121, 711153, 712145, 712177, 1612241, 1612273, 1613265, 1613297, 1628625,
    1628657, 1629649, 1629681, 1743313, 1743345, 1744337, 1744369, 1759697, 1759729, 1760721,
    1760753]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5873
  vertex := 5
  masks := [1087953, 1087985, 1088977, 1089009, 1104337, 1104369, 1105361, 1105393, 1219025,
    1219057, 1220049, 1220081, 1235409, 1235441, 1236433, 1236465, 1612241, 1612273, 1613265,
    1613297, 1628625, 1628657, 1629649, 1629681, 1743313, 1743345, 1744337, 1744369, 1759697,
    1759729, 1760721, 1760753]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 0
  masks := [39411, 40435, 55795, 56819, 170483, 171507, 186867, 187891, 563699, 564723, 580083,
    581107, 694771, 695795, 711155, 712179, 1087987, 1089011, 1104371, 1105395, 1219059,
    1220083, 1235443, 1236467, 1612275, 1613299, 1628659, 1629683, 1743347, 1744371, 1759731,
    1760755]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 1
  masks := [40403, 40435, 56787, 56819, 171475, 171507, 187859, 187891, 564691, 564723, 581075,
    581107, 695763, 695795, 712147, 712179, 1088979, 1089011, 1105363, 1105395, 1220051,
    1220083, 1236435, 1236467, 1613267, 1613299, 1629651, 1629683, 1744339, 1744371, 1760723,
    1760755]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 2
  masks := [55763, 55795, 56787, 56819, 186835, 186867, 187859, 187891, 580051, 580083, 581075,
    581107, 711123, 711155, 712147, 712179, 1104339, 1104371, 1105363, 1105395, 1235411,
    1235443, 1236435, 1236467, 1628627, 1628659, 1629651, 1629683, 1759699, 1759731, 1760723,
    1760755]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 3
  masks := [170451, 170483, 171475, 171507, 186835, 186867, 187859, 187891, 694739, 694771,
    695763, 695795, 711123, 711155, 712147, 712179, 1219027, 1219059, 1220051, 1220083, 1235411,
    1235443, 1236435, 1236467, 1743315, 1743347, 1744339, 1744371, 1759699, 1759731, 1760723,
    1760755]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 4
  masks := [563667, 563699, 564691, 564723, 580051, 580083, 581075, 581107, 694739, 694771,
    695763, 695795, 711123, 711155, 712147, 712179, 1612243, 1612275, 1613267, 1613299, 1628627,
    1628659, 1629651, 1629683, 1743315, 1743347, 1744339, 1744371, 1759699, 1759731, 1760723,
    1760755]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5875
  vertex := 5
  masks := [1087955, 1087987, 1088979, 1089011, 1104339, 1104371, 1105363, 1105395, 1219027,
    1219059, 1220051, 1220083, 1235411, 1235443, 1236435, 1236467, 1612243, 1612275, 1613267,
    1613299, 1628627, 1628659, 1629651, 1629683, 1743315, 1743347, 1744339, 1744371, 1759699,
    1759731, 1760723, 1760755]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 0
  masks := [39415, 40439, 55799, 56823, 170487, 171511, 186871, 187895, 563703, 564727, 580087,
    581111, 694775, 695799, 711159, 712183, 1087991, 1089015, 1104375, 1105399, 1219063,
    1220087, 1235447, 1236471, 1612279, 1613303, 1628663, 1629687, 1743351, 1744375, 1759735,
    1760759]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 1
  masks := [40407, 40439, 56791, 56823, 171479, 171511, 187863, 187895, 564695, 564727, 581079,
    581111, 695767, 695799, 712151, 712183, 1088983, 1089015, 1105367, 1105399, 1220055,
    1220087, 1236439, 1236471, 1613271, 1613303, 1629655, 1629687, 1744343, 1744375, 1760727,
    1760759]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 2
  masks := [55767, 55799, 56791, 56823, 186839, 186871, 187863, 187895, 580055, 580087, 581079,
    581111, 711127, 711159, 712151, 712183, 1104343, 1104375, 1105367, 1105399, 1235415,
    1235447, 1236439, 1236471, 1628631, 1628663, 1629655, 1629687, 1759703, 1759735, 1760727,
    1760759]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 3
  masks := [170455, 170487, 171479, 171511, 186839, 186871, 187863, 187895, 694743, 694775,
    695767, 695799, 711127, 711159, 712151, 712183, 1219031, 1219063, 1220055, 1220087, 1235415,
    1235447, 1236439, 1236471, 1743319, 1743351, 1744343, 1744375, 1759703, 1759735, 1760727,
    1760759]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 4
  masks := [563671, 563703, 564695, 564727, 580055, 580087, 581079, 581111, 694743, 694775,
    695767, 695799, 711127, 711159, 712151, 712183, 1612247, 1612279, 1613271, 1613303, 1628631,
    1628663, 1629655, 1629687, 1743319, 1743351, 1744343, 1744375, 1759703, 1759735, 1760727,
    1760759]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5879
  vertex := 5
  masks := [1087959, 1087991, 1088983, 1089015, 1104343, 1104375, 1105367, 1105399, 1219031,
    1219063, 1220055, 1220087, 1235415, 1235447, 1236439, 1236471, 1612247, 1612279, 1613271,
    1613303, 1628631, 1628663, 1629655, 1629687, 1743319, 1743351, 1744343, 1744375, 1759703,
    1759735, 1760727, 1760759]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 0
  masks := [39423, 40447, 55807, 56831, 170495, 171519, 186879, 187903, 563711, 564735, 580095,
    581119, 694783, 695807, 711167, 712191, 1087999, 1089023, 1104383, 1105407, 1219071,
    1220095, 1235455, 1236479, 1612287, 1613311, 1628671, 1629695, 1743359, 1744383, 1759743,
    1760767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 1
  masks := [40415, 40447, 56799, 56831, 171487, 171519, 187871, 187903, 564703, 564735, 581087,
    581119, 695775, 695807, 712159, 712191, 1088991, 1089023, 1105375, 1105407, 1220063,
    1220095, 1236447, 1236479, 1613279, 1613311, 1629663, 1629695, 1744351, 1744383, 1760735,
    1760767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 2
  masks := [55775, 55807, 56799, 56831, 186847, 186879, 187871, 187903, 580063, 580095, 581087,
    581119, 711135, 711167, 712159, 712191, 1104351, 1104383, 1105375, 1105407, 1235423,
    1235455, 1236447, 1236479, 1628639, 1628671, 1629663, 1629695, 1759711, 1759743, 1760735,
    1760767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 3
  masks := [170463, 170495, 171487, 171519, 186847, 186879, 187871, 187903, 694751, 694783,
    695775, 695807, 711135, 711167, 712159, 712191, 1219039, 1219071, 1220063, 1220095, 1235423,
    1235455, 1236447, 1236479, 1743327, 1743359, 1744351, 1744383, 1759711, 1759743, 1760735,
    1760767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 4
  masks := [563679, 563711, 564703, 564735, 580063, 580095, 581087, 581119, 694751, 694783,
    695775, 695807, 711135, 711167, 712159, 712191, 1612255, 1612287, 1613279, 1613311, 1628639,
    1628671, 1629663, 1629695, 1743327, 1743359, 1744351, 1744383, 1759711, 1759743, 1760735,
    1760767]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5887
  vertex := 5
  masks := [1087967, 1087999, 1088991, 1089023, 1104351, 1104383, 1105375, 1105407, 1219039,
    1219071, 1220063, 1220095, 1235423, 1235455, 1236447, 1236479, 1612255, 1612287, 1613279,
    1613311, 1628639, 1628671, 1629663, 1629695, 1743327, 1743359, 1744351, 1744383, 1759711,
    1759743, 1760735, 1760767]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 0
  masks := [39475, 40499, 55859, 56883, 170547, 171571, 186931, 187955, 563763, 564787, 580147,
    581171, 694835, 695859, 711219, 712243, 1088051, 1089075, 1104435, 1105459, 1219123,
    1220147, 1235507, 1236531, 1612339, 1613363, 1628723, 1629747, 1743411, 1744435, 1759795,
    1760819]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 1
  masks := [40467, 40499, 56851, 56883, 171539, 171571, 187923, 187955, 564755, 564787, 581139,
    581171, 695827, 695859, 712211, 712243, 1089043, 1089075, 1105427, 1105459, 1220115,
    1220147, 1236499, 1236531, 1613331, 1613363, 1629715, 1629747, 1744403, 1744435, 1760787,
    1760819]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 2
  masks := [55827, 55859, 56851, 56883, 186899, 186931, 187923, 187955, 580115, 580147, 581139,
    581171, 711187, 711219, 712211, 712243, 1104403, 1104435, 1105427, 1105459, 1235475,
    1235507, 1236499, 1236531, 1628691, 1628723, 1629715, 1629747, 1759763, 1759795, 1760787,
    1760819]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 3
  masks := [170515, 170547, 171539, 171571, 186899, 186931, 187923, 187955, 694803, 694835,
    695827, 695859, 711187, 711219, 712211, 712243, 1219091, 1219123, 1220115, 1220147, 1235475,
    1235507, 1236499, 1236531, 1743379, 1743411, 1744403, 1744435, 1759763, 1759795, 1760787,
    1760819]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 4
  masks := [563731, 563763, 564755, 564787, 580115, 580147, 581139, 581171, 694803, 694835,
    695827, 695859, 711187, 711219, 712211, 712243, 1612307, 1612339, 1613331, 1613363, 1628691,
    1628723, 1629715, 1629747, 1743379, 1743411, 1744403, 1744435, 1759763, 1759795, 1760787,
    1760819]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5907
  vertex := 5
  masks := [1088019, 1088051, 1089043, 1089075, 1104403, 1104435, 1105427, 1105459, 1219091,
    1219123, 1220115, 1220147, 1235475, 1235507, 1236499, 1236531, 1612307, 1612339, 1613331,
    1613363, 1628691, 1628723, 1629715, 1629747, 1743379, 1743411, 1744403, 1744435, 1759763,
    1759795, 1760787, 1760819]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 0
  masks := [39479, 40503, 55863, 56887, 170551, 171575, 186935, 187959, 563767, 564791, 580151,
    581175, 694839, 695863, 711223, 712247, 1088055, 1089079, 1104439, 1105463, 1219127,
    1220151, 1235511, 1236535, 1612343, 1613367, 1628727, 1629751, 1743415, 1744439, 1759799,
    1760823]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 1
  masks := [40471, 40503, 56855, 56887, 171543, 171575, 187927, 187959, 564759, 564791, 581143,
    581175, 695831, 695863, 712215, 712247, 1089047, 1089079, 1105431, 1105463, 1220119,
    1220151, 1236503, 1236535, 1613335, 1613367, 1629719, 1629751, 1744407, 1744439, 1760791,
    1760823]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 2
  masks := [55831, 55863, 56855, 56887, 186903, 186935, 187927, 187959, 580119, 580151, 581143,
    581175, 711191, 711223, 712215, 712247, 1104407, 1104439, 1105431, 1105463, 1235479,
    1235511, 1236503, 1236535, 1628695, 1628727, 1629719, 1629751, 1759767, 1759799, 1760791,
    1760823]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 3
  masks := [170519, 170551, 171543, 171575, 186903, 186935, 187927, 187959, 694807, 694839,
    695831, 695863, 711191, 711223, 712215, 712247, 1219095, 1219127, 1220119, 1220151, 1235479,
    1235511, 1236503, 1236535, 1743383, 1743415, 1744407, 1744439, 1759767, 1759799, 1760791,
    1760823]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 4
  masks := [563735, 563767, 564759, 564791, 580119, 580151, 581143, 581175, 694807, 694839,
    695831, 695863, 711191, 711223, 712215, 712247, 1612311, 1612343, 1613335, 1613367, 1628695,
    1628727, 1629719, 1629751, 1743383, 1743415, 1744407, 1744439, 1759767, 1759799, 1760791,
    1760823]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5911
  vertex := 5
  masks := [1088023, 1088055, 1089047, 1089079, 1104407, 1104439, 1105431, 1105463, 1219095,
    1219127, 1220119, 1220151, 1235479, 1235511, 1236503, 1236535, 1612311, 1612343, 1613335,
    1613367, 1628695, 1628727, 1629719, 1629751, 1743383, 1743415, 1744407, 1744439, 1759767,
    1759799, 1760791, 1760823]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911
end

section
namespace EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919


/-- The checked degree masks at active vertex position 0. -/
def vertex0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 0
  masks := [39487, 40511, 55871, 56895, 170559, 171583, 186943, 187967, 563775, 564799, 580159,
    581183, 694847, 695871, 711231, 712255, 1088063, 1089087, 1104447, 1105471, 1219135,
    1220159, 1235519, 1236543, 1612351, 1613375, 1628735, 1629759, 1743423, 1744447, 1759807,
    1760831]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 1. -/
def vertex1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 1
  masks := [40479, 40511, 56863, 56895, 171551, 171583, 187935, 187967, 564767, 564799, 581151,
    581183, 695839, 695871, 712223, 712255, 1089055, 1089087, 1105439, 1105471, 1220127,
    1220159, 1236511, 1236543, 1613343, 1613375, 1629727, 1629759, 1744415, 1744447, 1760799,
    1760831]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 2. -/
def vertex2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 2
  masks := [55839, 55871, 56863, 56895, 186911, 186943, 187935, 187967, 580127, 580159, 581151,
    581183, 711199, 711231, 712223, 712255, 1104415, 1104447, 1105439, 1105471, 1235487,
    1235519, 1236511, 1236543, 1628703, 1628735, 1629727, 1629759, 1759775, 1759807, 1760799,
    1760831]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 3. -/
def vertex3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 3
  masks := [170527, 170559, 171551, 171583, 186911, 186943, 187935, 187967, 694815, 694847,
    695839, 695871, 711199, 711231, 712223, 712255, 1219103, 1219135, 1220127, 1220159, 1235487,
    1235519, 1236511, 1236543, 1743391, 1743423, 1744415, 1744447, 1759775, 1759807, 1760799,
    1760831]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 4. -/
def vertex4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 4
  masks := [563743, 563775, 564767, 564799, 580127, 580159, 581151, 581183, 694815, 694847,
    695839, 695871, 711199, 711231, 712223, 712255, 1612319, 1612351, 1613343, 1613375, 1628703,
    1628735, 1629727, 1629759, 1743391, 1743423, 1744415, 1744447, 1759775, 1759807, 1760799,
    1760831]
  verified := by decide +kernel

/-- The checked degree masks at active vertex position 5. -/
def vertex5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 5919
  vertex := 5
  masks := [1088031, 1088063, 1089055, 1089087, 1104415, 1104447, 1105439, 1105471, 1219103,
    1219135, 1220127, 1220159, 1235487, 1235519, 1236511, 1236543, 1612319, 1612351, 1613343,
    1613375, 1628703, 1628735, 1629727, 1629759, 1743391, 1743423, 1744415, 1744447, 1759775,
    1759807, 1760799, 1760831]
  verified := by decide +kernel

end EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919
end
