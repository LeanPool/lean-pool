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
namespace EN.Certificate.DegreeTransfer.More

/-- The checked degree masks for 4 active vertices, mask 510, and vertex 0. -/
def x4Mask510At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 510
  vertex := 0
  masks := [1022, 2046, 17406, 18430, 132094, 133118, 148478, 149502, 525310, 526334, 541694,
    542718, 656382, 657406, 672766, 673790, 1049598, 1050622, 1065982, 1067006, 1180670,
    1181694, 1197054, 1198078, 1573886, 1574910, 1590270, 1591294, 1704958, 1705982, 1721342,
    1722366]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 510, and vertex 1. -/
def x4Mask510At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 510
  vertex := 1
  masks := [2014, 2046, 18398, 18430, 133086, 133118, 149470, 149502, 526302, 526334, 542686,
    542718, 657374, 657406, 673758, 673790, 1050590, 1050622, 1066974, 1067006, 1181662,
    1181694, 1198046, 1198078, 1574878, 1574910, 1591262, 1591294, 1705950, 1705982, 1722334,
    1722366]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 510, and vertex 2. -/
def x4Mask510At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 510
  vertex := 2
  masks := [17374, 17406, 18398, 18430, 148446, 148478, 149470, 149502, 541662, 541694, 542686,
    542718, 672734, 672766, 673758, 673790, 1065950, 1065982, 1066974, 1067006, 1197022,
    1197054, 1198046, 1198078, 1590238, 1590270, 1591262, 1591294, 1721310, 1721342, 1722334,
    1722366]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 510, and vertex 3. -/
def x4Mask510At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 510
  vertex := 3
  masks := [132062, 132094, 133086, 133118, 148446, 148478, 149470, 149502, 656350, 656382,
    657374, 657406, 672734, 672766, 673758, 673790, 1180638, 1180670, 1181662, 1181694, 1197022,
    1197054, 1198046, 1198078, 1704926, 1704958, 1705950, 1705982, 1721310, 1721342, 1722334,
    1722366]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 510, and vertex 4. -/
def x4Mask510At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 510
  vertex := 4
  masks := [525278, 525310, 526302, 526334, 541662, 541694, 542686, 542718, 656350, 656382,
    657374, 657406, 672734, 672766, 673758, 673790, 1573854, 1573886, 1574878, 1574910, 1590238,
    1590270, 1591262, 1591294, 1704926, 1704958, 1705950, 1705982, 1721310, 1721342, 1722334,
    1722366]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 511, and vertex 0. -/
def x4Mask511At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 511
  vertex := 0
  masks := [1023, 2047, 17407, 18431, 132095, 133119, 148479, 149503, 525311, 526335, 541695,
    542719, 656383, 657407, 672767, 673791, 1049599, 1050623, 1065983, 1067007, 1180671,
    1181695, 1197055, 1198079, 1573887, 1574911, 1590271, 1591295, 1704959, 1705983, 1721343,
    1722367]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 511, and vertex 1. -/
def x4Mask511At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 511
  vertex := 1
  masks := [2015, 2047, 18399, 18431, 133087, 133119, 149471, 149503, 526303, 526335, 542687,
    542719, 657375, 657407, 673759, 673791, 1050591, 1050623, 1066975, 1067007, 1181663,
    1181695, 1198047, 1198079, 1574879, 1574911, 1591263, 1591295, 1705951, 1705983, 1722335,
    1722367]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 511, and vertex 2. -/
def x4Mask511At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 511
  vertex := 2
  masks := [17375, 17407, 18399, 18431, 148447, 148479, 149471, 149503, 541663, 541695, 542687,
    542719, 672735, 672767, 673759, 673791, 1065951, 1065983, 1066975, 1067007, 1197023,
    1197055, 1198047, 1198079, 1590239, 1590271, 1591263, 1591295, 1721311, 1721343, 1722335,
    1722367]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 511, and vertex 3. -/
def x4Mask511At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 511
  vertex := 3
  masks := [132063, 132095, 133087, 133119, 148447, 148479, 149471, 149503, 656351, 656383,
    657375, 657407, 672735, 672767, 673759, 673791, 1180639, 1180671, 1181663, 1181695, 1197023,
    1197055, 1198047, 1198079, 1704927, 1704959, 1705951, 1705983, 1721311, 1721343, 1722335,
    1722367]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 511, and vertex 4. -/
def x4Mask511At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 511
  vertex := 4
  masks := [525279, 525311, 526303, 526335, 541663, 541695, 542687, 542719, 656351, 656383,
    657375, 657407, 672735, 672767, 673759, 673791, 1573855, 1573887, 1574879, 1574911, 1590239,
    1590271, 1591263, 1591295, 1704927, 1704959, 1705951, 1705983, 1721311, 1721343, 1722335,
    1722367]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 0. -/
def x4Mask633At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 0
  masks := [2297, 3321, 18681, 19705, 133369, 134393, 149753, 150777, 526585, 527609, 542969,
    543993, 657657, 658681, 674041, 675065, 1050873, 1051897, 1067257, 1068281, 1181945,
    1182969, 1198329, 1199353, 1575161, 1576185, 1591545, 1592569, 1706233, 1707257, 1722617,
    1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 1. -/
def x4Mask633At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 1
  masks := [3289, 3321, 19673, 19705, 134361, 134393, 150745, 150777, 527577, 527609, 543961,
    543993, 658649, 658681, 675033, 675065, 1051865, 1051897, 1068249, 1068281, 1182937,
    1182969, 1199321, 1199353, 1576153, 1576185, 1592537, 1592569, 1707225, 1707257, 1723609,
    1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 2. -/
def x4Mask633At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 2
  masks := [18649, 18681, 19673, 19705, 149721, 149753, 150745, 150777, 542937, 542969, 543961,
    543993, 674009, 674041, 675033, 675065, 1067225, 1067257, 1068249, 1068281, 1198297,
    1198329, 1199321, 1199353, 1591513, 1591545, 1592537, 1592569, 1722585, 1722617, 1723609,
    1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 3. -/
def x4Mask633At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 3
  masks := [133337, 133369, 134361, 134393, 149721, 149753, 150745, 150777, 657625, 657657,
    658649, 658681, 674009, 674041, 675033, 675065, 1181913, 1181945, 1182937, 1182969, 1198297,
    1198329, 1199321, 1199353, 1706201, 1706233, 1707225, 1707257, 1722585, 1722617, 1723609,
    1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 4. -/
def x4Mask633At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 4
  masks := [526553, 526585, 527577, 527609, 542937, 542969, 543961, 543993, 657625, 657657,
    658649, 658681, 674009, 674041, 675033, 675065, 1575129, 1575161, 1576153, 1576185, 1591513,
    1591545, 1592537, 1592569, 1706201, 1706233, 1707225, 1707257, 1722585, 1722617, 1723609,
    1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 633, and vertex 5. -/
def x4Mask633At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 633
  vertex := 5
  masks := [1050841, 1050873, 1051865, 1051897, 1067225, 1067257, 1068249, 1068281, 1181913,
    1181945, 1182937, 1182969, 1198297, 1198329, 1199321, 1199353, 1575129, 1575161, 1576153,
    1576185, 1591513, 1591545, 1592537, 1592569, 1706201, 1706233, 1707225, 1707257, 1722585,
    1722617, 1723609, 1723641]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 0. -/
def x4Mask635At0 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 0
  masks := [2299, 3323, 18683, 19707, 133371, 134395, 149755, 150779, 526587, 527611, 542971,
    543995, 657659, 658683, 674043, 675067, 1050875, 1051899, 1067259, 1068283, 1181947,
    1182971, 1198331, 1199355, 1575163, 1576187, 1591547, 1592571, 1706235, 1707259, 1722619,
    1723643]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 1. -/
def x4Mask635At1 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 1
  masks := [3291, 3323, 19675, 19707, 134363, 134395, 150747, 150779, 527579, 527611, 543963,
    543995, 658651, 658683, 675035, 675067, 1051867, 1051899, 1068251, 1068283, 1182939,
    1182971, 1199323, 1199355, 1576155, 1576187, 1592539, 1592571, 1707227, 1707259, 1723611,
    1723643]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 2. -/
def x4Mask635At2 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 2
  masks := [18651, 18683, 19675, 19707, 149723, 149755, 150747, 150779, 542939, 542971, 543963,
    543995, 674011, 674043, 675035, 675067, 1067227, 1067259, 1068251, 1068283, 1198299,
    1198331, 1199323, 1199355, 1591515, 1591547, 1592539, 1592571, 1722587, 1722619, 1723611,
    1723643]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 3. -/
def x4Mask635At3 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 3
  masks := [133339, 133371, 134363, 134395, 149723, 149755, 150747, 150779, 657627, 657659,
    658651, 658683, 674011, 674043, 675035, 675067, 1181915, 1181947, 1182939, 1182971, 1198299,
    1198331, 1199323, 1199355, 1706203, 1706235, 1707227, 1707259, 1722587, 1722619, 1723611,
    1723643]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 4. -/
def x4Mask635At4 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 4
  masks := [526555, 526587, 527579, 527611, 542939, 542971, 543963, 543995, 657627, 657659,
    658651, 658683, 674011, 674043, 675035, 675067, 1575131, 1575163, 1576155, 1576187, 1591515,
    1591547, 1592539, 1592571, 1706203, 1706235, 1707227, 1707259, 1722587, 1722619, 1723611,
    1723643]
  verified := by decide +kernel

/-- The checked degree masks for 4 active vertices, mask 635, and vertex 5. -/
def x4Mask635At5 : CheckedDegreeMasks where
  level := 4
  smaller := by decide
  mask := 635
  vertex := 5
  masks := [1050843, 1050875, 1051867, 1051899, 1067227, 1067259, 1068251, 1068283, 1181915,
    1181947, 1182939, 1182971, 1198299, 1198331, 1199323, 1199355, 1575131, 1575163, 1576155,
    1576187, 1591515, 1591547, 1592539, 1592571, 1706203, 1706235, 1707227, 1707259, 1722587,
    1722619, 1723611, 1723643]
  verified := by decide +kernel

end EN.Certificate.DegreeTransfer.More
