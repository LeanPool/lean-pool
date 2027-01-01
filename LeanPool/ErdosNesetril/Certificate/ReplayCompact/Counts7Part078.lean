/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayBacktracking

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

/- EN.Certificate.ReplayCompact.Counts7Part078 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part078 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount624 : (compactKeysOfMask (44857 : ActiveMask 5)
    (compactStabilizer (44857 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount625 : (compactKeysOfMask (44858 : ActiveMask 5)
    (compactStabilizer (44858 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount626 : (compactKeysOfMask (44859 : ActiveMask 5)
    (compactStabilizer (44859 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount627 : (compactKeysOfMask (44862 : ActiveMask 5)
    (compactStabilizer (44862 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount628 : (compactKeysOfMask (44863 : ActiveMask 5)
    (compactStabilizer (44863 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount629 : (compactKeysOfMask (44922 : ActiveMask 5)
    (compactStabilizer (44922 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount630 : (compactKeysOfMask (44923 : ActiveMask 5)
    (compactStabilizer (44923 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount631 : (compactKeysOfMask (44924 : ActiveMask 5)
    (compactStabilizer (44924 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 78 of the active mask enumeration, in canonical order. -/
def maskPart78 : List (ActiveMask 5) := [44857, 44858, 44859, 44862, 44863, 44922, 44923, 44924]
/-- Part 78 of the canonical pattern counts, in the corresponding mask order. -/
def countPart78 : List Nat := [22, 55, 66, 38, 46, 38, 46, 36]

theorem partCheck78 : maskPart78.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart78 := by
  simp only [maskPart78, countPart78, List.map_cons, List.map_nil, maskCount624, maskCount625,
    maskCount626, maskCount627, maskCount628, maskCount629, maskCount630, maskCount631]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part079 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount632 : (compactKeysOfMask (44925 : ActiveMask 5)
    (compactStabilizer (44925 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount633 : (compactKeysOfMask (44926 : ActiveMask 5)
    (compactStabilizer (44926 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount634 : (compactKeysOfMask (44927 : ActiveMask 5)
    (compactStabilizer (44927 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount635 : (compactKeysOfMask (45054 : ActiveMask 5)
    (compactStabilizer (45054 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount636 : (compactKeysOfMask (45055 : ActiveMask 5)
    (compactStabilizer (45055 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount637 : (compactKeysOfMask (48029 : ActiveMask 5)
    (compactStabilizer (48029 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount638 : (compactKeysOfMask (48031 : ActiveMask 5)
    (compactStabilizer (48031 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount639 : (compactKeysOfMask (48044 : ActiveMask 5)
    (compactStabilizer (48044 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 79 of the active mask enumeration, in canonical order. -/
def maskPart79 : List (ActiveMask 5) := [44925, 44926, 44927, 45054, 45055, 48029, 48031, 48044]
/-- Part 79 of the canonical pattern counts, in the corresponding mask order. -/
def countPart79 : List Nat := [43, 78, 91, 30, 36, 0, 0, 22]

theorem partCheck79 : maskPart79.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart79 := by
  simp only [maskPart79, countPart79, List.map_cons, List.map_nil, maskCount632, maskCount633,
    maskCount634, maskCount635, maskCount636, maskCount637, maskCount638, maskCount639]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part080 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount640 : (compactKeysOfMask (48045 : ActiveMask 5)
    (compactStabilizer (48045 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount641 : (compactKeysOfMask (48047 : ActiveMask 5)
    (compactStabilizer (48047 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount642 : (compactKeysOfMask (48048 : ActiveMask 5)
    (compactStabilizer (48048 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount643 : (compactKeysOfMask (48049 : ActiveMask 5)
    (compactStabilizer (48049 : ActiveMask 5))).length = 39 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount644 : (compactKeysOfMask (48051 : ActiveMask 5)
    (compactStabilizer (48051 : ActiveMask 5))).length = 29 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount645 : (compactKeysOfMask (48052 : ActiveMask 5)
    (compactStabilizer (48052 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount646 : (compactKeysOfMask (48053 : ActiveMask 5)
    (compactStabilizer (48053 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount647 : (compactKeysOfMask (48055 : ActiveMask 5)
    (compactStabilizer (48055 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 80 of the active mask enumeration, in canonical order. -/
def maskPart80 : List (ActiveMask 5) := [48045, 48047, 48048, 48049, 48051, 48052, 48053, 48055]
/-- Part 80 of the canonical pattern counts, in the corresponding mask order. -/
def countPart80 : List Nat := [42, 31, 20, 39, 29, 34, 66, 46]

theorem partCheck80 : maskPart80.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart80 := by
  simp only [maskPart80, countPart80, List.map_cons, List.map_nil, maskCount640, maskCount641,
    maskCount642, maskCount643, maskCount644, maskCount645, maskCount646, maskCount647]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part081 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount648 : (compactKeysOfMask (48060 : ActiveMask 5)
    (compactStabilizer (48060 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount649 : (compactKeysOfMask (48061 : ActiveMask 5)
    (compactStabilizer (48061 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount650 : (compactKeysOfMask (48063 : ActiveMask 5)
    (compactStabilizer (48063 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount651 : (compactKeysOfMask (48095 : ActiveMask 5)
    (compactStabilizer (48095 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount652 : (compactKeysOfMask (48108 : ActiveMask 5)
    (compactStabilizer (48108 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount653 : (compactKeysOfMask (48109 : ActiveMask 5)
    (compactStabilizer (48109 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount654 : (compactKeysOfMask (48111 : ActiveMask 5)
    (compactStabilizer (48111 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount655 : (compactKeysOfMask (48112 : ActiveMask 5)
    (compactStabilizer (48112 : ActiveMask 5))).length = 26 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 81 of the active mask enumeration, in canonical order. -/
def maskPart81 : List (ActiveMask 5) := [48060, 48061, 48063, 48095, 48108, 48109, 48111, 48112]
/-- Part 81 of the canonical pattern counts, in the corresponding mask order. -/
def countPart81 : List Nat := [28, 51, 38, 0, 28, 51, 38, 26]

theorem partCheck81 : maskPart81.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart81 := by
  simp only [maskPart81, countPart81, List.map_cons, List.map_nil, maskCount648, maskCount649,
    maskCount650, maskCount651, maskCount652, maskCount653, maskCount654, maskCount655]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part082 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part082 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount656 : (compactKeysOfMask (48113 : ActiveMask 5)
    (compactStabilizer (48113 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount657 : (compactKeysOfMask (48115 : ActiveMask 5)
    (compactStabilizer (48115 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount658 : (compactKeysOfMask (48116 : ActiveMask 5)
    (compactStabilizer (48116 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount659 : (compactKeysOfMask (48117 : ActiveMask 5)
    (compactStabilizer (48117 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount660 : (compactKeysOfMask (48119 : ActiveMask 5)
    (compactStabilizer (48119 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount661 : (compactKeysOfMask (48124 : ActiveMask 5)
    (compactStabilizer (48124 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount662 : (compactKeysOfMask (48125 : ActiveMask 5)
    (compactStabilizer (48125 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount663 : (compactKeysOfMask (48127 : ActiveMask 5)
    (compactStabilizer (48127 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 82 of the active mask enumeration, in canonical order. -/
def maskPart82 : List (ActiveMask 5) := [48113, 48115, 48116, 48117, 48119, 48124, 48125, 48127]
/-- Part 82 of the canonical pattern counts, in the corresponding mask order. -/
def countPart82 : List Nat := [48, 36, 42, 78, 55, 35, 61, 46]

theorem partCheck82 : maskPart82.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart82 := by
  simp only [maskPart82, countPart82, List.map_cons, List.map_nil, maskCount656, maskCount657,
    maskCount658, maskCount659, maskCount660, maskCount661, maskCount662, maskCount663]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part083 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount664 : (compactKeysOfMask (48560 : ActiveMask 5)
    (compactStabilizer (48560 : ActiveMask 5))).length = 18 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount665 : (compactKeysOfMask (48561 : ActiveMask 5)
    (compactStabilizer (48561 : ActiveMask 5))).length = 39 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount666 : (compactKeysOfMask (48563 : ActiveMask 5)
    (compactStabilizer (48563 : ActiveMask 5))).length = 27 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount667 : (compactKeysOfMask (48564 : ActiveMask 5)
    (compactStabilizer (48564 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount668 : (compactKeysOfMask (48565 : ActiveMask 5)
    (compactStabilizer (48565 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount669 : (compactKeysOfMask (48567 : ActiveMask 5)
    (compactStabilizer (48567 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount670 : (compactKeysOfMask (48572 : ActiveMask 5)
    (compactStabilizer (48572 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount671 : (compactKeysOfMask (48573 : ActiveMask 5)
    (compactStabilizer (48573 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 83 of the active mask enumeration, in canonical order. -/
def maskPart83 : List (ActiveMask 5) := [48560, 48561, 48563, 48564, 48565, 48567, 48572, 48573]
/-- Part 83 of the canonical pattern counts, in the corresponding mask order. -/
def countPart83 : List Nat := [18, 39, 27, 31, 66, 43, 25, 51]

theorem partCheck83 : maskPart83.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart83 := by
  simp only [maskPart83, countPart83, List.map_cons, List.map_nil, maskCount664, maskCount665,
    maskCount666, maskCount667, maskCount668, maskCount669, maskCount670, maskCount671]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part084 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount672 : (compactKeysOfMask (48575 : ActiveMask 5)
    (compactStabilizer (48575 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount673 : (compactKeysOfMask (48624 : ActiveMask 5)
    (compactStabilizer (48624 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount674 : (compactKeysOfMask (48625 : ActiveMask 5)
    (compactStabilizer (48625 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount675 : (compactKeysOfMask (48627 : ActiveMask 5)
    (compactStabilizer (48627 : ActiveMask 5))).length = 33 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount676 : (compactKeysOfMask (48628 : ActiveMask 5)
    (compactStabilizer (48628 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount677 : (compactKeysOfMask (48629 : ActiveMask 5)
    (compactStabilizer (48629 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount678 : (compactKeysOfMask (48631 : ActiveMask 5)
    (compactStabilizer (48631 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount679 : (compactKeysOfMask (48636 : ActiveMask 5)
    (compactStabilizer (48636 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 84 of the active mask enumeration, in canonical order. -/
def maskPart84 : List (ActiveMask 5) := [48575, 48624, 48625, 48627, 48628, 48629, 48631, 48636]
/-- Part 84 of the canonical pattern counts, in the corresponding mask order. -/
def countPart84 : List Nat := [35, 23, 48, 33, 38, 78, 51, 31]

theorem partCheck84 : maskPart84.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart84 := by
  simp only [maskPart84, countPart84, List.map_cons, List.map_nil, maskCount672, maskCount673,
    maskCount674, maskCount675, maskCount676, maskCount677, maskCount678, maskCount679]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part085 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount680 : (compactKeysOfMask (48637 : ActiveMask 5)
    (compactStabilizer (48637 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount681 : (compactKeysOfMask (48639 : ActiveMask 5)
    (compactStabilizer (48639 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount682 : (compactKeysOfMask (48689 : ActiveMask 5)
    (compactStabilizer (48689 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount683 : (compactKeysOfMask (48690 : ActiveMask 5)
    (compactStabilizer (48690 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount684 : (compactKeysOfMask (48691 : ActiveMask 5)
    (compactStabilizer (48691 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount685 : (compactKeysOfMask (48692 : ActiveMask 5)
    (compactStabilizer (48692 : ActiveMask 5))).length = 27 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount686 : (compactKeysOfMask (48693 : ActiveMask 5)
    (compactStabilizer (48693 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount687 : (compactKeysOfMask (48694 : ActiveMask 5)
    (compactStabilizer (48694 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 85 of the active mask enumeration, in canonical order. -/
def maskPart85 : List (ActiveMask 5) := [48637, 48639, 48689, 48690, 48691, 48692, 48693, 48694]
/-- Part 85 of the canonical pattern counts, in the corresponding mask order. -/
def countPart85 : List Nat := [61, 42, 25, 25, 46, 27, 55, 55]

theorem partCheck85 : maskPart85.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart85 := by
  simp only [maskPart85, countPart85, List.map_cons, List.map_nil, maskCount680, maskCount681,
    maskCount682, maskCount683, maskCount684, maskCount685, maskCount686, maskCount687]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part086 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part086 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount688 : (compactKeysOfMask (48695 : ActiveMask 5)
    (compactStabilizer (48695 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount689 : (compactKeysOfMask (48700 : ActiveMask 5)
    (compactStabilizer (48700 : ActiveMask 5))).length = 39 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount690 : (compactKeysOfMask (48701 : ActiveMask 5)
    (compactStabilizer (48701 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount691 : (compactKeysOfMask (48702 : ActiveMask 5)
    (compactStabilizer (48702 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount692 : (compactKeysOfMask (48703 : ActiveMask 5)
    (compactStabilizer (48703 : ActiveMask 5))).length = 58 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount693 : (compactKeysOfMask (48754 : ActiveMask 5)
    (compactStabilizer (48754 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount694 : (compactKeysOfMask (48755 : ActiveMask 5)
    (compactStabilizer (48755 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount695 : (compactKeysOfMask (48756 : ActiveMask 5)
    (compactStabilizer (48756 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 86 of the active mask enumeration, in canonical order. -/
def maskPart86 : List (ActiveMask 5) := [48695, 48700, 48701, 48702, 48703, 48754, 48755, 48756]
/-- Part 86 of the canonical pattern counts, in the corresponding mask order. -/
def countPart86 : List Nat := [66, 39, 48, 48, 58, 28, 35, 55]

theorem partCheck86 : maskPart86.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart86 := by
  simp only [maskPart86, countPart86, List.map_cons, List.map_nil, maskCount688, maskCount689,
    maskCount690, maskCount691, maskCount692, maskCount693, maskCount694, maskCount695]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part087 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount696 : (compactKeysOfMask (48757 : ActiveMask 5)
    (compactStabilizer (48757 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount697 : (compactKeysOfMask (48758 : ActiveMask 5)
    (compactStabilizer (48758 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount698 : (compactKeysOfMask (48759 : ActiveMask 5)
    (compactStabilizer (48759 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount699 : (compactKeysOfMask (48764 : ActiveMask 5)
    (compactStabilizer (48764 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount700 : (compactKeysOfMask (48765 : ActiveMask 5)
    (compactStabilizer (48765 : ActiveMask 5))).length = 58 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount701 : (compactKeysOfMask (48766 : ActiveMask 5)
    (compactStabilizer (48766 : ActiveMask 5))).length = 58 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount702 : (compactKeysOfMask (48767 : ActiveMask 5)
    (compactStabilizer (48767 : ActiveMask 5))).length = 69 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount703 : (compactKeysOfMask (48820 : ActiveMask 5)
    (compactStabilizer (48820 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 87 of the active mask enumeration, in canonical order. -/
def maskPart87 : List (ActiveMask 5) := [48757, 48758, 48759, 48764, 48765, 48766, 48767, 48820]
/-- Part 87 of the canonical pattern counts, in the corresponding mask order. -/
def countPart87 : List Nat := [66, 66, 78, 48, 58, 58, 69, 34]

theorem partCheck87 : maskPart87.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart87 := by
  simp only [maskPart87, countPart87, List.map_cons, List.map_nil, maskCount696, maskCount697,
    maskCount698, maskCount699, maskCount700, maskCount701, maskCount702, maskCount703]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part088 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount704 : (compactKeysOfMask (48821 : ActiveMask 5)
    (compactStabilizer (48821 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount705 : (compactKeysOfMask (48822 : ActiveMask 5)
    (compactStabilizer (48822 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount706 : (compactKeysOfMask (48823 : ActiveMask 5)
    (compactStabilizer (48823 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount707 : (compactKeysOfMask (48824 : ActiveMask 5)
    (compactStabilizer (48824 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount708 : (compactKeysOfMask (48825 : ActiveMask 5)
    (compactStabilizer (48825 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount709 : (compactKeysOfMask (48826 : ActiveMask 5)
    (compactStabilizer (48826 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount710 : (compactKeysOfMask (48827 : ActiveMask 5)
    (compactStabilizer (48827 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount711 : (compactKeysOfMask (48828 : ActiveMask 5)
    (compactStabilizer (48828 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 88 of the active mask enumeration, in canonical order. -/
def maskPart88 : List (ActiveMask 5) := [48821, 48822, 48823, 48824, 48825, 48826, 48827, 48828]
/-- Part 88 of the canonical pattern counts, in the corresponding mask order. -/
def countPart88 : List Nat := [42, 66, 78, 31, 38, 66, 78, 66]

theorem partCheck88 : maskPart88.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart88 := by
  simp only [maskPart88, countPart88, List.map_cons, List.map_nil, maskCount704, maskCount705,
    maskCount706, maskCount707, maskCount708, maskCount709, maskCount710, maskCount711]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part089 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount712 : (compactKeysOfMask (48829 : ActiveMask 5)
    (compactStabilizer (48829 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount713 : (compactKeysOfMask (48830 : ActiveMask 5)
    (compactStabilizer (48830 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount714 : (compactKeysOfMask (48831 : ActiveMask 5)
    (compactStabilizer (48831 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount715 : (compactKeysOfMask (48886 : ActiveMask 5)
    (compactStabilizer (48886 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount716 : (compactKeysOfMask (48887 : ActiveMask 5)
    (compactStabilizer (48887 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount717 : (compactKeysOfMask (48890 : ActiveMask 5)
    (compactStabilizer (48890 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount718 : (compactKeysOfMask (48891 : ActiveMask 5)
    (compactStabilizer (48891 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount719 : (compactKeysOfMask (48892 : ActiveMask 5)
    (compactStabilizer (48892 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 89 of the active mask enumeration, in canonical order. -/
def maskPart89 : List (ActiveMask 5) := [48829, 48830, 48831, 48886, 48887, 48890, 48891, 48892]
/-- Part 89 of the canonical pattern counts, in the corresponding mask order. -/
def countPart89 : List Nat := [78, 78, 91, 46, 55, 43, 51, 78]

theorem partCheck89 : maskPart89.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart89 := by
  simp only [maskPart89, countPart89, List.map_cons, List.map_nil, maskCount712, maskCount713,
    maskCount714, maskCount715, maskCount716, maskCount717, maskCount718, maskCount719]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part090 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part090 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount720 : (compactKeysOfMask (48893 : ActiveMask 5)
    (compactStabilizer (48893 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount721 : (compactKeysOfMask (48894 : ActiveMask 5)
    (compactStabilizer (48894 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount722 : (compactKeysOfMask (48895 : ActiveMask 5)
    (compactStabilizer (48895 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount723 : (compactKeysOfMask (49084 : ActiveMask 5)
    (compactStabilizer (49084 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount724 : (compactKeysOfMask (49085 : ActiveMask 5)
    (compactStabilizer (49085 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount725 : (compactKeysOfMask (49086 : ActiveMask 5)
    (compactStabilizer (49086 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount726 : (compactKeysOfMask (49087 : ActiveMask 5)
    (compactStabilizer (49087 : ActiveMask 5))).length = 72 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount727 : (compactKeysOfMask (49150 : ActiveMask 5)
    (compactStabilizer (49150 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 90 of the active mask enumeration, in canonical order. -/
def maskPart90 : List (ActiveMask 5) := [48893, 48894, 48895, 49084, 49085, 49086, 49087, 49150]
/-- Part 90 of the canonical pattern counts, in the corresponding mask order. -/
def countPart90 : List Nat := [91, 91, 105, 31, 38, 61, 72, 42]

theorem partCheck90 : maskPart90.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart90 := by
  simp only [maskPart90, countPart90, List.map_cons, List.map_nil, maskCount720, maskCount721,
    maskCount722, maskCount723, maskCount724, maskCount725, maskCount726, maskCount727]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part091 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount728 : (compactKeysOfMask (49151 : ActiveMask 5)
    (compactStabilizer (49151 : ActiveMask 5))).length = 50 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount729 : (compactKeysOfMask (58931 : ActiveMask 5)
    (compactStabilizer (58931 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount730 : (compactKeysOfMask (58935 : ActiveMask 5)
    (compactStabilizer (58935 : ActiveMask 5))).length = 15 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount731 : (compactKeysOfMask (58943 : ActiveMask 5)
    (compactStabilizer (58943 : ActiveMask 5))).length = 16 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount732 : (compactKeysOfMask (58995 : ActiveMask 5)
    (compactStabilizer (58995 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount733 : (compactKeysOfMask (58997 : ActiveMask 5)
    (compactStabilizer (58997 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount734 : (compactKeysOfMask (58999 : ActiveMask 5)
    (compactStabilizer (58999 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount735 : (compactKeysOfMask (59004 : ActiveMask 5)
    (compactStabilizer (59004 : ActiveMask 5))).length = 21 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 91 of the active mask enumeration, in canonical order. -/
def maskPart91 : List (ActiveMask 5) := [49151, 58931, 58935, 58943, 58995, 58997, 58999, 59004]
/-- Part 91 of the canonical pattern counts, in the corresponding mask order. -/
def countPart91 : List Nat := [50, 0, 15, 16, 0, 34, 28, 21]

theorem partCheck91 : maskPart91.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart91 := by
  simp only [maskPart91, countPart91, List.map_cons, List.map_nil, maskCount728, maskCount729,
    maskCount730, maskCount731, maskCount732, maskCount733, maskCount734, maskCount735]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part092 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount736 : (compactKeysOfMask (59005 : ActiveMask 5)
    (compactStabilizer (59005 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount737 : (compactKeysOfMask (59007 : ActiveMask 5)
    (compactStabilizer (59007 : ActiveMask 5))).length = 29 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount738 : (compactKeysOfMask (59063 : ActiveMask 5)
    (compactStabilizer (59063 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount739 : (compactKeysOfMask (59065 : ActiveMask 5)
    (compactStabilizer (59065 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount740 : (compactKeysOfMask (59066 : ActiveMask 5)
    (compactStabilizer (59066 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount741 : (compactKeysOfMask (59067 : ActiveMask 5)
    (compactStabilizer (59067 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount742 : (compactKeysOfMask (59069 : ActiveMask 5)
    (compactStabilizer (59069 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount743 : (compactKeysOfMask (59070 : ActiveMask 5)
    (compactStabilizer (59070 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 92 of the active mask enumeration, in canonical order. -/
def maskPart92 : List (ActiveMask 5) := [59005, 59007, 59063, 59065, 59066, 59067, 59069, 59070]
/-- Part 92 of the canonical pattern counts, in the corresponding mask order. -/
def countPart92 : List Nat := [35, 29, 42, 22, 34, 42, 42, 42]

theorem partCheck92 : maskPart92.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart92 := by
  simp only [maskPart92, countPart92, List.map_cons, List.map_nil, maskCount736, maskCount737,
    maskCount738, maskCount739, maskCount740, maskCount741, maskCount742, maskCount743]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part093 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount744 : (compactKeysOfMask (59071 : ActiveMask 5)
    (compactStabilizer (59071 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount745 : (compactKeysOfMask (59126 : ActiveMask 5)
    (compactStabilizer (59126 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount746 : (compactKeysOfMask (59127 : ActiveMask 5)
    (compactStabilizer (59127 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount747 : (compactKeysOfMask (59130 : ActiveMask 5)
    (compactStabilizer (59130 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount748 : (compactKeysOfMask (59131 : ActiveMask 5)
    (compactStabilizer (59131 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount749 : (compactKeysOfMask (59132 : ActiveMask 5)
    (compactStabilizer (59132 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount750 : (compactKeysOfMask (59133 : ActiveMask 5)
    (compactStabilizer (59133 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount751 : (compactKeysOfMask (59134 : ActiveMask 5)
    (compactStabilizer (59134 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 93 of the active mask enumeration, in canonical order. -/
def maskPart93 : List (ActiveMask 5) := [59071, 59126, 59127, 59130, 59131, 59132, 59133, 59134]
/-- Part 93 of the canonical pattern counts, in the corresponding mask order. -/
def countPart93 : List Nat := [51, 25, 31, 25, 31, 42, 51, 51]

theorem partCheck93 : maskPart93.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart93 := by
  simp only [maskPart93, countPart93, List.map_cons, List.map_nil, maskCount744, maskCount745,
    maskCount746, maskCount747, maskCount748, maskCount749, maskCount750, maskCount751]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part094 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part094 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount752 : (compactKeysOfMask (59135 : ActiveMask 5)
    (compactStabilizer (59135 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount753 : (compactKeysOfMask (59324 : ActiveMask 5)
    (compactStabilizer (59324 : ActiveMask 5))).length = 19 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount754 : (compactKeysOfMask (59325 : ActiveMask 5)
    (compactStabilizer (59325 : ActiveMask 5))).length = 24 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount755 : (compactKeysOfMask (59326 : ActiveMask 5)
    (compactStabilizer (59326 : ActiveMask 5))).length = 37 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount756 : (compactKeysOfMask (59327 : ActiveMask 5)
    (compactStabilizer (59327 : ActiveMask 5))).length = 45 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount757 : (compactKeysOfMask (59390 : ActiveMask 5)
    (compactStabilizer (59390 : ActiveMask 5))).length = 27 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount758 : (compactKeysOfMask (59391 : ActiveMask 5)
    (compactStabilizer (59391 : ActiveMask 5))).length = 33 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount759 : (compactKeysOfMask (61111 : ActiveMask 5)
    (compactStabilizer (61111 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 94 of the active mask enumeration, in canonical order. -/
def maskPart94 : List (ActiveMask 5) := [59135, 59324, 59325, 59326, 59327, 59390, 59391, 61111]
/-- Part 94 of the canonical pattern counts, in the corresponding mask order. -/
def countPart94 : List Nat := [61, 19, 24, 37, 45, 27, 33, 31]

theorem partCheck94 : maskPart94.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart94 := by
  simp only [maskPart94, countPart94, List.map_cons, List.map_nil, maskCount752, maskCount753,
    maskCount754, maskCount755, maskCount756, maskCount757, maskCount758, maskCount759]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part095 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount760 : (compactKeysOfMask (61112 : ActiveMask 5)
    (compactStabilizer (61112 : ActiveMask 5))).length = 13 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount761 : (compactKeysOfMask (61113 : ActiveMask 5)
    (compactStabilizer (61113 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount762 : (compactKeysOfMask (61115 : ActiveMask 5)
    (compactStabilizer (61115 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount763 : (compactKeysOfMask (61116 : ActiveMask 5)
    (compactStabilizer (61116 : ActiveMask 5))).length = 17 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount764 : (compactKeysOfMask (61117 : ActiveMask 5)
    (compactStabilizer (61117 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount765 : (compactKeysOfMask (61119 : ActiveMask 5)
    (compactStabilizer (61119 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount766 : (compactKeysOfMask (61175 : ActiveMask 5)
    (compactStabilizer (61175 : ActiveMask 5))).length = 18 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount767 : (compactKeysOfMask (61176 : ActiveMask 5)
    (compactStabilizer (61176 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 95 of the active mask enumeration, in canonical order. -/
def maskPart95 : List (ActiveMask 5) := [61112, 61113, 61115, 61116, 61117, 61119, 61175, 61176]
/-- Part 95 of the canonical pattern counts, in the corresponding mask order. -/
def countPart95 : List Nat := [13, 42, 31, 17, 51, 38, 18, 28]

theorem partCheck95 : maskPart95.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart95 := by
  simp only [maskPart95, countPart95, List.map_cons, List.map_nil, maskCount760, maskCount761,
    maskCount762, maskCount763, maskCount764, maskCount765, maskCount766, maskCount767]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part096 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount768 : (compactKeysOfMask (61177 : ActiveMask 5)
    (compactStabilizer (61177 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount769 : (compactKeysOfMask (61179 : ActiveMask 5)
    (compactStabilizer (61179 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount770 : (compactKeysOfMask (61180 : ActiveMask 5)
    (compactStabilizer (61180 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount771 : (compactKeysOfMask (61181 : ActiveMask 5)
    (compactStabilizer (61181 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount772 : (compactKeysOfMask (61183 : ActiveMask 5)
    (compactStabilizer (61183 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount773 : (compactKeysOfMask (61244 : ActiveMask 5)
    (compactStabilizer (61244 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount774 : (compactKeysOfMask (61245 : ActiveMask 5)
    (compactStabilizer (61245 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount775 : (compactKeysOfMask (61247 : ActiveMask 5)
    (compactStabilizer (61247 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 96 of the active mask enumeration, in canonical order. -/
def maskPart96 : List (ActiveMask 5) := [61177, 61179, 61180, 61181, 61183, 61244, 61245, 61247]
/-- Part 96 of the canonical pattern counts, in the corresponding mask order. -/
def countPart96 : List Nat := [51, 38, 35, 61, 46, 25, 51, 35]

theorem partCheck96 : maskPart96.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart96 := by
  simp only [maskPart96, countPart96, List.map_cons, List.map_nil, maskCount768, maskCount769,
    maskCount770, maskCount771, maskCount772, maskCount773, maskCount774, maskCount775]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part097 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount776 : (compactKeysOfMask (61308 : ActiveMask 5)
    (compactStabilizer (61308 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount777 : (compactKeysOfMask (61309 : ActiveMask 5)
    (compactStabilizer (61309 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount778 : (compactKeysOfMask (61311 : ActiveMask 5)
    (compactStabilizer (61311 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount779 : (compactKeysOfMask (61372 : ActiveMask 5)
    (compactStabilizer (61372 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount780 : (compactKeysOfMask (61373 : ActiveMask 5)
    (compactStabilizer (61373 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount781 : (compactKeysOfMask (61374 : ActiveMask 5)
    (compactStabilizer (61374 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount782 : (compactKeysOfMask (61375 : ActiveMask 5)
    (compactStabilizer (61375 : ActiveMask 5))).length = 72 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount783 : (compactKeysOfMask (61438 : ActiveMask 5)
    (compactStabilizer (61438 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 97 of the active mask enumeration, in canonical order. -/
def maskPart97 : List (ActiveMask 5) := [61308, 61309, 61311, 61372, 61373, 61374, 61375, 61438]
/-- Part 97 of the canonical pattern counts, in the corresponding mask order. -/
def countPart97 : List Nat := [31, 61, 42, 31, 38, 61, 72, 42]

theorem partCheck97 : maskPart97.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart97 := by
  simp only [maskPart97, countPart97, List.map_cons, List.map_nil, maskCount776, maskCount777,
    maskCount778, maskCount779, maskCount780, maskCount781, maskCount782, maskCount783]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part098 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part098 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount784 : (compactKeysOfMask (61439 : ActiveMask 5)
    (compactStabilizer (61439 : ActiveMask 5))).length = 50 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount785 : (compactKeysOfMask (65468 : ActiveMask 5)
    (compactStabilizer (65468 : ActiveMask 5))).length = 13 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount786 : (compactKeysOfMask (65469 : ActiveMask 5)
    (compactStabilizer (65469 : ActiveMask 5))).length = 32 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount787 : (compactKeysOfMask (65471 : ActiveMask 5)
    (compactStabilizer (65471 : ActiveMask 5))).length = 35 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount788 : (compactKeysOfMask (65535 : ActiveMask 5)
    (compactStabilizer (65535 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount789 : (compactKeysOfMask (111582 : ActiveMask 5)
    (compactStabilizer (111582 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount790 : (compactKeysOfMask (111583 : ActiveMask 5)
    (compactStabilizer (111583 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount791 : (compactKeysOfMask (111594 : ActiveMask 5)
    (compactStabilizer (111594 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 98 of the active mask enumeration, in canonical order. -/
def maskPart98 : List (ActiveMask 5) := [61439, 65468, 65469, 65471, 65535, 111582, 111583, 111594]
/-- Part 98 of the canonical pattern counts, in the corresponding mask order. -/
def countPart98 : List Nat := [50, 13, 32, 35, 20, 0, 0, 38]

theorem partCheck98 : maskPart98.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart98 := by
  simp only [maskPart98, countPart98, List.map_cons, List.map_nil, maskCount784, maskCount785,
    maskCount786, maskCount787, maskCount788, maskCount789, maskCount790, maskCount791]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part099 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount792 : (compactKeysOfMask (111595 : ActiveMask 5)
    (compactStabilizer (111595 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount793 : (compactKeysOfMask (111598 : ActiveMask 5)
    (compactStabilizer (111598 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount794 : (compactKeysOfMask (111599 : ActiveMask 5)
    (compactStabilizer (111599 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount795 : (compactKeysOfMask (111614 : ActiveMask 5)
    (compactStabilizer (111614 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount796 : (compactKeysOfMask (111615 : ActiveMask 5)
    (compactStabilizer (111615 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount797 : (compactKeysOfMask (111979 : ActiveMask 5)
    (compactStabilizer (111979 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount798 : (compactKeysOfMask (111980 : ActiveMask 5)
    (compactStabilizer (111980 : ActiveMask 5))).length = 18 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount799 : (compactKeysOfMask (111981 : ActiveMask 5)
    (compactStabilizer (111981 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 99 of the active mask enumeration, in canonical order. -/
def maskPart99 : List (ActiveMask 5) := [111595, 111598, 111599, 111614, 111615, 111979, 111980,
    111981]
/-- Part 99 of the canonical pattern counts, in the corresponding mask order. -/
def countPart99 : List Nat := [46, 46, 55, 20, 25, 28, 18, 36]

theorem partCheck99 : maskPart99.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart99 := by
  simp only [maskPart99, countPart99, List.map_cons, List.map_nil, maskCount792, maskCount793,
    maskCount794, maskCount795, maskCount796, maskCount797, maskCount798, maskCount799]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part100 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount800 : (compactKeysOfMask (111982 : ActiveMask 5)
    (compactStabilizer (111982 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount801 : (compactKeysOfMask (111983 : ActiveMask 5)
    (compactStabilizer (111983 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount802 : (compactKeysOfMask (111988 : ActiveMask 5)
    (compactStabilizer (111988 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount803 : (compactKeysOfMask (111989 : ActiveMask 5)
    (compactStabilizer (111989 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount804 : (compactKeysOfMask (111990 : ActiveMask 5)
    (compactStabilizer (111990 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount805 : (compactKeysOfMask (111991 : ActiveMask 5)
    (compactStabilizer (111991 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount806 : (compactKeysOfMask (111998 : ActiveMask 5)
    (compactStabilizer (111998 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount807 : (compactKeysOfMask (111999 : ActiveMask 5)
    (compactStabilizer (111999 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 100 of the active mask enumeration, in canonical order. -/
def maskPart100 : List (ActiveMask 5) := [111982, 111983, 111988, 111989, 111990, 111991,
    111998, 111999]
/-- Part 100 of the canonical pattern counts, in the corresponding mask order. -/
def countPart100 : List Nat := [36, 78, 20, 25, 66, 78, 46, 55]

theorem partCheck100 : maskPart100.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart100 := by
  simp only [maskPart100, countPart100, List.map_cons, List.map_nil, maskCount800, maskCount801,
    maskCount802, maskCount803, maskCount804, maskCount805, maskCount806, maskCount807]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part101 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount808 : (compactKeysOfMask (112110 : ActiveMask 5)
    (compactStabilizer (112110 : ActiveMask 5))).length = 16 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount809 : (compactKeysOfMask (112111 : ActiveMask 5)
    (compactStabilizer (112111 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount810 : (compactKeysOfMask (112118 : ActiveMask 5)
    (compactStabilizer (112118 : ActiveMask 5))).length = 26 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount811 : (compactKeysOfMask (112119 : ActiveMask 5)
    (compactStabilizer (112119 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount812 : (compactKeysOfMask (112122 : ActiveMask 5)
    (compactStabilizer (112122 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount813 : (compactKeysOfMask (112123 : ActiveMask 5)
    (compactStabilizer (112123 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount814 : (compactKeysOfMask (112126 : ActiveMask 5)
    (compactStabilizer (112126 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount815 : (compactKeysOfMask (112127 : ActiveMask 5)
    (compactStabilizer (112127 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 101 of the active mask enumeration, in canonical order. -/
def maskPart101 : List (ActiveMask 5) := [112110, 112111, 112118, 112119, 112122, 112123,
    112126, 112127]
/-- Part 101 of the canonical pattern counts, in the corresponding mask order. -/
def countPart101 : List Nat := [16, 34, 26, 31, 43, 51, 55, 65]

theorem partCheck101 : maskPart101.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart101 := by
  simp only [maskPart101, countPart101, List.map_cons, List.map_nil, maskCount808, maskCount809,
    maskCount810, maskCount811, maskCount812, maskCount813, maskCount814, maskCount815]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part102 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part102 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount816 : (compactKeysOfMask (112638 : ActiveMask 5)
    (compactStabilizer (112638 : ActiveMask 5))).length = 16 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount817 : (compactKeysOfMask (112639 : ActiveMask 5)
    (compactStabilizer (112639 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount818 : (compactKeysOfMask (113631 : ActiveMask 5)
    (compactStabilizer (113631 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount819 : (compactKeysOfMask (113640 : ActiveMask 5)
    (compactStabilizer (113640 : ActiveMask 5))).length = 21 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount820 : (compactKeysOfMask (113641 : ActiveMask 5)
    (compactStabilizer (113641 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount821 : (compactKeysOfMask (113643 : ActiveMask 5)
    (compactStabilizer (113643 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount822 : (compactKeysOfMask (113647 : ActiveMask 5)
    (compactStabilizer (113647 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount823 : (compactKeysOfMask (113656 : ActiveMask 5)
    (compactStabilizer (113656 : ActiveMask 5))).length = 17 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 102 of the active mask enumeration, in canonical order. -/
def maskPart102 : List (ActiveMask 5) := [112638, 112639, 113631, 113640, 113641, 113643,
    113647, 113656]
/-- Part 102 of the canonical pattern counts, in the corresponding mask order. -/
def countPart102 : List Nat := [16, 20, 0, 21, 51, 55, 31, 17]

theorem partCheck102 : maskPart102.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart102 := by
  simp only [maskPart102, countPart102, List.map_cons, List.map_nil, maskCount816, maskCount817,
    maskCount818, maskCount819, maskCount820, maskCount821, maskCount822, maskCount823]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part103 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount824 : (compactKeysOfMask (113657 : ActiveMask 5)
    (compactStabilizer (113657 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount825 : (compactKeysOfMask (113659 : ActiveMask 5)
    (compactStabilizer (113659 : ActiveMask 5))).length = 41 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount826 : (compactKeysOfMask (113663 : ActiveMask 5)
    (compactStabilizer (113663 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount827 : (compactKeysOfMask (113961 : ActiveMask 5)
    (compactStabilizer (113961 : ActiveMask 5))).length = 15 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount828 : (compactKeysOfMask (113963 : ActiveMask 5)
    (compactStabilizer (113963 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount829 : (compactKeysOfMask (113967 : ActiveMask 5)
    (compactStabilizer (113967 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount830 : (compactKeysOfMask (113969 : ActiveMask 5)
    (compactStabilizer (113969 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount831 : (compactKeysOfMask (113970 : ActiveMask 5)
    (compactStabilizer (113970 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 103 of the active mask enumeration, in canonical order. -/
def maskPart103 : List (ActiveMask 5) := [113657, 113659, 113663, 113961, 113963, 113967,
    113969, 113970]
/-- Part 103 of the canonical pattern counts, in the corresponding mask order. -/
def countPart103 : List Nat := [38, 41, 25, 15, 36, 51, 23, 31]

theorem partCheck103 : maskPart103.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart103 := by
  simp only [maskPart103, countPart103, List.map_cons, List.map_nil, maskCount824, maskCount825,
    maskCount826, maskCount827, maskCount828, maskCount829, maskCount830, maskCount831]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part104 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount832 : (compactKeysOfMask (113971 : ActiveMask 5)
    (compactStabilizer (113971 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount833 : (compactKeysOfMask (113974 : ActiveMask 5)
    (compactStabilizer (113974 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount834 : (compactKeysOfMask (113975 : ActiveMask 5)
    (compactStabilizer (113975 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount835 : (compactKeysOfMask (113977 : ActiveMask 5)
    (compactStabilizer (113977 : ActiveMask 5))).length = 48 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount836 : (compactKeysOfMask (113978 : ActiveMask 5)
    (compactStabilizer (113978 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount837 : (compactKeysOfMask (113979 : ActiveMask 5)
    (compactStabilizer (113979 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount838 : (compactKeysOfMask (113982 : ActiveMask 5)
    (compactStabilizer (113982 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount839 : (compactKeysOfMask (113983 : ActiveMask 5)
    (compactStabilizer (113983 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 104 of the active mask enumeration, in canonical order. -/
def maskPart104 : List (ActiveMask 5) := [113971, 113974, 113975, 113977, 113978, 113979,
    113982, 113983]
/-- Part 104 of the canonical pattern counts, in the corresponding mask order. -/
def countPart104 : List Nat := [66, 42, 51, 48, 38, 78, 51, 61]

theorem partCheck104 : maskPart104.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart104 := by
  simp only [maskPart104, countPart104, List.map_cons, List.map_nil, maskCount832, maskCount833,
    maskCount834, maskCount835, maskCount836, maskCount837, maskCount838, maskCount839]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part105 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount840 : (compactKeysOfMask (114029 : ActiveMask 5)
    (compactStabilizer (114029 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount841 : (compactKeysOfMask (114031 : ActiveMask 5)
    (compactStabilizer (114031 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount842 : (compactKeysOfMask (114034 : ActiveMask 5)
    (compactStabilizer (114034 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount843 : (compactKeysOfMask (114035 : ActiveMask 5)
    (compactStabilizer (114035 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount844 : (compactKeysOfMask (114036 : ActiveMask 5)
    (compactStabilizer (114036 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount845 : (compactKeysOfMask (114037 : ActiveMask 5)
    (compactStabilizer (114037 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount846 : (compactKeysOfMask (114038 : ActiveMask 5)
    (compactStabilizer (114038 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount847 : (compactKeysOfMask (114039 : ActiveMask 5)
    (compactStabilizer (114039 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 105 of the active mask enumeration, in canonical order. -/
def maskPart105 : List (ActiveMask 5) := [114029, 114031, 114034, 114035, 114036, 114037,
    114038, 114039]
/-- Part 105 of the canonical pattern counts, in the corresponding mask order. -/
def countPart105 : List Nat := [25, 49, 36, 43, 36, 43, 78, 91]

theorem partCheck105 : maskPart105.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart105 := by
  simp only [maskPart105, countPart105, List.map_cons, List.map_nil, maskCount840, maskCount841,
    maskCount842, maskCount843, maskCount844, maskCount845, maskCount846, maskCount847]

end EN.Certificate.ReplayCompact.Counts7
end
end
