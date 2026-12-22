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

/- EN.Certificate.ReplayCompact.Counts7Part106 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part106 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount848 : (compactKeysOfMask (114040 : ActiveMask 5)
    (compactStabilizer (114040 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount849 : (compactKeysOfMask (114041 : ActiveMask 5)
    (compactStabilizer (114041 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount850 : (compactKeysOfMask (114042 : ActiveMask 5)
    (compactStabilizer (114042 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount851 : (compactKeysOfMask (114043 : ActiveMask 5)
    (compactStabilizer (114043 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount852 : (compactKeysOfMask (114044 : ActiveMask 5)
    (compactStabilizer (114044 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount853 : (compactKeysOfMask (114045 : ActiveMask 5)
    (compactStabilizer (114045 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount854 : (compactKeysOfMask (114046 : ActiveMask 5)
    (compactStabilizer (114046 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount855 : (compactKeysOfMask (114047 : ActiveMask 5)
    (compactStabilizer (114047 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 106 of the active mask enumeration, in canonical order. -/
def maskPart106 : List (ActiveMask 5) := [114040, 114041, 114042, 114043, 114044, 114045,
    114046, 114047]
/-- Part 106 of the canonical pattern counts, in the corresponding mask order. -/
def countPart106 : List Nat := [66, 78, 78, 91, 78, 91, 91, 105]

theorem partCheck106 : maskPart106.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart106 := by
  simp only [maskPart106, countPart106, List.map_cons, List.map_nil, maskCount848, maskCount849,
    maskCount850, maskCount851, maskCount852, maskCount853, maskCount854, maskCount855]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part107 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount856 : (compactKeysOfMask (114159 : ActiveMask 5)
    (compactStabilizer (114159 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount857 : (compactKeysOfMask (114166 : ActiveMask 5)
    (compactStabilizer (114166 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount858 : (compactKeysOfMask (114167 : ActiveMask 5)
    (compactStabilizer (114167 : ActiveMask 5))).length = 37 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount859 : (compactKeysOfMask (114168 : ActiveMask 5)
    (compactStabilizer (114168 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount860 : (compactKeysOfMask (114169 : ActiveMask 5)
    (compactStabilizer (114169 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount861 : (compactKeysOfMask (114170 : ActiveMask 5)
    (compactStabilizer (114170 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount862 : (compactKeysOfMask (114171 : ActiveMask 5)
    (compactStabilizer (114171 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount863 : (compactKeysOfMask (114174 : ActiveMask 5)
    (compactStabilizer (114174 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 107 of the active mask enumeration, in canonical order. -/
def maskPart107 : List (ActiveMask 5) := [114159, 114166, 114167, 114168, 114169, 114170,
    114171, 114174]
/-- Part 107 of the canonical pattern counts, in the corresponding mask order. -/
def countPart107 : List Nat := [23, 31, 37, 51, 61, 91, 105, 65]

theorem partCheck107 : maskPart107.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart107 := by
  simp only [maskPart107, countPart107, List.map_cons, List.map_nil, maskCount856, maskCount857,
    maskCount858, maskCount859, maskCount860, maskCount861, maskCount862, maskCount863]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part108 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount864 : (compactKeysOfMask (114175 : ActiveMask 5)
    (compactStabilizer (114175 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount865 : (compactKeysOfMask (114489 : ActiveMask 5)
    (compactStabilizer (114489 : ActiveMask 5))).length = 24 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount866 : (compactKeysOfMask (114490 : ActiveMask 5)
    (compactStabilizer (114490 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount867 : (compactKeysOfMask (114491 : ActiveMask 5)
    (compactStabilizer (114491 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount868 : (compactKeysOfMask (114494 : ActiveMask 5)
    (compactStabilizer (114494 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount869 : (compactKeysOfMask (114495 : ActiveMask 5)
    (compactStabilizer (114495 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount870 : (compactKeysOfMask (114554 : ActiveMask 5)
    (compactStabilizer (114554 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount871 : (compactKeysOfMask (114555 : ActiveMask 5)
    (compactStabilizer (114555 : ActiveMask 5))).length = 41 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 108 of the active mask enumeration, in canonical order. -/
def maskPart108 : List (ActiveMask 5) := [114175, 114489, 114490, 114491, 114494, 114495,
    114554, 114555]
/-- Part 108 of the canonical pattern counts, in the corresponding mask order. -/
def countPart108 : List Nat := [76, 24, 46, 55, 38, 46, 34, 41]

theorem partCheck108 : maskPart108.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart108 := by
  simp only [maskPart108, countPart108, List.map_cons, List.map_nil, maskCount864, maskCount865,
    maskCount866, maskCount867, maskCount868, maskCount869, maskCount870, maskCount871]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part109 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount872 : (compactKeysOfMask (114556 : ActiveMask 5)
    (compactStabilizer (114556 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount873 : (compactKeysOfMask (114557 : ActiveMask 5)
    (compactStabilizer (114557 : ActiveMask 5))).length = 37 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount874 : (compactKeysOfMask (114558 : ActiveMask 5)
    (compactStabilizer (114558 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount875 : (compactKeysOfMask (114559 : ActiveMask 5)
    (compactStabilizer (114559 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount876 : (compactKeysOfMask (114686 : ActiveMask 5)
    (compactStabilizer (114686 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount877 : (compactKeysOfMask (114687 : ActiveMask 5)
    (compactStabilizer (114687 : ActiveMask 5))).length = 36 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount878 : (compactKeysOfMask (120383 : ActiveMask 5)
    (compactStabilizer (120383 : ActiveMask 5))).length = 11 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount879 : (compactKeysOfMask (120443 : ActiveMask 5)
    (compactStabilizer (120443 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 109 of the active mask enumeration, in canonical order. -/
def maskPart109 : List (ActiveMask 5) := [114556, 114557, 114558, 114559, 114686, 114687,
    120383, 120443]
/-- Part 109 of the canonical pattern counts, in the corresponding mask order. -/
def countPart109 : List Nat := [31, 37, 65, 76, 30, 36, 11, 43]

theorem partCheck109 : maskPart109.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart109 := by
  simp only [maskPart109, countPart109, List.map_cons, List.map_nil, maskCount872, maskCount873,
    maskCount874, maskCount875, maskCount876, maskCount877, maskCount878, maskCount879]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part110 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part110 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount880 : (compactKeysOfMask (120444 : ActiveMask 5)
    (compactStabilizer (120444 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount881 : (compactKeysOfMask (120445 : ActiveMask 5)
    (compactStabilizer (120445 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount882 : (compactKeysOfMask (120447 : ActiveMask 5)
    (compactStabilizer (120447 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount883 : (compactKeysOfMask (120568 : ActiveMask 5)
    (compactStabilizer (120568 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount884 : (compactKeysOfMask (120569 : ActiveMask 5)
    (compactStabilizer (120569 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount885 : (compactKeysOfMask (120570 : ActiveMask 5)
    (compactStabilizer (120570 : ActiveMask 5))).length = 78 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount886 : (compactKeysOfMask (120571 : ActiveMask 5)
    (compactStabilizer (120571 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount887 : (compactKeysOfMask (120574 : ActiveMask 5)
    (compactStabilizer (120574 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 110 of the active mask enumeration, in canonical order. -/
def maskPart110 : List (ActiveMask 5) := [120444, 120445, 120447, 120568, 120569, 120570,
    120571, 120574]
/-- Part 110 of the canonical pattern counts, in the corresponding mask order. -/
def countPart110 : List Nat := [38, 78, 51, 22, 43, 78, 91, 49]

theorem partCheck110 : maskPart110.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart110 := by
  simp only [maskPart110, countPart110, List.map_cons, List.map_nil, maskCount880, maskCount881,
    maskCount882, maskCount883, maskCount884, maskCount885, maskCount886, maskCount887]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part111 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount888 : (compactKeysOfMask (120575 : ActiveMask 5)
    (compactStabilizer (120575 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount889 : (compactKeysOfMask (120639 : ActiveMask 5)
    (compactStabilizer (120639 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount890 : (compactKeysOfMask (120699 : ActiveMask 5)
    (compactStabilizer (120699 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount891 : (compactKeysOfMask (120700 : ActiveMask 5)
    (compactStabilizer (120700 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount892 : (compactKeysOfMask (120701 : ActiveMask 5)
    (compactStabilizer (120701 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount893 : (compactKeysOfMask (120702 : ActiveMask 5)
    (compactStabilizer (120702 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount894 : (compactKeysOfMask (120703 : ActiveMask 5)
    (compactStabilizer (120703 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount895 : (compactKeysOfMask (120830 : ActiveMask 5)
    (compactStabilizer (120830 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 111 of the active mask enumeration, in canonical order. -/
def maskPart111 : List (ActiveMask 5) := [120575, 120639, 120699, 120700, 120701, 120702,
    120703, 120830]
/-- Part 111 of the canonical pattern counts, in the corresponding mask order. -/
def countPart111 : List Nat := [57, 30, 55, 42, 49, 91, 105, 34]

theorem partCheck111 : maskPart111.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart111 := by
  simp only [maskPart111, countPart111, List.map_cons, List.map_nil, maskCount888, maskCount889,
    maskCount890, maskCount891, maskCount892, maskCount893, maskCount894, maskCount895]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part112 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount896 : (compactKeysOfMask (120831 : ActiveMask 5)
    (compactStabilizer (120831 : ActiveMask 5))).length = 40 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount897 : (compactKeysOfMask (122616 : ActiveMask 5)
    (compactStabilizer (122616 : ActiveMask 5))).length = 17 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount898 : (compactKeysOfMask (122617 : ActiveMask 5)
    (compactStabilizer (122617 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount899 : (compactKeysOfMask (122619 : ActiveMask 5)
    (compactStabilizer (122619 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount900 : (compactKeysOfMask (122623 : ActiveMask 5)
    (compactStabilizer (122623 : ActiveMask 5))).length = 26 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount901 : (compactKeysOfMask (122681 : ActiveMask 5)
    (compactStabilizer (122681 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount902 : (compactKeysOfMask (122682 : ActiveMask 5)
    (compactStabilizer (122682 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount903 : (compactKeysOfMask (122683 : ActiveMask 5)
    (compactStabilizer (122683 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 112 of the active mask enumeration, in canonical order. -/
def maskPart112 : List (ActiveMask 5) := [120831, 122616, 122617, 122619, 122623, 122681,
    122682, 122683]
/-- Part 112 of the canonical pattern counts, in the corresponding mask order. -/
def countPart112 : List Nat := [40, 17, 51, 57, 26, 31, 43, 91]

theorem partCheck112 : maskPart112.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart112 := by
  simp only [maskPart112, countPart112, List.map_cons, List.map_nil, maskCount896, maskCount897,
    maskCount898, maskCount899, maskCount900, maskCount901, maskCount902, maskCount903]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part113 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount904 : (compactKeysOfMask (122686 : ActiveMask 5)
    (compactStabilizer (122686 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount905 : (compactKeysOfMask (122687 : ActiveMask 5)
    (compactStabilizer (122687 : ActiveMask 5))).length = 60 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount906 : (compactKeysOfMask (122746 : ActiveMask 5)
    (compactStabilizer (122746 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount907 : (compactKeysOfMask (122747 : ActiveMask 5)
    (compactStabilizer (122747 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount908 : (compactKeysOfMask (122748 : ActiveMask 5)
    (compactStabilizer (122748 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount909 : (compactKeysOfMask (122749 : ActiveMask 5)
    (compactStabilizer (122749 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount910 : (compactKeysOfMask (122750 : ActiveMask 5)
    (compactStabilizer (122750 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount911 : (compactKeysOfMask (122751 : ActiveMask 5)
    (compactStabilizer (122751 : ActiveMask 5))).length = 120 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 113 of the active mask enumeration, in canonical order. -/
def maskPart113 : List (ActiveMask 5) := [122686, 122687, 122746, 122747, 122748, 122749,
    122750, 122751]
/-- Part 113 of the canonical pattern counts, in the corresponding mask order. -/
def countPart113 : List Nat := [51, 60, 55, 65, 49, 57, 105, 120]

theorem partCheck113 : maskPart113.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart113 := by
  simp only [maskPart113, countPart113, List.map_cons, List.map_nil, maskCount904, maskCount905,
    maskCount906, maskCount907, maskCount908, maskCount909, maskCount910, maskCount911]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part114 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part114 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount912 : (compactKeysOfMask (122878 : ActiveMask 5)
    (compactStabilizer (122878 : ActiveMask 5))).length = 40 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount913 : (compactKeysOfMask (122879 : ActiveMask 5)
    (compactStabilizer (122879 : ActiveMask 5))).length = 47 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount914 : (compactKeysOfMask (128831 : ActiveMask 5)
    (compactStabilizer (128831 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount915 : (compactKeysOfMask (128891 : ActiveMask 5)
    (compactStabilizer (128891 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount916 : (compactKeysOfMask (128892 : ActiveMask 5)
    (compactStabilizer (128892 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount917 : (compactKeysOfMask (128893 : ActiveMask 5)
    (compactStabilizer (128893 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount918 : (compactKeysOfMask (128895 : ActiveMask 5)
    (compactStabilizer (128895 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount919 : (compactKeysOfMask (128956 : ActiveMask 5)
    (compactStabilizer (128956 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 114 of the active mask enumeration, in canonical order. -/
def maskPart114 : List (ActiveMask 5) := [122878, 122879, 128831, 128891, 128892, 128893,
    128895, 128956]
/-- Part 114 of the canonical pattern counts, in the corresponding mask order. -/
def countPart114 : List Nat := [40, 47, 23, 20, 38, 65, 49, 20]

theorem partCheck114 : maskPart114.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart114 := by
  simp only [maskPart114, countPart114, List.map_cons, List.map_nil, maskCount912, maskCount913,
    maskCount914, maskCount915, maskCount916, maskCount917, maskCount918, maskCount919]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part115 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount920 : (compactKeysOfMask (128957 : ActiveMask 5)
    (compactStabilizer (128957 : ActiveMask 5))).length = 41 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount921 : (compactKeysOfMask (128958 : ActiveMask 5)
    (compactStabilizer (128958 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount922 : (compactKeysOfMask (128959 : ActiveMask 5)
    (compactStabilizer (128959 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount923 : (compactKeysOfMask (129022 : ActiveMask 5)
    (compactStabilizer (129022 : ActiveMask 5))).length = 45 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount924 : (compactKeysOfMask (129023 : ActiveMask 5)
    (compactStabilizer (129023 : ActiveMask 5))).length = 53 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount925 : (compactKeysOfMask (131004 : ActiveMask 5)
    (compactStabilizer (131004 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount926 : (compactKeysOfMask (131005 : ActiveMask 5)
    (compactStabilizer (131005 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount927 : (compactKeysOfMask (131007 : ActiveMask 5)
    (compactStabilizer (131007 : ActiveMask 5))).length = 53 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 115 of the active mask enumeration, in canonical order. -/
def maskPart115 : List (ActiveMask 5) := [128957, 128958, 128959, 129022, 129023, 131004,
    131005, 131007]
/-- Part 115 of the canonical pattern counts, in the corresponding mask order. -/
def countPart115 : List Nat := [41, 65, 76, 45, 53, 20, 49, 53]

theorem partCheck115 : maskPart115.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart115 := by
  simp only [maskPart115, countPart115, List.map_cons, List.map_nil, maskCount920, maskCount921,
    maskCount922, maskCount923, maskCount924, maskCount925, maskCount926, maskCount927]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part116 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount928 : (compactKeysOfMask (131071 : ActiveMask 5)
    (compactStabilizer (131071 : ActiveMask 5))).length = 29 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount929 : (compactKeysOfMask (259903 : ActiveMask 5)
    (compactStabilizer (259903 : ActiveMask 5))).length = 8 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount930 : (compactKeysOfMask (259963 : ActiveMask 5)
    (compactStabilizer (259963 : ActiveMask 5))).length = 13 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount931 : (compactKeysOfMask (259964 : ActiveMask 5)
    (compactStabilizer (259964 : ActiveMask 5))).length = 10 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount932 : (compactKeysOfMask (259965 : ActiveMask 5)
    (compactStabilizer (259965 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount933 : (compactKeysOfMask (259967 : ActiveMask 5)
    (compactStabilizer (259967 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount934 : (compactKeysOfMask (260094 : ActiveMask 5)
    (compactStabilizer (260094 : ActiveMask 5))).length = 11 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount935 : (compactKeysOfMask (260095 : ActiveMask 5)
    (compactStabilizer (260095 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 116 of the active mask enumeration, in canonical order. -/
def maskPart116 : List (ActiveMask 5) := [131071, 259903, 259963, 259964, 259965, 259967,
    260094, 260095]
/-- Part 116 of the canonical pattern counts, in the corresponding mask order. -/
def countPart116 : List Nat := [29, 8, 13, 10, 22, 31, 11, 22]

theorem partCheck116 : maskPart116.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart116 := by
  simp only [maskPart116, countPart116, List.map_cons, List.map_nil, maskCount928, maskCount929,
    maskCount930, maskCount931, maskCount932, maskCount933, maskCount934, maskCount935]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part117 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount936 : (compactKeysOfMask (262143 : ActiveMask 5)
    (compactStabilizer (262143 : ActiveMask 5))).length = 9 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount937 : (compactKeysOfMask (375775 : ActiveMask 5)
    (compactStabilizer (375775 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount938 : (compactKeysOfMask (375776 : ActiveMask 5)
    (compactStabilizer (375776 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount939 : (compactKeysOfMask (375777 : ActiveMask 5)
    (compactStabilizer (375777 : ActiveMask 5))).length = 14 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount940 : (compactKeysOfMask (375779 : ActiveMask 5)
    (compactStabilizer (375779 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount941 : (compactKeysOfMask (375783 : ActiveMask 5)
    (compactStabilizer (375783 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount942 : (compactKeysOfMask (375791 : ActiveMask 5)
    (compactStabilizer (375791 : ActiveMask 5))).length = 17 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount943 : (compactKeysOfMask (375807 : ActiveMask 5)
    (compactStabilizer (375807 : ActiveMask 5))).length = 10 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 117 of the active mask enumeration, in canonical order. -/
def maskPart117 : List (ActiveMask 5) := [262143, 375775, 375776, 375777, 375779, 375783,
    375791, 375807]
/-- Part 117 of the canonical pattern counts, in the corresponding mask order. -/
def countPart117 : List Nat := [9, 0, 0, 14, 22, 23, 17, 10]

theorem partCheck117 : maskPart117.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart117 := by
  simp only [maskPart117, countPart117, List.map_cons, List.map_nil, maskCount936, maskCount937,
    maskCount938, maskCount939, maskCount940, maskCount941, maskCount942, maskCount943]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part118 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part118 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount944 : (compactKeysOfMask (375841 : ActiveMask 5)
    (compactStabilizer (375841 : ActiveMask 5))).length = 0 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount945 : (compactKeysOfMask (375843 : ActiveMask 5)
    (compactStabilizer (375843 : ActiveMask 5))).length = 19 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount946 : (compactKeysOfMask (375847 : ActiveMask 5)
    (compactStabilizer (375847 : ActiveMask 5))).length = 27 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount947 : (compactKeysOfMask (375855 : ActiveMask 5)
    (compactStabilizer (375855 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount948 : (compactKeysOfMask (375871 : ActiveMask 5)
    (compactStabilizer (375871 : ActiveMask 5))).length = 15 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount949 : (compactKeysOfMask (375907 : ActiveMask 5)
    (compactStabilizer (375907 : ActiveMask 5))).length = 21 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount950 : (compactKeysOfMask (375909 : ActiveMask 5)
    (compactStabilizer (375909 : ActiveMask 5))).length = 29 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount951 : (compactKeysOfMask (375911 : ActiveMask 5)
    (compactStabilizer (375911 : ActiveMask 5))).length = 58 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 118 of the active mask enumeration, in canonical order. -/
def maskPart118 : List (ActiveMask 5) := [375841, 375843, 375847, 375855, 375871, 375907,
    375909, 375911]
/-- Part 118 of the canonical pattern counts, in the corresponding mask order. -/
def countPart118 : List Nat := [0, 19, 27, 22, 15, 21, 29, 58]

theorem partCheck118 : maskPart118.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart118 := by
  simp only [maskPart118, countPart118, List.map_cons, List.map_nil, maskCount944, maskCount945,
    maskCount946, maskCount947, maskCount948, maskCount949, maskCount950, maskCount951]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part119 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount952 : (compactKeysOfMask (375917 : ActiveMask 5)
    (compactStabilizer (375917 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount953 : (compactKeysOfMask (375919 : ActiveMask 5)
    (compactStabilizer (375919 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount954 : (compactKeysOfMask (375932 : ActiveMask 5)
    (compactStabilizer (375932 : ActiveMask 5))).length = 17 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount955 : (compactKeysOfMask (375933 : ActiveMask 5)
    (compactStabilizer (375933 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount956 : (compactKeysOfMask (375934 : ActiveMask 5)
    (compactStabilizer (375934 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount957 : (compactKeysOfMask (375935 : ActiveMask 5)
    (compactStabilizer (375935 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount958 : (compactKeysOfMask (376039 : ActiveMask 5)
    (compactStabilizer (376039 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount959 : (compactKeysOfMask (376043 : ActiveMask 5)
    (compactStabilizer (376043 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 119 of the active mask enumeration, in canonical order. -/
def maskPart119 : List (ActiveMask 5) := [375917, 375919, 375932, 375933, 375934, 375935,
    376039, 376043]
/-- Part 119 of the canonical pattern counts, in the corresponding mask order. -/
def countPart119 : List Nat := [51, 61, 17, 34, 22, 42, 30, 51]

theorem partCheck119 : maskPart119.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart119 := by
  simp only [maskPart119, countPart119, List.map_cons, List.map_nil, maskCount952, maskCount953,
    maskCount954, maskCount955, maskCount956, maskCount957, maskCount958, maskCount959]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part120 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount960 : (compactKeysOfMask (376047 : ActiveMask 5)
    (compactStabilizer (376047 : ActiveMask 5))).length = 65 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount961 : (compactKeysOfMask (376056 : ActiveMask 5)
    (compactStabilizer (376056 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount962 : (compactKeysOfMask (376057 : ActiveMask 5)
    (compactStabilizer (376057 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount963 : (compactKeysOfMask (376058 : ActiveMask 5)
    (compactStabilizer (376058 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount964 : (compactKeysOfMask (376059 : ActiveMask 5)
    (compactStabilizer (376059 : ActiveMask 5))).length = 72 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount965 : (compactKeysOfMask (376062 : ActiveMask 5)
    (compactStabilizer (376062 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount966 : (compactKeysOfMask (376063 : ActiveMask 5)
    (compactStabilizer (376063 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount967 : (compactKeysOfMask (376303 : ActiveMask 5)
    (compactStabilizer (376303 : ActiveMask 5))).length = 25 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 120 of the active mask enumeration, in canonical order. -/
def maskPart120 : List (ActiveMask 5) := [376047, 376056, 376057, 376058, 376059, 376062,
    376063, 376303]
/-- Part 120 of the canonical pattern counts, in the corresponding mask order. -/
def countPart120 : List Nat := [65, 20, 25, 61, 72, 46, 55, 25]

theorem partCheck120 : maskPart120.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart120 := by
  simp only [maskPart120, countPart120, List.map_cons, List.map_nil, maskCount960, maskCount961,
    maskCount962, maskCount963, maskCount964, maskCount965, maskCount966, maskCount967]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part121 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount968 : (compactKeysOfMask (376310 : ActiveMask 5)
    (compactStabilizer (376310 : ActiveMask 5))).length = 37 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount969 : (compactKeysOfMask (376311 : ActiveMask 5)
    (compactStabilizer (376311 : ActiveMask 5))).length = 44 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount970 : (compactKeysOfMask (376318 : ActiveMask 5)
    (compactStabilizer (376318 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount971 : (compactKeysOfMask (376319 : ActiveMask 5)
    (compactStabilizer (376319 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount972 : (compactKeysOfMask (376830 : ActiveMask 5)
    (compactStabilizer (376830 : ActiveMask 5))).length = 14 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount973 : (compactKeysOfMask (376831 : ActiveMask 5)
    (compactStabilizer (376831 : ActiveMask 5))).length = 18 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount974 : (compactKeysOfMask (377983 : ActiveMask 5)
    (compactStabilizer (377983 : ActiveMask 5))).length = 9 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount975 : (compactKeysOfMask (378106 : ActiveMask 5)
    (compactStabilizer (378106 : ActiveMask 5))).length = 19 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 121 of the active mask enumeration, in canonical order. -/
def maskPart121 : List (ActiveMask 5) := [376310, 376311, 376318, 376319, 376830, 376831,
    377983, 378106]
/-- Part 121 of the canonical pattern counts, in the corresponding mask order. -/
def countPart121 : List Nat := [37, 44, 38, 46, 14, 18, 9, 19]

theorem partCheck121 : maskPart121.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart121 := by
  simp only [maskPart121, countPart121, List.map_cons, List.map_nil, maskCount968, maskCount969,
    maskCount970, maskCount971, maskCount972, maskCount973, maskCount974, maskCount975]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part122 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part122 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount976 : (compactKeysOfMask (378107 : ActiveMask 5)
    (compactStabilizer (378107 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount977 : (compactKeysOfMask (378111 : ActiveMask 5)
    (compactStabilizer (378111 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount978 : (compactKeysOfMask (378358 : ActiveMask 5)
    (compactStabilizer (378358 : ActiveMask 5))).length = 33 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount979 : (compactKeysOfMask (378359 : ActiveMask 5)
    (compactStabilizer (378359 : ActiveMask 5))).length = 40 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount980 : (compactKeysOfMask (378366 : ActiveMask 5)
    (compactStabilizer (378366 : ActiveMask 5))).length = 45 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount981 : (compactKeysOfMask (378367 : ActiveMask 5)
    (compactStabilizer (378367 : ActiveMask 5))).length = 54 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount982 : (compactKeysOfMask (378878 : ActiveMask 5)
    (compactStabilizer (378878 : ActiveMask 5))).length = 19 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount983 : (compactKeysOfMask (378879 : ActiveMask 5)
    (compactStabilizer (378879 : ActiveMask 5))).length = 24 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 122 of the active mask enumeration, in canonical order. -/
def maskPart122 : List (ActiveMask 5) := [378107, 378111, 378358, 378359, 378366, 378367,
    378878, 378879]
/-- Part 122 of the canonical pattern counts, in the corresponding mask order. -/
def countPart122 : List Nat := [42, 28, 33, 40, 45, 54, 19, 24]

theorem partCheck122 : maskPart122.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart122 := by
  simp only [maskPart122, countPart122, List.map_cons, List.map_nil, maskCount976, maskCount977,
    maskCount978, maskCount979, maskCount980, maskCount981, maskCount982, maskCount983]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part123 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount984 : (compactKeysOfMask (380275 : ActiveMask 5)
    (compactStabilizer (380275 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount985 : (compactKeysOfMask (380278 : ActiveMask 5)
    (compactStabilizer (380278 : ActiveMask 5))).length = 43 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount986 : (compactKeysOfMask (380279 : ActiveMask 5)
    (compactStabilizer (380279 : ActiveMask 5))).length = 91 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount987 : (compactKeysOfMask (380287 : ActiveMask 5)
    (compactStabilizer (380287 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount988 : (compactKeysOfMask (380406 : ActiveMask 5)
    (compactStabilizer (380406 : ActiveMask 5))).length = 51 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount989 : (compactKeysOfMask (380407 : ActiveMask 5)
    (compactStabilizer (380407 : ActiveMask 5))).length = 60 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount990 : (compactKeysOfMask (380410 : ActiveMask 5)
    (compactStabilizer (380410 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount991 : (compactKeysOfMask (380411 : ActiveMask 5)
    (compactStabilizer (380411 : ActiveMask 5))).length = 105 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 123 of the active mask enumeration, in canonical order. -/
def maskPart123 : List (ActiveMask 5) := [380275, 380278, 380279, 380287, 380406, 380407,
    380410, 380411]
/-- Part 123 of the canonical pattern counts, in the corresponding mask order. -/
def countPart123 : List Nat := [20, 43, 91, 34, 51, 60, 49, 105]

theorem partCheck123 : maskPart123.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart123 := by
  simp only [maskPart123, countPart123, List.map_cons, List.map_nil, maskCount984, maskCount985,
    maskCount986, maskCount987, maskCount988, maskCount989, maskCount990, maskCount991]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part124 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount992 : (compactKeysOfMask (380415 : ActiveMask 5)
    (compactStabilizer (380415 : ActiveMask 5))).length = 64 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount993 : (compactKeysOfMask (380731 : ActiveMask 5)
    (compactStabilizer (380731 : ActiveMask 5))).length = 61 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount994 : (compactKeysOfMask (380735 : ActiveMask 5)
    (compactStabilizer (380735 : ActiveMask 5))).length = 42 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount995 : (compactKeysOfMask (380795 : ActiveMask 5)
    (compactStabilizer (380795 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount996 : (compactKeysOfMask (380796 : ActiveMask 5)
    (compactStabilizer (380796 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount997 : (compactKeysOfMask (380797 : ActiveMask 5)
    (compactStabilizer (380797 : ActiveMask 5))).length = 72 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount998 : (compactKeysOfMask (380798 : ActiveMask 5)
    (compactStabilizer (380798 : ActiveMask 5))).length = 72 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount999 : (compactKeysOfMask (380799 : ActiveMask 5)
    (compactStabilizer (380799 : ActiveMask 5))).length = 84 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 124 of the active mask enumeration, in canonical order. -/
def maskPart124 : List (ActiveMask 5) := [380415, 380731, 380735, 380795, 380796, 380797,
    380798, 380799]
/-- Part 124 of the canonical pattern counts, in the corresponding mask order. -/
def countPart124 : List Nat := [64, 61, 42, 46, 38, 72, 72, 84]

theorem partCheck124 : maskPart124.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart124 := by
  simp only [maskPart124, countPart124, List.map_cons, List.map_nil, maskCount992, maskCount993,
    maskCount994, maskCount995, maskCount996, maskCount997, maskCount998, maskCount999]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part125 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount1000 : (compactKeysOfMask (380863 : ActiveMask 5)
    (compactStabilizer (380863 : ActiveMask 5))).length = 50 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1001 : (compactKeysOfMask (380926 : ActiveMask 5)
    (compactStabilizer (380926 : ActiveMask 5))).length = 50 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1002 : (compactKeysOfMask (380927 : ActiveMask 5)
    (compactStabilizer (380927 : ActiveMask 5))).length = 59 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1003 : (compactKeysOfMask (384501 : ActiveMask 5)
    (compactStabilizer (384501 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1004 : (compactKeysOfMask (384503 : ActiveMask 5)
    (compactStabilizer (384503 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1005 : (compactKeysOfMask (384511 : ActiveMask 5)
    (compactStabilizer (384511 : ActiveMask 5))).length = 32 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1006 : (compactKeysOfMask (384697 : ActiveMask 5)
    (compactStabilizer (384697 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1007 : (compactKeysOfMask (384699 : ActiveMask 5)
    (compactStabilizer (384699 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 125 of the active mask enumeration, in canonical order. -/
def maskPart125 : List (ActiveMask 5) := [380863, 380926, 380927, 384501, 384503, 384511,
    384697, 384699]
/-- Part 125 of the canonical pattern counts, in the corresponding mask order. -/
def countPart125 : List Nat := [50, 50, 59, 57, 76, 32, 30, 57]

theorem partCheck125 : maskPart125.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart125 := by
  simp only [maskPart125, countPart125, List.map_cons, List.map_nil, maskCount1000,
    maskCount1001, maskCount1002, maskCount1003, maskCount1004, maskCount1005, maskCount1006,
    maskCount1007]

end EN.Certificate.ReplayCompact.Counts7
end
end

/- EN.Certificate.ReplayCompact.Counts7Part126 -/
section
/- EN.Certificate.ReplayCompact.Counts7Part126 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount1008 : (compactKeysOfMask (384701 : ActiveMask 5)
    (compactStabilizer (384701 : ActiveMask 5))).length = 57 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1009 : (compactKeysOfMask (384703 : ActiveMask 5)
    (compactStabilizer (384703 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1010 : (compactKeysOfMask (384763 : ActiveMask 5)
    (compactStabilizer (384763 : ActiveMask 5))).length = 26 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1011 : (compactKeysOfMask (384764 : ActiveMask 5)
    (compactStabilizer (384764 : ActiveMask 5))).length = 60 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1012 : (compactKeysOfMask (384765 : ActiveMask 5)
    (compactStabilizer (384765 : ActiveMask 5))).length = 120 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1013 : (compactKeysOfMask (384767 : ActiveMask 5)
    (compactStabilizer (384767 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1014 : (compactKeysOfMask (384957 : ActiveMask 5)
    (compactStabilizer (384957 : ActiveMask 5))).length = 28 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1015 : (compactKeysOfMask (384958 : ActiveMask 5)
    (compactStabilizer (384958 : ActiveMask 5))).length = 76 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 126 of the active mask enumeration, in canonical order. -/
def maskPart126 : List (ActiveMask 5) := [384701, 384703, 384763, 384764, 384765, 384767,
    384957, 384958]
/-- Part 126 of the canonical pattern counts, in the corresponding mask order. -/
def countPart126 : List Nat := [57, 66, 26, 60, 120, 76, 28, 76]

theorem partCheck126 : maskPart126.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart126 := by
  simp only [maskPart126, countPart126, List.map_cons, List.map_nil, maskCount1008,
    maskCount1009, maskCount1010, maskCount1011, maskCount1012, maskCount1013, maskCount1014,
    maskCount1015]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part127 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount1016 : (compactKeysOfMask (384959 : ActiveMask 5)
    (compactStabilizer (384959 : ActiveMask 5))).length = 88 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1017 : (compactKeysOfMask (385022 : ActiveMask 5)
    (compactStabilizer (385022 : ActiveMask 5))).length = 53 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1018 : (compactKeysOfMask (385023 : ActiveMask 5)
    (compactStabilizer (385023 : ActiveMask 5))).length = 62 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1019 : (compactKeysOfMask (393149 : ActiveMask 5)
    (compactStabilizer (393149 : ActiveMask 5))).length = 31 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1020 : (compactKeysOfMask (393151 : ActiveMask 5)
    (compactStabilizer (393151 : ActiveMask 5))).length = 34 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1021 : (compactKeysOfMask (393215 : ActiveMask 5)
    (compactStabilizer (393215 : ActiveMask 5))).length = 20 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1022 : (compactKeysOfMask (425917 : ActiveMask 5)
    (compactStabilizer (425917 : ActiveMask 5))).length = 22 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1023 : (compactKeysOfMask (425919 : ActiveMask 5)
    (compactStabilizer (425919 : ActiveMask 5))).length = 24 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 127 of the active mask enumeration, in canonical order. -/
def maskPart127 : List (ActiveMask 5) := [384959, 385022, 385023, 393149, 393151, 393215,
    425917, 425919]
/-- Part 127 of the canonical pattern counts, in the corresponding mask order. -/
def countPart127 : List Nat := [88, 53, 62, 31, 34, 20, 22, 24]

theorem partCheck127 : maskPart127.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart127 := by
  simp only [maskPart127, countPart127, List.map_cons, List.map_nil, maskCount1016,
    maskCount1017, maskCount1018, maskCount1019, maskCount1020, maskCount1021, maskCount1022,
    maskCount1023]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part128 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount1024 : (compactKeysOfMask (425983 : ActiveMask 5)
    (compactStabilizer (425983 : ActiveMask 5))).length = 15 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1025 : (compactKeysOfMask (452606 : ActiveMask 5)
    (compactStabilizer (452606 : ActiveMask 5))).length = 12 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1026 : (compactKeysOfMask (452607 : ActiveMask 5)
    (compactStabilizer (452607 : ActiveMask 5))).length = 15 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1027 : (compactKeysOfMask (454463 : ActiveMask 5)
    (compactStabilizer (454463 : ActiveMask 5))).length = 18 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1028 : (compactKeysOfMask (454524 : ActiveMask 5)
    (compactStabilizer (454524 : ActiveMask 5))).length = 12 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1029 : (compactKeysOfMask (454525 : ActiveMask 5)
    (compactStabilizer (454525 : ActiveMask 5))).length = 66 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1030 : (compactKeysOfMask (454527 : ActiveMask 5)
    (compactStabilizer (454527 : ActiveMask 5))).length = 73 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1031 : (compactKeysOfMask (454654 : ActiveMask 5)
    (compactStabilizer (454654 : ActiveMask 5))).length = 47 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 128 of the active mask enumeration, in canonical order. -/
def maskPart128 : List (ActiveMask 5) := [425983, 452606, 452607, 454463, 454524, 454525,
    454527, 454654]
/-- Part 128 of the canonical pattern counts, in the corresponding mask order. -/
def countPart128 : List Nat := [15, 12, 15, 18, 12, 66, 73, 47]

theorem partCheck128 : maskPart128.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart128 := by
  simp only [maskPart128, countPart128, List.map_cons, List.map_nil, maskCount1024,
    maskCount1025, maskCount1026, maskCount1027, maskCount1028, maskCount1029, maskCount1030,
    maskCount1031]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part129 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount1032 : (compactKeysOfMask (454655 : ActiveMask 5)
    (compactStabilizer (454655 : ActiveMask 5))).length = 55 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1033 : (compactKeysOfMask (458685 : ActiveMask 5)
    (compactStabilizer (458685 : ActiveMask 5))).length = 49 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1034 : (compactKeysOfMask (458687 : ActiveMask 5)
    (compactStabilizer (458687 : ActiveMask 5))).length = 52 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1035 : (compactKeysOfMask (458751 : ActiveMask 5)
    (compactStabilizer (458751 : ActiveMask 5))).length = 30 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1036 : (compactKeysOfMask (522111 : ActiveMask 5)
    (compactStabilizer (522111 : ActiveMask 5))).length = 38 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1037 : (compactKeysOfMask (522238 : ActiveMask 5)
    (compactStabilizer (522238 : ActiveMask 5))).length = 23 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1038 : (compactKeysOfMask (522239 : ActiveMask 5)
    (compactStabilizer (522239 : ActiveMask 5))).length = 46 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

theorem maskCount1039 : (compactKeysOfMask (524287 : ActiveMask 5)
    (compactStabilizer (524287 : ActiveMask 5))).length = 19 := by
  rw [compactKeysOfMask_seven_backtrack]
  decide +kernel

/-- Part 129 of the active mask enumeration, in canonical order. -/
def maskPart129 : List (ActiveMask 5) := [454655, 458685, 458687, 458751, 522111, 522238,
    522239, 524287]
/-- Part 129 of the canonical pattern counts, in the corresponding mask order. -/
def countPart129 : List Nat := [55, 49, 52, 30, 38, 23, 46, 19]

theorem partCheck129 : maskPart129.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart129 := by
  simp only [maskPart129, countPart129, List.map_cons, List.map_nil, maskCount1032,
    maskCount1033, maskCount1034, maskCount1035, maskCount1036, maskCount1037, maskCount1038,
    maskCount1039]

end EN.Certificate.ReplayCompact.Counts7
end
end
