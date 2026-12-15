/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 39

The cell trees of 32 base pairs (2449 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 834, words [37, 51]. -/
noncomputable def coverTree1046 : Cover.Tree Split :=
  .cert (certificate4467)

theorem tree39_0_ok : checkTree (spec 37 51) [] coverTree1046 = true := by
  tree_decide

/-- The cell tree of the base pair 835, words [38, 40]. -/
noncomputable def coverTree1047 : Cover.Tree Split :=
  .cert (certificate4468)

theorem tree39_1_ok : checkTree (spec 38 40) [] coverTree1047 = true := by
  tree_decide

/-- The cell tree of the base pair 836, words [38, 41]. -/
noncomputable def coverTree1048 : Cover.Tree Split :=
  .cert (certificate4469)

theorem tree39_2_ok : checkTree (spec 38 41) [] coverTree1048 = true := by
  tree_decide

/-- The cell tree of the base pair 837, words [38, 45]. -/
noncomputable def coverTree1049 : Cover.Tree Split :=
  .cert (certificate4470)

theorem tree39_3_ok : checkTree (spec 38 45) [] coverTree1049 = true := by
  tree_decide

/-- The cell tree of the base pair 838, words [38, 46]. -/
noncomputable def coverTree1050 : Cover.Tree Split :=
  .cert (certificate4471)

theorem tree39_4_ok : checkTree (spec 38 46) [] coverTree1050 = true := by
  tree_decide

/-- The cell tree of the base pair 839, words [38, 50]. -/
noncomputable def coverTree1051 : Cover.Tree Split :=
  .cert (certificate4472)

theorem tree39_5_ok : checkTree (spec 38 50) [] coverTree1051 = true := by
  tree_decide

/-- The cell tree of the base pair 840, words [38, 51]. -/
noncomputable def coverTree1052 : Cover.Tree Split :=
  .cert (certificate4473)

theorem tree39_6_ok : checkTree (spec 38 51) [] coverTree1052 = true := by
  tree_decide

/-- The cell tree of the base pair 841, words [39, 40]. -/
noncomputable def coverTree1053 : Cover.Tree Split :=
  .cert (certificate4474)

theorem tree39_7_ok : checkTree (spec 39 40) [] coverTree1053 = true := by
  tree_decide

/-- The cell tree of the base pair 842, words [39, 41]. -/
noncomputable def coverTree1054 : Cover.Tree Split :=
  .cert (certificate4475)

theorem tree39_8_ok : checkTree (spec 39 41) [] coverTree1054 = true := by
  tree_decide

/-- The cell tree of the base pair 843, words [39, 45]. -/
noncomputable def coverTree1055 : Cover.Tree Split :=
  .cert (certificate4476)

theorem tree39_9_ok : checkTree (spec 39 45) [] coverTree1055 = true := by
  tree_decide

/-- The cell tree of the base pair 844, words [39, 46]. -/
noncomputable def coverTree1056 : Cover.Tree Split :=
  .cert (certificate4477)

theorem tree39_10_ok : checkTree (spec 39 46) [] coverTree1056 = true := by
  tree_decide

/-- The cell tree of the base pair 845, words [39, 50]. -/
noncomputable def coverTree1057 : Cover.Tree Split :=
  .cert (certificate4478)

theorem tree39_11_ok : checkTree (spec 39 50) [] coverTree1057 = true := by
  tree_decide

/-- The cell tree of the base pair 846, words [39, 51]. -/
noncomputable def coverTree1058 : Cover.Tree Split :=
  .cert (certificate4479)

theorem tree39_12_ok : checkTree (spec 39 51) [] coverTree1058 = true := by
  tree_decide

/-- The cell tree of the base pair 847, words [40, 41]. -/
noncomputable def coverTree1059 : Cover.Tree Split :=
  .cert (certificate4480)

theorem tree39_13_ok : checkTree (spec 40 41) [] coverTree1059 = true := by
  tree_decide

/-- The cell tree of the base pair 848, words [40, 42]. -/
noncomputable def coverTree1060 : Cover.Tree Split :=
  .cert (certificate4481)

theorem tree39_14_ok : checkTree (spec 40 42) [] coverTree1060 = true := by
  tree_decide

/-- The cell tree of the base pair 849, words [40, 43]. -/
noncomputable def coverTree1061 : Cover.Tree Split :=
  .cert (certificate4482)

theorem tree39_15_ok : checkTree (spec 40 43) [] coverTree1061 = true := by
  tree_decide

/-- The cell tree of the base pair 850, words [40, 45]. -/
noncomputable def coverTree1062 : Cover.Tree Split :=
  .cert (certificate4483)

theorem tree39_16_ok : checkTree (spec 40 45) [] coverTree1062 = true := by
  tree_decide

/-- The cell tree of the base pair 851, words [40, 46]. -/
noncomputable def coverTree1063 : Cover.Tree Split :=
  .cert (certificate4484)

theorem tree39_17_ok : checkTree (spec 40 46) [] coverTree1063 = true := by
  tree_decide

/-- The cell tree of the base pair 852, words [40, 47]. -/
noncomputable def coverTree1064 : Cover.Tree Split :=
  .cert (certificate4485)

theorem tree39_18_ok : checkTree (spec 40 47) [] coverTree1064 = true := by
  tree_decide

/-- The cell tree of the base pair 853, words [40, 48]. -/
noncomputable def coverTree1065 : Cover.Tree Split :=
  .cert (certificate4486)

theorem tree39_19_ok : checkTree (spec 40 48) [] coverTree1065 = true := by
  tree_decide

/-- The cell tree of the base pair 854, words [40, 50]. -/
noncomputable def coverTree1066 : Cover.Tree Split :=
  .cert (certificate4487)

theorem tree39_20_ok : checkTree (spec 40 50) [] coverTree1066 = true := by
  tree_decide

/-- The cell tree of the base pair 855, words [40, 51]. -/
noncomputable def coverTree1067 : Cover.Tree Split :=
  .cert (certificate4488)

theorem tree39_21_ok : checkTree (spec 40 51) [] coverTree1067 = true := by
  tree_decide

/-- The cell tree of the base pair 856, words [41, 42]. -/
noncomputable def coverTree1068 : Cover.Tree Split :=
  .cert (certificate4489)

theorem tree39_22_ok : checkTree (spec 41 42) [] coverTree1068 = true := by
  tree_decide

/-- The cell tree of the base pair 857, words [41, 43]. -/
noncomputable def coverTree1069 : Cover.Tree Split :=
  .cert (certificate4490)

theorem tree39_23_ok : checkTree (spec 41 43) [] coverTree1069 = true := by
  tree_decide

/-- The cell tree of the base pair 858, words [41, 44]. -/
noncomputable def coverTree1070 : Cover.Tree Split :=
  .cert (certificate4491)

theorem tree39_24_ok : checkTree (spec 41 44) [] coverTree1070 = true := by
  tree_decide

/-- The cell tree of the base pair 859, words [41, 47]. -/
noncomputable def coverTree1071 : Cover.Tree Split :=
  .cert (certificate4492)

theorem tree39_25_ok : checkTree (spec 41 47) [] coverTree1071 = true := by
  tree_decide

/-- The cell tree of the base pair 860, words [41, 48]. -/
noncomputable def coverTree1072 : Cover.Tree Split :=
  .cert (certificate4493)

theorem tree39_26_ok : checkTree (spec 41 48) [] coverTree1072 = true := by
  tree_decide

/-- The cell tree of the base pair 861, words [41, 49]. -/
noncomputable def coverTree1073 : Cover.Tree Split :=
  .cert (certificate4494)

theorem tree39_27_ok : checkTree (spec 41 49) [] coverTree1073 = true := by
  tree_decide

/-- The cell tree of the base pair 862, words [42, 44]. -/
noncomputable def coverTree1074 : Cover.Tree Split :=
  .cert (certificate4495)

theorem tree39_28_ok : checkTree (spec 42 44) [] coverTree1074 = true := by
  tree_decide

/-- The cell tree of the base pair 863, words [42, 45]. -/
noncomputable def coverTree1075 : Cover.Tree Split :=
  .cert (certificate4496)

theorem tree39_29_ok : checkTree (spec 42 45) [] coverTree1075 = true := by
  tree_decide

/-- The cell tree of the base pair 864, words [42, 46]. -/
noncomputable def coverTree1076 : Cover.Tree Split :=
  .cert (certificate4497)

theorem tree39_30_ok : checkTree (spec 42 46) [] coverTree1076 = true := by
  tree_decide

/-- The cell tree of the base pair 865, words [42, 50]. -/
noncomputable def coverTree1077 : Cover.Tree Split :=
  .cert (certificate4498)

theorem tree39_31_ok : checkTree (spec 42 50) [] coverTree1077 = true := by
  tree_decide

/-- The base pairs of chunk 39 with their trees. -/
noncomputable def chunk39 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((37, 51), coverTree1046),
    ((38, 40), coverTree1047),
    ((38, 41), coverTree1048),
    ((38, 45), coverTree1049),
    ((38, 46), coverTree1050),
    ((38, 50), coverTree1051),
    ((38, 51), coverTree1052),
    ((39, 40), coverTree1053),
    ((39, 41), coverTree1054),
    ((39, 45), coverTree1055),
    ((39, 46), coverTree1056),
    ((39, 50), coverTree1057),
    ((39, 51), coverTree1058),
    ((40, 41), coverTree1059),
    ((40, 42), coverTree1060),
    ((40, 43), coverTree1061),
    ((40, 45), coverTree1062),
    ((40, 46), coverTree1063),
    ((40, 47), coverTree1064),
    ((40, 48), coverTree1065),
    ((40, 50), coverTree1066),
    ((40, 51), coverTree1067),
    ((41, 42), coverTree1068),
    ((41, 43), coverTree1069),
    ((41, 44), coverTree1070),
    ((41, 47), coverTree1071),
    ((41, 48), coverTree1072),
    ((41, 49), coverTree1073),
    ((42, 44), coverTree1074),
    ((42, 45), coverTree1075),
    ((42, 46), coverTree1076),
    ((42, 50), coverTree1077)]

theorem chunk39_ok :
    chunk39.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, tree39_0_ok, tree39_1_ok, tree39_2_ok,
      tree39_3_ok, tree39_4_ok, tree39_5_ok, tree39_6_ok, tree39_7_ok, tree39_8_ok, tree39_9_ok,
      tree39_10_ok, tree39_11_ok, tree39_12_ok, tree39_13_ok, tree39_14_ok, tree39_15_ok,
      tree39_16_ok, tree39_17_ok, tree39_18_ok, tree39_19_ok, tree39_20_ok, tree39_21_ok,
      tree39_22_ok, tree39_23_ok, tree39_24_ok, tree39_25_ok, tree39_26_ok, tree39_27_ok,
      tree39_28_ok, tree39_29_ok, tree39_30_ok, tree39_31_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
