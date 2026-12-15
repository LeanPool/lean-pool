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

/-! # Single-top cover, chunk 38

The cell trees of 23 base pairs (2382 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 811, words [35, 50]. -/
noncomputable def coverTree1023 : Cover.Tree Split :=
  .cert (certificate4444)

theorem tree38_0_ok : checkTree (spec 35 50) [] coverTree1023 = true := by
  tree_decide

/-- The cell tree of the base pair 812, words [35, 51]. -/
noncomputable def coverTree1024 : Cover.Tree Split :=
  .cert (certificate4445)

theorem tree38_1_ok : checkTree (spec 35 51) [] coverTree1024 = true := by
  tree_decide

/-- The cell tree of the base pair 813, words [36, 40]. -/
noncomputable def coverTree1025 : Cover.Tree Split :=
  .cert (certificate4446)

theorem tree38_2_ok : checkTree (spec 36 40) [] coverTree1025 = true := by
  tree_decide

/-- The cell tree of the base pair 814, words [36, 41]. -/
noncomputable def coverTree1026 : Cover.Tree Split :=
  .cert (certificate4447)

theorem tree38_3_ok : checkTree (spec 36 41) [] coverTree1026 = true := by
  tree_decide

/-- The cell tree of the base pair 815, words [36, 44]. -/
noncomputable def coverTree1027 : Cover.Tree Split :=
  .cert (certificate4448)

theorem tree38_4_ok : checkTree (spec 36 44) [] coverTree1027 = true := by
  tree_decide

/-- The cell tree of the base pair 816, words [36, 45]. -/
noncomputable def coverTree1028 : Cover.Tree Split :=
  .cert (certificate4449)

theorem tree38_5_ok : checkTree (spec 36 45) [] coverTree1028 = true := by
  tree_decide

/-- The cell tree of the base pair 817, words [36, 46]. -/
noncomputable def coverTree1029 : Cover.Tree Split :=
  .cert (certificate4450)

theorem tree38_6_ok : checkTree (spec 36 46) [] coverTree1029 = true := by
  tree_decide

/-- The cell tree of the base pair 818, words [36, 49]. -/
noncomputable def coverTree1030 : Cover.Tree Split :=
  .cert (certificate4451)

theorem tree38_7_ok : checkTree (spec 36 49) [] coverTree1030 = true := by
  tree_decide

/-- The cell tree of the base pair 819, words [36, 50]. -/
noncomputable def coverTree1031 : Cover.Tree Split :=
  .cert (certificate4452)

theorem tree38_8_ok : checkTree (spec 36 50) [] coverTree1031 = true := by
  tree_decide

/-- The cell tree of the base pair 820, words [36, 51]. -/
noncomputable def coverTree1032 : Cover.Tree Split :=
  .cert (certificate4453)

theorem tree38_9_ok : checkTree (spec 36 51) [] coverTree1032 = true := by
  tree_decide

/-- The cell tree of the base pair 821, words [37, 38]. -/
noncomputable def coverTree1033 : Cover.Tree Split :=
  .cert (certificate4454)

theorem tree38_10_ok : checkTree (spec 37 38) [] coverTree1033 = true := by
  tree_decide

/-- The cell tree of the base pair 822, words [37, 39]. -/
noncomputable def coverTree1034 : Cover.Tree Split :=
  .cert (certificate4455)

theorem tree38_11_ok : checkTree (spec 37 39) [] coverTree1034 = true := by
  tree_decide

/-- The cell tree of the base pair 823, words [37, 40]. -/
noncomputable def coverTree1035 : Cover.Tree Split :=
  .cert (certificate4456)

theorem tree38_12_ok : checkTree (spec 37 40) [] coverTree1035 = true := by
  tree_decide

/-- The cell tree of the base pair 824, words [37, 41]. -/
noncomputable def coverTree1036 : Cover.Tree Split :=
  .cert (certificate4457)

theorem tree38_13_ok : checkTree (spec 37 41) [] coverTree1036 = true := by
  tree_decide

/-- The cell tree of the base pair 825, words [37, 42]. -/
noncomputable def coverTree1037 : Cover.Tree Split :=
  .cert (certificate4458)

theorem tree38_14_ok : checkTree (spec 37 42) [] coverTree1037 = true := by
  tree_decide

/-- The cell tree of the base pair 826, words [37, 43]. -/
noncomputable def coverTree1038 : Cover.Tree Split :=
  .cert (certificate4459)

theorem tree38_15_ok : checkTree (spec 37 43) [] coverTree1038 = true := by
  tree_decide

/-- The cell tree of the base pair 827, words [37, 44]. -/
noncomputable def coverTree1039 : Cover.Tree Split :=
  .cert (certificate4460)

theorem tree38_16_ok : checkTree (spec 37 44) [] coverTree1039 = true := by
  tree_decide

/-- The cell tree of the base pair 828, words [37, 45]. -/
noncomputable def coverTree1040 : Cover.Tree Split :=
  .cert (certificate4461)

theorem tree38_17_ok : checkTree (spec 37 45) [] coverTree1040 = true := by
  tree_decide

/-- The cell tree of the base pair 829, words [37, 46]. -/
noncomputable def coverTree1041 : Cover.Tree Split :=
  .cert (certificate4462)

theorem tree38_18_ok : checkTree (spec 37 46) [] coverTree1041 = true := by
  tree_decide

/-- The cell tree of the base pair 830, words [37, 47]. -/
noncomputable def coverTree1042 : Cover.Tree Split :=
  .cert (certificate4463)

theorem tree38_19_ok : checkTree (spec 37 47) [] coverTree1042 = true := by
  tree_decide

/-- The cell tree of the base pair 831, words [37, 48]. -/
noncomputable def coverTree1043 : Cover.Tree Split :=
  .cert (certificate4464)

theorem tree38_20_ok : checkTree (spec 37 48) [] coverTree1043 = true := by
  tree_decide

/-- The cell tree of the base pair 832, words [37, 49]. -/
noncomputable def coverTree1044 : Cover.Tree Split :=
  .cert (certificate4465)

theorem tree38_21_ok : checkTree (spec 37 49) [] coverTree1044 = true := by
  tree_decide

/-- The cell tree of the base pair 833, words [37, 50]. -/
noncomputable def coverTree1045 : Cover.Tree Split :=
  .cert (certificate4466)

theorem tree38_22_ok : checkTree (spec 37 50) [] coverTree1045 = true := by
  tree_decide

/-- The base pairs of chunk 38 with their trees. -/
noncomputable def chunk38 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((35, 50), coverTree1023),
    ((35, 51), coverTree1024),
    ((36, 40), coverTree1025),
    ((36, 41), coverTree1026),
    ((36, 44), coverTree1027),
    ((36, 45), coverTree1028),
    ((36, 46), coverTree1029),
    ((36, 49), coverTree1030),
    ((36, 50), coverTree1031),
    ((36, 51), coverTree1032),
    ((37, 38), coverTree1033),
    ((37, 39), coverTree1034),
    ((37, 40), coverTree1035),
    ((37, 41), coverTree1036),
    ((37, 42), coverTree1037),
    ((37, 43), coverTree1038),
    ((37, 44), coverTree1039),
    ((37, 45), coverTree1040),
    ((37, 46), coverTree1041),
    ((37, 47), coverTree1042),
    ((37, 48), coverTree1043),
    ((37, 49), coverTree1044),
    ((37, 50), coverTree1045)]

theorem chunk38_ok :
    chunk38.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk38, List.all_cons, List.all_nil, tree38_0_ok, tree38_1_ok, tree38_2_ok,
      tree38_3_ok, tree38_4_ok, tree38_5_ok, tree38_6_ok, tree38_7_ok, tree38_8_ok, tree38_9_ok,
      tree38_10_ok, tree38_11_ok, tree38_12_ok, tree38_13_ok, tree38_14_ok, tree38_15_ok,
      tree38_16_ok, tree38_17_ok, tree38_18_ok, tree38_19_ok, tree38_20_ok, tree38_21_ok,
      tree38_22_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
