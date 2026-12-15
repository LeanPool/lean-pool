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

/-! # Single-top cover, chunk 40

The cell trees of 18 base pairs (876 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 866, words [42, 51]. -/
noncomputable def coverTree1078 : Cover.Tree Split :=
  .cert (certificate4499)

theorem tree40_0_ok : checkTree (spec 42 51) [] coverTree1078 = true := by
  tree_decide

/-- The cell tree of the base pair 867, words [43, 44]. -/
noncomputable def coverTree1079 : Cover.Tree Split :=
  .cert (certificate4500)

theorem tree40_1_ok : checkTree (spec 43 44) [] coverTree1079 = true := by
  tree_decide

/-- The cell tree of the base pair 868, words [43, 45]. -/
noncomputable def coverTree1080 : Cover.Tree Split :=
  .cert (certificate4501)

theorem tree40_2_ok : checkTree (spec 43 45) [] coverTree1080 = true := by
  tree_decide

/-- The cell tree of the base pair 869, words [43, 46]. -/
noncomputable def coverTree1081 : Cover.Tree Split :=
  .cert (certificate4502)

theorem tree40_3_ok : checkTree (spec 43 46) [] coverTree1081 = true := by
  tree_decide

/-- The cell tree of the base pair 870, words [43, 50]. -/
noncomputable def coverTree1082 : Cover.Tree Split :=
  .cert (certificate4503)

theorem tree40_4_ok : checkTree (spec 43 50) [] coverTree1082 = true := by
  tree_decide

/-- The cell tree of the base pair 871, words [43, 51]. -/
noncomputable def coverTree1083 : Cover.Tree Split :=
  .cert (certificate4504)

theorem tree40_5_ok : checkTree (spec 43 51) [] coverTree1083 = true := by
  tree_decide

/-- The cell tree of the base pair 872, words [44, 45]. -/
noncomputable def coverTree1084 : Cover.Tree Split :=
  .cert (certificate4505)

theorem tree40_6_ok : checkTree (spec 44 45) [] coverTree1084 = true := by
  tree_decide

/-- The cell tree of the base pair 873, words [44, 46]. -/
noncomputable def coverTree1085 : Cover.Tree Split :=
  .cert (certificate4506)

theorem tree40_7_ok : checkTree (spec 44 46) [] coverTree1085 = true := by
  tree_decide

/-- The cell tree of the base pair 874, words [44, 47]. -/
noncomputable def coverTree1086 : Cover.Tree Split :=
  .cert (certificate4507)

theorem tree40_8_ok : checkTree (spec 44 47) [] coverTree1086 = true := by
  tree_decide

/-- The cell tree of the base pair 875, words [44, 48]. -/
noncomputable def coverTree1087 : Cover.Tree Split :=
  .cert (certificate4508)

theorem tree40_9_ok : checkTree (spec 44 48) [] coverTree1087 = true := by
  tree_decide

/-- The cell tree of the base pair 876, words [44, 50]. -/
noncomputable def coverTree1088 : Cover.Tree Split :=
  .cert (certificate4509)

theorem tree40_10_ok : checkTree (spec 44 50) [] coverTree1088 = true := by
  tree_decide

/-- The cell tree of the base pair 877, words [44, 51]. -/
noncomputable def coverTree1089 : Cover.Tree Split :=
  .cert (certificate4510)

theorem tree40_11_ok : checkTree (spec 44 51) [] coverTree1089 = true := by
  tree_decide

/-- The cell tree of the base pair 878, words [45, 47]. -/
noncomputable def coverTree1090 : Cover.Tree Split :=
  .cert (certificate4511)

theorem tree40_12_ok : checkTree (spec 45 47) [] coverTree1090 = true := by
  tree_decide

/-- The cell tree of the base pair 879, words [45, 48]. -/
noncomputable def coverTree1091 : Cover.Tree Split :=
  .cert (certificate4512)

theorem tree40_13_ok : checkTree (spec 45 48) [] coverTree1091 = true := by
  tree_decide

/-- The cell tree of the base pair 880, words [45, 49]. -/
noncomputable def coverTree1092 : Cover.Tree Split :=
  .cert (certificate4513)

theorem tree40_14_ok : checkTree (spec 45 49) [] coverTree1092 = true := by
  tree_decide

/-- The cell tree of the base pair 881, words [46, 47]. -/
noncomputable def coverTree1093 : Cover.Tree Split :=
  .cert (certificate4514)

theorem tree40_15_ok : checkTree (spec 46 47) [] coverTree1093 = true := by
  tree_decide

/-- The cell tree of the base pair 882, words [46, 48]. -/
noncomputable def coverTree1094 : Cover.Tree Split :=
  .cert (certificate4515)

theorem tree40_16_ok : checkTree (spec 46 48) [] coverTree1094 = true := by
  tree_decide

/-- The cell tree of the base pair 883, words [46, 49]. -/
noncomputable def coverTree1095 : Cover.Tree Split :=
  .cert (certificate4516)

theorem tree40_17_ok : checkTree (spec 46 49) [] coverTree1095 = true := by
  tree_decide

/-- The base pairs of chunk 40 with their trees. -/
noncomputable def chunk40 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((42, 51), coverTree1078),
    ((43, 44), coverTree1079),
    ((43, 45), coverTree1080),
    ((43, 46), coverTree1081),
    ((43, 50), coverTree1082),
    ((43, 51), coverTree1083),
    ((44, 45), coverTree1084),
    ((44, 46), coverTree1085),
    ((44, 47), coverTree1086),
    ((44, 48), coverTree1087),
    ((44, 50), coverTree1088),
    ((44, 51), coverTree1089),
    ((45, 47), coverTree1090),
    ((45, 48), coverTree1091),
    ((45, 49), coverTree1092),
    ((46, 47), coverTree1093),
    ((46, 48), coverTree1094),
    ((46, 49), coverTree1095)]

theorem chunk40_ok :
    chunk40.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, tree40_0_ok, tree40_1_ok, tree40_2_ok,
      tree40_3_ok, tree40_4_ok, tree40_5_ok, tree40_6_ok, tree40_7_ok, tree40_8_ok, tree40_9_ok,
      tree40_10_ok, tree40_11_ok, tree40_12_ok, tree40_13_ok, tree40_14_ok, tree40_15_ok,
      tree40_16_ok, tree40_17_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
