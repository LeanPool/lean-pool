/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree40_0 : Cover.Tree Split :=
  .cert (certificate4499)

theorem tree40_0_ok : checkTree (spec 42 51) [] tree40_0 = true := by
  tree_decide

/-- The cell tree of the base pair 867, words [43, 44]. -/
noncomputable def tree40_1 : Cover.Tree Split :=
  .cert (certificate4500)

theorem tree40_1_ok : checkTree (spec 43 44) [] tree40_1 = true := by
  tree_decide

/-- The cell tree of the base pair 868, words [43, 45]. -/
noncomputable def tree40_2 : Cover.Tree Split :=
  .cert (certificate4501)

theorem tree40_2_ok : checkTree (spec 43 45) [] tree40_2 = true := by
  tree_decide

/-- The cell tree of the base pair 869, words [43, 46]. -/
noncomputable def tree40_3 : Cover.Tree Split :=
  .cert (certificate4502)

theorem tree40_3_ok : checkTree (spec 43 46) [] tree40_3 = true := by
  tree_decide

/-- The cell tree of the base pair 870, words [43, 50]. -/
noncomputable def tree40_4 : Cover.Tree Split :=
  .cert (certificate4503)

theorem tree40_4_ok : checkTree (spec 43 50) [] tree40_4 = true := by
  tree_decide

/-- The cell tree of the base pair 871, words [43, 51]. -/
noncomputable def tree40_5 : Cover.Tree Split :=
  .cert (certificate4504)

theorem tree40_5_ok : checkTree (spec 43 51) [] tree40_5 = true := by
  tree_decide

/-- The cell tree of the base pair 872, words [44, 45]. -/
noncomputable def tree40_6 : Cover.Tree Split :=
  .cert (certificate4505)

theorem tree40_6_ok : checkTree (spec 44 45) [] tree40_6 = true := by
  tree_decide

/-- The cell tree of the base pair 873, words [44, 46]. -/
noncomputable def tree40_7 : Cover.Tree Split :=
  .cert (certificate4506)

theorem tree40_7_ok : checkTree (spec 44 46) [] tree40_7 = true := by
  tree_decide

/-- The cell tree of the base pair 874, words [44, 47]. -/
noncomputable def tree40_8 : Cover.Tree Split :=
  .cert (certificate4507)

theorem tree40_8_ok : checkTree (spec 44 47) [] tree40_8 = true := by
  tree_decide

/-- The cell tree of the base pair 875, words [44, 48]. -/
noncomputable def tree40_9 : Cover.Tree Split :=
  .cert (certificate4508)

theorem tree40_9_ok : checkTree (spec 44 48) [] tree40_9 = true := by
  tree_decide

/-- The cell tree of the base pair 876, words [44, 50]. -/
noncomputable def tree40_10 : Cover.Tree Split :=
  .cert (certificate4509)

theorem tree40_10_ok : checkTree (spec 44 50) [] tree40_10 = true := by
  tree_decide

/-- The cell tree of the base pair 877, words [44, 51]. -/
noncomputable def tree40_11 : Cover.Tree Split :=
  .cert (certificate4510)

theorem tree40_11_ok : checkTree (spec 44 51) [] tree40_11 = true := by
  tree_decide

/-- The cell tree of the base pair 878, words [45, 47]. -/
noncomputable def tree40_12 : Cover.Tree Split :=
  .cert (certificate4511)

theorem tree40_12_ok : checkTree (spec 45 47) [] tree40_12 = true := by
  tree_decide

/-- The cell tree of the base pair 879, words [45, 48]. -/
noncomputable def tree40_13 : Cover.Tree Split :=
  .cert (certificate4512)

theorem tree40_13_ok : checkTree (spec 45 48) [] tree40_13 = true := by
  tree_decide

/-- The cell tree of the base pair 880, words [45, 49]. -/
noncomputable def tree40_14 : Cover.Tree Split :=
  .cert (certificate4513)

theorem tree40_14_ok : checkTree (spec 45 49) [] tree40_14 = true := by
  tree_decide

/-- The cell tree of the base pair 881, words [46, 47]. -/
noncomputable def tree40_15 : Cover.Tree Split :=
  .cert (certificate4514)

theorem tree40_15_ok : checkTree (spec 46 47) [] tree40_15 = true := by
  tree_decide

/-- The cell tree of the base pair 882, words [46, 48]. -/
noncomputable def tree40_16 : Cover.Tree Split :=
  .cert (certificate4515)

theorem tree40_16_ok : checkTree (spec 46 48) [] tree40_16 = true := by
  tree_decide

/-- The cell tree of the base pair 883, words [46, 49]. -/
noncomputable def tree40_17 : Cover.Tree Split :=
  .cert (certificate4516)

theorem tree40_17_ok : checkTree (spec 46 49) [] tree40_17 = true := by
  tree_decide

/-- The base pairs of chunk 40 with their trees. -/
noncomputable def chunk40 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((42, 51), tree40_0),
    ((43, 44), tree40_1),
    ((43, 45), tree40_2),
    ((43, 46), tree40_3),
    ((43, 50), tree40_4),
    ((43, 51), tree40_5),
    ((44, 45), tree40_6),
    ((44, 46), tree40_7),
    ((44, 47), tree40_8),
    ((44, 48), tree40_9),
    ((44, 50), tree40_10),
    ((44, 51), tree40_11),
    ((45, 47), tree40_12),
    ((45, 48), tree40_13),
    ((45, 49), tree40_14),
    ((46, 47), tree40_15),
    ((46, 48), tree40_16),
    ((46, 49), tree40_17)]

theorem chunk40_ok :
    chunk40.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, tree40_0_ok, tree40_1_ok, tree40_2_ok,
      tree40_3_ok, tree40_4_ok, tree40_5_ok, tree40_6_ok, tree40_7_ok, tree40_8_ok, tree40_9_ok,
      tree40_10_ok, tree40_11_ok, tree40_12_ok, tree40_13_ok, tree40_14_ok, tree40_15_ok,
      tree40_16_ok, tree40_17_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
