/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block20

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 1

The cell trees of 16 base pairs (2474 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 14, words [0, 28]. -/
noncomputable def tree1_0 : Cover.Tree Split :=
  .cert (certificate3638)

theorem tree1_0_ok : checkTree (spec 0 28) [] tree1_0 = true := by
  tree_decide

/-- The cell tree of the base pair 15, words [0, 29]. -/
noncomputable def tree1_1 : Cover.Tree Split :=
  .cert (certificate3639)

theorem tree1_1_ok : checkTree (spec 0 29) [] tree1_1 = true := by
  tree_decide

/-- The cell tree of the base pair 16, words [0, 31]. -/
noncomputable def tree1_2 : Cover.Tree Split :=
  .cert (certificate3640)

theorem tree1_2_ok : checkTree (spec 0 31) [] tree1_2 = true := by
  tree_decide

/-- The cell tree of the base pair 17, words [0, 32]. -/
noncomputable def tree1_3 : Cover.Tree Split :=
  .cert (certificate3641)

theorem tree1_3_ok : checkTree (spec 0 32) [] tree1_3 = true := by
  tree_decide

/-- The cell tree of the base pair 18, words [0, 35]. -/
noncomputable def tree1_4 : Cover.Tree Split :=
  .cert (certificate3642)

theorem tree1_4_ok : checkTree (spec 0 35) [] tree1_4 = true := by
  tree_decide

/-- The cell tree of the base pair 19, words [0, 36]. -/
noncomputable def tree1_5 : Cover.Tree Split :=
  .cert (certificate3643)

theorem tree1_5_ok : checkTree (spec 0 36) [] tree1_5 = true := by
  tree_decide

/-- The cell tree of the base pair 20, words [0, 37]. -/
noncomputable def tree1_6 : Cover.Tree Split :=
  .cert (certificate3644)

theorem tree1_6_ok : checkTree (spec 0 37) [] tree1_6 = true := by
  tree_decide

/-- The cell tree of the base pair 21, words [0, 38]. -/
noncomputable def tree1_7 : Cover.Tree Split :=
  .cert (certificate3645)

theorem tree1_7_ok : checkTree (spec 0 38) [] tree1_7 = true := by
  tree_decide

/-- The cell tree of the base pair 22, words [0, 39]. -/
noncomputable def tree1_8 : Cover.Tree Split :=
  .cert (certificate3646)

theorem tree1_8_ok : checkTree (spec 0 39) [] tree1_8 = true := by
  tree_decide

/-- The cell tree of the base pair 23, words [0, 40]. -/
noncomputable def tree1_9 : Cover.Tree Split :=
  .cert (certificate3647)

theorem tree1_9_ok : checkTree (spec 0 40) [] tree1_9 = true := by
  tree_decide

/-- The cell tree of the base pair 24, words [0, 42]. -/
noncomputable def tree1_10 : Cover.Tree Split :=
  .cert (certificate3648)

theorem tree1_10_ok : checkTree (spec 0 42) [] tree1_10 = true := by
  tree_decide

/-- The cell tree of the base pair 25, words [0, 43]. -/
noncomputable def tree1_11 : Cover.Tree Split :=
  .cert (certificate3649)

theorem tree1_11_ok : checkTree (spec 0 43) [] tree1_11 = true := by
  tree_decide

/-- The cell tree of the base pair 26, words [0, 44]. -/
noncomputable def tree1_12 : Cover.Tree Split :=
  .cert (certificate3650)

theorem tree1_12_ok : checkTree (spec 0 44) [] tree1_12 = true := by
  tree_decide

/-- The cell tree of the base pair 27, words [0, 47]. -/
noncomputable def tree1_13 : Cover.Tree Split :=
  .cert (certificate3651)

theorem tree1_13_ok : checkTree (spec 0 47) [] tree1_13 = true := by
  tree_decide

/-- The cell tree of the base pair 28, words [0, 48]. -/
noncomputable def tree1_14 : Cover.Tree Split :=
  .cert (certificate3652)

theorem tree1_14_ok : checkTree (spec 0 48) [] tree1_14 = true := by
  tree_decide

/-- The cell tree of the base pair 29, words [0, 49]. -/
noncomputable def tree1_15 : Cover.Tree Split :=
  .cert (certificate3653)

theorem tree1_15_ok : checkTree (spec 0 49) [] tree1_15 = true := by
  tree_decide

/-- The base pairs of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((0, 28), tree1_0),
    ((0, 29), tree1_1),
    ((0, 31), tree1_2),
    ((0, 32), tree1_3),
    ((0, 35), tree1_4),
    ((0, 36), tree1_5),
    ((0, 37), tree1_6),
    ((0, 38), tree1_7),
    ((0, 39), tree1_8),
    ((0, 40), tree1_9),
    ((0, 42), tree1_10),
    ((0, 43), tree1_11),
    ((0, 44), tree1_12),
    ((0, 47), tree1_13),
    ((0, 48), tree1_14),
    ((0, 49), tree1_15)]

theorem chunk1_ok :
    chunk1.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk1, List.all_cons, List.all_nil, tree1_0_ok, tree1_1_ok, tree1_2_ok, tree1_3_ok,
      tree1_4_ok, tree1_5_ok, tree1_6_ok, tree1_7_ok, tree1_8_ok, tree1_9_ok, tree1_10_ok,
      tree1_11_ok, tree1_12_ok, tree1_13_ok, tree1_14_ok, tree1_15_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
