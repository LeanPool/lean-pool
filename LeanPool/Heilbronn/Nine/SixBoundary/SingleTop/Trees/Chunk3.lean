/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 3

The cell trees of 15 base pairs (2308 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 49, words [1, 31]. -/
noncomputable def tree3_0 : Cover.Tree Split :=
  .cert (certificate3673)

theorem tree3_0_ok : checkTree (spec 1 31) [] tree3_0 = true := by
  tree_decide

/-- The cell tree of the base pair 50, words [1, 32]. -/
noncomputable def tree3_1 : Cover.Tree Split :=
  .cert (certificate3674)

theorem tree3_1_ok : checkTree (spec 1 32) [] tree3_1 = true := by
  tree_decide

/-- The cell tree of the base pair 51, words [1, 35]. -/
noncomputable def tree3_2 : Cover.Tree Split :=
  .cert (certificate3675)

theorem tree3_2_ok : checkTree (spec 1 35) [] tree3_2 = true := by
  tree_decide

/-- The cell tree of the base pair 52, words [1, 36]. -/
noncomputable def tree3_3 : Cover.Tree Split :=
  .cert (certificate3676)

theorem tree3_3_ok : checkTree (spec 1 36) [] tree3_3 = true := by
  tree_decide

/-- The cell tree of the base pair 53, words [1, 37]. -/
noncomputable def tree3_4 : Cover.Tree Split :=
  .cert (certificate3677)

theorem tree3_4_ok : checkTree (spec 1 37) [] tree3_4 = true := by
  tree_decide

/-- The cell tree of the base pair 54, words [1, 38]. -/
noncomputable def tree3_5 : Cover.Tree Split :=
  .cert (certificate3678)

theorem tree3_5_ok : checkTree (spec 1 38) [] tree3_5 = true := by
  tree_decide

/-- The cell tree of the base pair 55, words [1, 39]. -/
noncomputable def tree3_6 : Cover.Tree Split :=
  .cert (certificate3679)

theorem tree3_6_ok : checkTree (spec 1 39) [] tree3_6 = true := by
  tree_decide

/-- The cell tree of the base pair 56, words [1, 40]. -/
noncomputable def tree3_7 : Cover.Tree Split :=
  .cert (certificate3680)

theorem tree3_7_ok : checkTree (spec 1 40) [] tree3_7 = true := by
  tree_decide

/-- The cell tree of the base pair 57, words [1, 42]. -/
noncomputable def tree3_8 : Cover.Tree Split :=
  .cert (certificate3681)

theorem tree3_8_ok : checkTree (spec 1 42) [] tree3_8 = true := by
  tree_decide

/-- The cell tree of the base pair 58, words [1, 43]. -/
noncomputable def tree3_9 : Cover.Tree Split :=
  .cert (certificate3682)

theorem tree3_9_ok : checkTree (spec 1 43) [] tree3_9 = true := by
  tree_decide

/-- The cell tree of the base pair 59, words [1, 44]. -/
noncomputable def tree3_10 : Cover.Tree Split :=
  .cert (certificate3683)

theorem tree3_10_ok : checkTree (spec 1 44) [] tree3_10 = true := by
  tree_decide

/-- The cell tree of the base pair 60, words [1, 47]. -/
noncomputable def tree3_11 : Cover.Tree Split :=
  .cert (certificate3684)

theorem tree3_11_ok : checkTree (spec 1 47) [] tree3_11 = true := by
  tree_decide

/-- The cell tree of the base pair 61, words [1, 48]. -/
noncomputable def tree3_12 : Cover.Tree Split :=
  .cert (certificate3685)

theorem tree3_12_ok : checkTree (spec 1 48) [] tree3_12 = true := by
  tree_decide

/-- The cell tree of the base pair 62, words [1, 49]. -/
noncomputable def tree3_13 : Cover.Tree Split :=
  .cert (certificate3686)

theorem tree3_13_ok : checkTree (spec 1 49) [] tree3_13 = true := by
  tree_decide

/-- The cell tree of the base pair 63, words [2, 5]. -/
noncomputable def tree3_14 : Cover.Tree Split :=
  .cert (certificate3687)

theorem tree3_14_ok : checkTree (spec 2 5) [] tree3_14 = true := by
  tree_decide

/-- The base pairs of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((1, 31), tree3_0),
    ((1, 32), tree3_1),
    ((1, 35), tree3_2),
    ((1, 36), tree3_3),
    ((1, 37), tree3_4),
    ((1, 38), tree3_5),
    ((1, 39), tree3_6),
    ((1, 40), tree3_7),
    ((1, 42), tree3_8),
    ((1, 43), tree3_9),
    ((1, 44), tree3_10),
    ((1, 47), tree3_11),
    ((1, 48), tree3_12),
    ((1, 49), tree3_13),
    ((2, 5), tree3_14)]

theorem chunk3_ok :
    chunk3.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk3, List.all_cons, List.all_nil, tree3_0_ok, tree3_1_ok, tree3_2_ok, tree3_3_ok,
      tree3_4_ok, tree3_5_ok, tree3_6_ok, tree3_7_ok, tree3_8_ok, tree3_9_ok, tree3_10_ok,
      tree3_11_ok, tree3_12_ok, tree3_13_ok, tree3_14_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
