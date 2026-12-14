/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 10

The cell trees of 13 base pairs (2388 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 199, words [6, 18]. -/
noncomputable def tree10_0 : Cover.Tree Split :=
  .cert (certificate3824)

theorem tree10_0_ok : checkTree (spec 6 18) [] tree10_0 = true := by
  tree_decide

/-- The cell tree of the base pair 200, words [6, 23]. -/
noncomputable def tree10_1 : Cover.Tree Split :=
  .cert (certificate3825)

theorem tree10_1_ok : checkTree (spec 6 23) [] tree10_1 = true := by
  tree_decide

/-- The cell tree of the base pair 201, words [6, 24]. -/
noncomputable def tree10_2 : Cover.Tree Split :=
  .cert (certificate3826)

theorem tree10_2_ok : checkTree (spec 6 24) [] tree10_2 = true := by
  tree_decide

/-- The cell tree of the base pair 202, words [6, 25]. -/
noncomputable def tree10_3 : Cover.Tree Split :=
  .cert (certificate3827)

theorem tree10_3_ok : checkTree (spec 6 25) [] tree10_3 = true := by
  tree_decide

/-- The cell tree of the base pair 203, words [6, 28]. -/
noncomputable def tree10_4 : Cover.Tree Split :=
  .cert (certificate3828)

theorem tree10_4_ok : checkTree (spec 6 28) [] tree10_4 = true := by
  tree_decide

/-- The cell tree of the base pair 204, words [6, 29]. -/
noncomputable def tree10_5 : Cover.Tree Split :=
  .cert (certificate3829)

theorem tree10_5_ok : checkTree (spec 6 29) [] tree10_5 = true := by
  tree_decide

/-- The cell tree of the base pair 205, words [6, 30]. -/
noncomputable def tree10_6 : Cover.Tree Split :=
  .cert (certificate3830)

theorem tree10_6_ok : checkTree (spec 6 30) [] tree10_6 = true := by
  tree_decide

/-- The cell tree of the base pair 206, words [6, 31]. -/
noncomputable def tree10_7 : Cover.Tree Split :=
  .cert (certificate3831)

theorem tree10_7_ok : checkTree (spec 6 31) [] tree10_7 = true := by
  tree_decide

/-- The cell tree of the base pair 207, words [6, 32]. -/
noncomputable def tree10_8 : Cover.Tree Split :=
  .cert (certificate3832)

theorem tree10_8_ok : checkTree (spec 6 32) [] tree10_8 = true := by
  tree_decide

/-- The cell tree of the base pair 208, words [6, 33]. -/
noncomputable def tree10_9 : Cover.Tree Split :=
  .cert (certificate3833)

theorem tree10_9_ok : checkTree (spec 6 33) [] tree10_9 = true := by
  tree_decide

/-- The cell tree of the base pair 209, words [6, 34]. -/
noncomputable def tree10_10 : Cover.Tree Split :=
  .cert (certificate3834)

theorem tree10_10_ok : checkTree (spec 6 34) [] tree10_10 = true := by
  tree_decide

/-- The cell tree of the base pair 210, words [6, 38]. -/
noncomputable def tree10_11 : Cover.Tree Split :=
  .cert (certificate3835)

theorem tree10_11_ok : checkTree (spec 6 38) [] tree10_11 = true := by
  tree_decide

/-- The cell tree of the base pair 211, words [6, 39]. -/
noncomputable def tree10_12 : Cover.Tree Split :=
  .cert (certificate3836)

theorem tree10_12_ok : checkTree (spec 6 39) [] tree10_12 = true := by
  tree_decide

/-- The base pairs of chunk 10 with their trees. -/
noncomputable def chunk10 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((6, 18), tree10_0),
    ((6, 23), tree10_1),
    ((6, 24), tree10_2),
    ((6, 25), tree10_3),
    ((6, 28), tree10_4),
    ((6, 29), tree10_5),
    ((6, 30), tree10_6),
    ((6, 31), tree10_7),
    ((6, 32), tree10_8),
    ((6, 33), tree10_9),
    ((6, 34), tree10_10),
    ((6, 38), tree10_11),
    ((6, 39), tree10_12)]

theorem chunk10_ok :
    chunk10.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, tree10_0_ok, tree10_1_ok, tree10_2_ok,
      tree10_3_ok, tree10_4_ok, tree10_5_ok, tree10_6_ok, tree10_7_ok, tree10_8_ok, tree10_9_ok,
      tree10_10_ok, tree10_11_ok, tree10_12_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
