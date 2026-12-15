/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree361 : Cover.Tree Split :=
  .cert (certificate3824)

theorem tree10_0_ok : checkTree (spec 6 18) [] coverTree361 = true := by
  tree_decide

/-- The cell tree of the base pair 200, words [6, 23]. -/
noncomputable def coverTree364 : Cover.Tree Split :=
  .cert (certificate3825)

theorem tree10_1_ok : checkTree (spec 6 23) [] coverTree364 = true := by
  tree_decide

/-- The cell tree of the base pair 201, words [6, 24]. -/
noncomputable def coverTree368 : Cover.Tree Split :=
  .cert (certificate3826)

theorem tree10_2_ok : checkTree (spec 6 24) [] coverTree368 = true := by
  tree_decide

/-- The cell tree of the base pair 202, words [6, 25]. -/
noncomputable def coverTree369 : Cover.Tree Split :=
  .cert (certificate3827)

theorem tree10_3_ok : checkTree (spec 6 25) [] coverTree369 = true := by
  tree_decide

/-- The cell tree of the base pair 203, words [6, 28]. -/
noncomputable def coverTree370 : Cover.Tree Split :=
  .cert (certificate3828)

theorem tree10_4_ok : checkTree (spec 6 28) [] coverTree370 = true := by
  tree_decide

/-- The cell tree of the base pair 204, words [6, 29]. -/
noncomputable def coverTree371 : Cover.Tree Split :=
  .cert (certificate3829)

theorem tree10_5_ok : checkTree (spec 6 29) [] coverTree371 = true := by
  tree_decide

/-- The cell tree of the base pair 205, words [6, 30]. -/
noncomputable def coverTree372 : Cover.Tree Split :=
  .cert (certificate3830)

theorem tree10_6_ok : checkTree (spec 6 30) [] coverTree372 = true := by
  tree_decide

/-- The cell tree of the base pair 206, words [6, 31]. -/
noncomputable def coverTree373 : Cover.Tree Split :=
  .cert (certificate3831)

theorem tree10_7_ok : checkTree (spec 6 31) [] coverTree373 = true := by
  tree_decide

/-- The cell tree of the base pair 207, words [6, 32]. -/
noncomputable def coverTree374 : Cover.Tree Split :=
  .cert (certificate3832)

theorem tree10_8_ok : checkTree (spec 6 32) [] coverTree374 = true := by
  tree_decide

/-- The cell tree of the base pair 208, words [6, 33]. -/
noncomputable def coverTree375 : Cover.Tree Split :=
  .cert (certificate3833)

theorem tree10_9_ok : checkTree (spec 6 33) [] coverTree375 = true := by
  tree_decide

/-- The cell tree of the base pair 209, words [6, 34]. -/
noncomputable def coverTree376 : Cover.Tree Split :=
  .cert (certificate3834)

theorem tree10_10_ok : checkTree (spec 6 34) [] coverTree376 = true := by
  tree_decide

/-- The cell tree of the base pair 210, words [6, 38]. -/
noncomputable def coverTree377 : Cover.Tree Split :=
  .cert (certificate3835)

theorem tree10_11_ok : checkTree (spec 6 38) [] coverTree377 = true := by
  tree_decide

/-- The cell tree of the base pair 211, words [6, 39]. -/
noncomputable def coverTree378 : Cover.Tree Split :=
  .cert (certificate3836)

theorem tree10_12_ok : checkTree (spec 6 39) [] coverTree378 = true := by
  tree_decide

/-- The base pairs of chunk 10 with their trees. -/
noncomputable def chunk10 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((6, 18), coverTree361),
    ((6, 23), coverTree364),
    ((6, 24), coverTree368),
    ((6, 25), coverTree369),
    ((6, 28), coverTree370),
    ((6, 29), coverTree371),
    ((6, 30), coverTree372),
    ((6, 31), coverTree373),
    ((6, 32), coverTree374),
    ((6, 33), coverTree375),
    ((6, 34), coverTree376),
    ((6, 38), coverTree377),
    ((6, 39), coverTree378)]

theorem chunk10_ok :
    chunk10.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, tree10_0_ok, tree10_1_ok, tree10_2_ok,
      tree10_3_ok, tree10_4_ok, tree10_5_ok, tree10_6_ok, tree10_7_ok, tree10_8_ok, tree10_9_ok,
      tree10_10_ok, tree10_11_ok, tree10_12_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
