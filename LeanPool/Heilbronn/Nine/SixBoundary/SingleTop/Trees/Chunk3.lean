/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree120 : Cover.Tree Split :=
  .cert (certificate3673)

theorem tree3_0_ok : checkTree (spec 1 31) [] coverTree120 = true := by
  tree_decide

/-- The cell tree of the base pair 50, words [1, 32]. -/
noncomputable def coverTree121 : Cover.Tree Split :=
  .cert (certificate3674)

theorem tree3_1_ok : checkTree (spec 1 32) [] coverTree121 = true := by
  tree_decide

/-- The cell tree of the base pair 51, words [1, 35]. -/
noncomputable def coverTree122 : Cover.Tree Split :=
  .cert (certificate3675)

theorem tree3_2_ok : checkTree (spec 1 35) [] coverTree122 = true := by
  tree_decide

/-- The cell tree of the base pair 52, words [1, 36]. -/
noncomputable def coverTree123 : Cover.Tree Split :=
  .cert (certificate3676)

theorem tree3_3_ok : checkTree (spec 1 36) [] coverTree123 = true := by
  tree_decide

/-- The cell tree of the base pair 53, words [1, 37]. -/
noncomputable def coverTree124 : Cover.Tree Split :=
  .cert (certificate3677)

theorem tree3_4_ok : checkTree (spec 1 37) [] coverTree124 = true := by
  tree_decide

/-- The cell tree of the base pair 54, words [1, 38]. -/
noncomputable def coverTree125 : Cover.Tree Split :=
  .cert (certificate3678)

theorem tree3_5_ok : checkTree (spec 1 38) [] coverTree125 = true := by
  tree_decide

/-- The cell tree of the base pair 55, words [1, 39]. -/
noncomputable def coverTree126 : Cover.Tree Split :=
  .cert (certificate3679)

theorem tree3_6_ok : checkTree (spec 1 39) [] coverTree126 = true := by
  tree_decide

/-- The cell tree of the base pair 56, words [1, 40]. -/
noncomputable def coverTree127 : Cover.Tree Split :=
  .cert (certificate3680)

theorem tree3_7_ok : checkTree (spec 1 40) [] coverTree127 = true := by
  tree_decide

/-- The cell tree of the base pair 57, words [1, 42]. -/
noncomputable def coverTree128 : Cover.Tree Split :=
  .cert (certificate3681)

theorem tree3_8_ok : checkTree (spec 1 42) [] coverTree128 = true := by
  tree_decide

/-- The cell tree of the base pair 58, words [1, 43]. -/
noncomputable def coverTree129 : Cover.Tree Split :=
  .cert (certificate3682)

theorem tree3_9_ok : checkTree (spec 1 43) [] coverTree129 = true := by
  tree_decide

/-- The cell tree of the base pair 59, words [1, 44]. -/
noncomputable def coverTree130 : Cover.Tree Split :=
  .cert (certificate3683)

theorem tree3_10_ok : checkTree (spec 1 44) [] coverTree130 = true := by
  tree_decide

/-- The cell tree of the base pair 60, words [1, 47]. -/
noncomputable def coverTree131 : Cover.Tree Split :=
  .cert (certificate3684)

theorem tree3_11_ok : checkTree (spec 1 47) [] coverTree131 = true := by
  tree_decide

/-- The cell tree of the base pair 61, words [1, 48]. -/
noncomputable def coverTree132 : Cover.Tree Split :=
  .cert (certificate3685)

theorem tree3_12_ok : checkTree (spec 1 48) [] coverTree132 = true := by
  tree_decide

/-- The cell tree of the base pair 62, words [1, 49]. -/
noncomputable def coverTree133 : Cover.Tree Split :=
  .cert (certificate3686)

theorem tree3_13_ok : checkTree (spec 1 49) [] coverTree133 = true := by
  tree_decide

/-- The cell tree of the base pair 63, words [2, 5]. -/
noncomputable def coverTree134 : Cover.Tree Split :=
  .cert (certificate3687)

theorem tree3_14_ok : checkTree (spec 2 5) [] coverTree134 = true := by
  tree_decide

/-- The base pairs of chunk 3 with their trees. -/
noncomputable def chunk3 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((1, 31), coverTree120),
    ((1, 32), coverTree121),
    ((1, 35), coverTree122),
    ((1, 36), coverTree123),
    ((1, 37), coverTree124),
    ((1, 38), coverTree125),
    ((1, 39), coverTree126),
    ((1, 40), coverTree127),
    ((1, 42), coverTree128),
    ((1, 43), coverTree129),
    ((1, 44), coverTree130),
    ((1, 47), coverTree131),
    ((1, 48), coverTree132),
    ((1, 49), coverTree133),
    ((2, 5), coverTree134)]

theorem chunk3_ok :
    chunk3.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk3, List.all_cons, List.all_nil, tree3_0_ok, tree3_1_ok, tree3_2_ok, tree3_3_ok,
      tree3_4_ok, tree3_5_ok, tree3_6_ok, tree3_7_ok, tree3_8_ok, tree3_9_ok, tree3_10_ok,
      tree3_11_ok, tree3_12_ok, tree3_13_ok, tree3_14_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
