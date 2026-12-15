/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree45 : Cover.Tree Split :=
  .cert (certificate3638)

theorem tree1_0_ok : checkTree (spec 0 28) [] coverTree45 = true := by
  tree_decide

/-- The cell tree of the base pair 15, words [0, 29]. -/
noncomputable def coverTree48 : Cover.Tree Split :=
  .cert (certificate3639)

theorem tree1_1_ok : checkTree (spec 0 29) [] coverTree48 = true := by
  tree_decide

/-- The cell tree of the base pair 16, words [0, 31]. -/
noncomputable def coverTree50 : Cover.Tree Split :=
  .cert (certificate3640)

theorem tree1_2_ok : checkTree (spec 0 31) [] coverTree50 = true := by
  tree_decide

/-- The cell tree of the base pair 17, words [0, 32]. -/
noncomputable def coverTree51 : Cover.Tree Split :=
  .cert (certificate3641)

theorem tree1_3_ok : checkTree (spec 0 32) [] coverTree51 = true := by
  tree_decide

/-- The cell tree of the base pair 18, words [0, 35]. -/
noncomputable def coverTree52 : Cover.Tree Split :=
  .cert (certificate3642)

theorem tree1_4_ok : checkTree (spec 0 35) [] coverTree52 = true := by
  tree_decide

/-- The cell tree of the base pair 19, words [0, 36]. -/
noncomputable def coverTree53 : Cover.Tree Split :=
  .cert (certificate3643)

theorem tree1_5_ok : checkTree (spec 0 36) [] coverTree53 = true := by
  tree_decide

/-- The cell tree of the base pair 20, words [0, 37]. -/
noncomputable def coverTree54 : Cover.Tree Split :=
  .cert (certificate3644)

theorem tree1_6_ok : checkTree (spec 0 37) [] coverTree54 = true := by
  tree_decide

/-- The cell tree of the base pair 21, words [0, 38]. -/
noncomputable def coverTree55 : Cover.Tree Split :=
  .cert (certificate3645)

theorem tree1_7_ok : checkTree (spec 0 38) [] coverTree55 = true := by
  tree_decide

/-- The cell tree of the base pair 22, words [0, 39]. -/
noncomputable def coverTree56 : Cover.Tree Split :=
  .cert (certificate3646)

theorem tree1_8_ok : checkTree (spec 0 39) [] coverTree56 = true := by
  tree_decide

/-- The cell tree of the base pair 23, words [0, 40]. -/
noncomputable def coverTree57 : Cover.Tree Split :=
  .cert (certificate3647)

theorem tree1_9_ok : checkTree (spec 0 40) [] coverTree57 = true := by
  tree_decide

/-- The cell tree of the base pair 24, words [0, 42]. -/
noncomputable def coverTree58 : Cover.Tree Split :=
  .cert (certificate3648)

theorem tree1_10_ok : checkTree (spec 0 42) [] coverTree58 = true := by
  tree_decide

/-- The cell tree of the base pair 25, words [0, 43]. -/
noncomputable def coverTree59 : Cover.Tree Split :=
  .cert (certificate3649)

theorem tree1_11_ok : checkTree (spec 0 43) [] coverTree59 = true := by
  tree_decide

/-- The cell tree of the base pair 26, words [0, 44]. -/
noncomputable def coverTree60 : Cover.Tree Split :=
  .cert (certificate3650)

theorem tree1_12_ok : checkTree (spec 0 44) [] coverTree60 = true := by
  tree_decide

/-- The cell tree of the base pair 27, words [0, 47]. -/
noncomputable def coverTree61 : Cover.Tree Split :=
  .cert (certificate3651)

theorem tree1_13_ok : checkTree (spec 0 47) [] coverTree61 = true := by
  tree_decide

/-- The cell tree of the base pair 28, words [0, 48]. -/
noncomputable def coverTree62 : Cover.Tree Split :=
  .cert (certificate3652)

theorem tree1_14_ok : checkTree (spec 0 48) [] coverTree62 = true := by
  tree_decide

/-- The cell tree of the base pair 29, words [0, 49]. -/
noncomputable def coverTree63 : Cover.Tree Split :=
  .cert (certificate3653)

theorem tree1_15_ok : checkTree (spec 0 49) [] coverTree63 = true := by
  tree_decide

/-- The base pairs of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((0, 28), coverTree45),
    ((0, 29), coverTree48),
    ((0, 31), coverTree50),
    ((0, 32), coverTree51),
    ((0, 35), coverTree52),
    ((0, 36), coverTree53),
    ((0, 37), coverTree54),
    ((0, 38), coverTree55),
    ((0, 39), coverTree56),
    ((0, 40), coverTree57),
    ((0, 42), coverTree58),
    ((0, 43), coverTree59),
    ((0, 44), coverTree60),
    ((0, 47), coverTree61),
    ((0, 48), coverTree62),
    ((0, 49), coverTree63)]

theorem chunk1_ok :
    chunk1.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk1, List.all_cons, List.all_nil, tree1_0_ok, tree1_1_ok, tree1_2_ok, tree1_3_ok,
      tree1_4_ok, tree1_5_ok, tree1_6_ok, tree1_7_ok, tree1_8_ok, tree1_9_ok, tree1_10_ok,
      tree1_11_ok, tree1_12_ok, tree1_13_ok, tree1_14_ok, tree1_15_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
