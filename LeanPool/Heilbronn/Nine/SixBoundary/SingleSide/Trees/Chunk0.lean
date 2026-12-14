/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block18

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 0

The cell trees of 22 base cases (2459 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 0, words [0, 6] (30 terms). -/
noncomputable def tree0 : Cover.Tree Split :=
  .cert (certificate3081)

theorem tree0_ok : checkTree (spec 0 6) [] tree0 = true := by
  tree_decide

/-- The cell tree of the base case 1, words [0, 7] (3 terms). -/
noncomputable def tree1 : Cover.Tree Split :=
  .cert (certificate3082)

theorem tree1_ok : checkTree (spec 0 7) [] tree1 = true := by
  tree_decide

/-- The cell tree of the base case 2, words [0, 9] (55 terms). -/
noncomputable def tree2 : Cover.Tree Split :=
  .cert (certificate3083)

theorem tree2_ok : checkTree (spec 0 9) [] tree2 = true := by
  tree_decide

/-- The cell tree of the base case 3, words [0, 17] (202 terms). -/
noncomputable def tree3 : Cover.Tree Split :=
  .cert (certificate3084)

theorem tree3_ok : checkTree (spec 0 17) [] tree3 = true := by
  tree_decide

/-- The cell tree of the base case 4, words [0, 18] (224 terms). -/
noncomputable def tree4 : Cover.Tree Split :=
  .cert (certificate3085)

theorem tree4_ok : checkTree (spec 0 18) [] tree4 = true := by
  tree_decide

/-- The cell tree of the base case 5, words [0, 19] (193 terms). -/
noncomputable def tree5 : Cover.Tree Split :=
  .cert (certificate3086)

theorem tree5_ok : checkTree (spec 0 19) [] tree5 = true := by
  tree_decide

/-- The cell tree of the base case 6, words [0, 20] (3 terms). -/
noncomputable def tree6 : Cover.Tree Split :=
  .cert (certificate3087)

theorem tree6_ok : checkTree (spec 0 20) [] tree6 = true := by
  tree_decide

/-- The cell tree of the base case 7, words [0, 21] (3 terms). -/
noncomputable def tree7 : Cover.Tree Split :=
  .cert (certificate3088)

theorem tree7_ok : checkTree (spec 0 21) [] tree7 = true := by
  tree_decide

/-- The cell tree of the base case 8, words [0, 23] (187 terms). -/
noncomputable def tree8 : Cover.Tree Split :=
  .cert (certificate3089)

theorem tree8_ok : checkTree (spec 0 23) [] tree8 = true := by
  tree_decide

/-- The cell tree of the base case 9, words [0, 24] (189 terms). -/
noncomputable def tree9 : Cover.Tree Split :=
  .cert (certificate3090)

theorem tree9_ok : checkTree (spec 0 24) [] tree9 = true := by
  tree_decide

/-- The cell tree of the base case 10, words [0, 26] (111 terms). -/
noncomputable def tree10 : Cover.Tree Split :=
  .cert (certificate3091)

theorem tree10_ok : checkTree (spec 0 26) [] tree10 = true := by
  tree_decide

/-- The cell tree of the base case 11, words [0, 27] (213 terms). -/
noncomputable def tree11 : Cover.Tree Split :=
  .cert (certificate3092)

theorem tree11_ok : checkTree (spec 0 27) [] tree11 = true := by
  tree_decide

/-- The cell tree of the base case 12, words [0, 28] (146 terms). -/
noncomputable def tree12 : Cover.Tree Split :=
  .cert (certificate3093)

theorem tree12_ok : checkTree (spec 0 28) [] tree12 = true := by
  tree_decide

/-- The cell tree of the base case 13, words [0, 29] (146 terms). -/
noncomputable def tree13 : Cover.Tree Split :=
  .cert (certificate3094)

theorem tree13_ok : checkTree (spec 0 29) [] tree13 = true := by
  tree_decide

/-- The cell tree of the base case 14, words [0, 30] (193 terms). -/
noncomputable def tree14 : Cover.Tree Split :=
  .cert (certificate3095)

theorem tree14_ok : checkTree (spec 0 30) [] tree14 = true := by
  tree_decide

/-- The cell tree of the base case 15, words [0, 31] (3 terms). -/
noncomputable def tree15 : Cover.Tree Split :=
  .cert (certificate3096)

theorem tree15_ok : checkTree (spec 0 31) [] tree15 = true := by
  tree_decide

/-- The cell tree of the base case 16, words [0, 32] (3 terms). -/
noncomputable def tree16 : Cover.Tree Split :=
  .cert (certificate3097)

theorem tree16_ok : checkTree (spec 0 32) [] tree16 = true := by
  tree_decide

/-- The cell tree of the base case 17, words [0, 33] (3 terms). -/
noncomputable def tree17 : Cover.Tree Split :=
  .cert (certificate3098)

theorem tree17_ok : checkTree (spec 0 33) [] tree17 = true := by
  tree_decide

/-- The cell tree of the base case 18, words [0, 35] (94 terms). -/
noncomputable def tree18 : Cover.Tree Split :=
  .cert (certificate3099)

theorem tree18_ok : checkTree (spec 0 35) [] tree18 = true := by
  tree_decide

/-- The cell tree of the base case 19, words [0, 36] (166 terms). -/
noncomputable def tree19 : Cover.Tree Split :=
  .cert (certificate3100)

theorem tree19_ok : checkTree (spec 0 36) [] tree19 = true := by
  tree_decide

/-- The cell tree of the base case 20, words [0, 37] (184 terms). -/
noncomputable def tree20 : Cover.Tree Split :=
  .cert (certificate3101)

theorem tree20_ok : checkTree (spec 0 37) [] tree20 = true := by
  tree_decide

/-- The cell tree of the base case 21, words [0, 39] (108 terms). -/
noncomputable def tree21 : Cover.Tree Split :=
  .cert (certificate3102)

theorem tree21_ok : checkTree (spec 0 39) [] tree21 = true := by
  tree_decide

/-- The base cases of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((0, 6), tree0),
    ((0, 7), tree1),
    ((0, 9), tree2),
    ((0, 17), tree3),
    ((0, 18), tree4),
    ((0, 19), tree5),
    ((0, 20), tree6),
    ((0, 21), tree7),
    ((0, 23), tree8),
    ((0, 24), tree9),
    ((0, 26), tree10),
    ((0, 27), tree11),
    ((0, 28), tree12),
    ((0, 29), tree13),
    ((0, 30), tree14),
    ((0, 31), tree15),
    ((0, 32), tree16),
    ((0, 33), tree17),
    ((0, 35), tree18),
    ((0, 36), tree19),
    ((0, 37), tree20),
    ((0, 39), tree21)]

theorem chunk0_ok : ∀ x ∈ chunk0, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree0_ok, tree1_ok, tree2_ok, tree3_ok, tree4_ok, tree5_ok, tree6_ok, tree7_ok, tree8_ok,
      tree9_ok, tree10_ok, tree11_ok, tree12_ok, tree13_ok, tree14_ok, tree15_ok, tree16_ok,
      tree17_ok, tree18_ok, tree19_ok, tree20_ok, tree21_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
