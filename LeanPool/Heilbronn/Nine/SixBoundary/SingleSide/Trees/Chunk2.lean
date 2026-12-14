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

/-! # Single-side cover, chunk 2

The cell trees of 21 base cases (2499 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 53, words [1, 40] (155 terms). -/
noncomputable def tree53 : Cover.Tree Split :=
  .cert (certificate3134)

theorem tree53_ok : checkTree (spec 1 40) [] tree53 = true := by
  tree_decide

/-- The cell tree of the base case 54, words [1, 41] (203 terms). -/
noncomputable def tree54 : Cover.Tree Split :=
  .cert (certificate3135)

theorem tree54_ok : checkTree (spec 1 41) [] tree54 = true := by
  tree_decide

/-- The cell tree of the base case 55, words [2, 3] (135 terms). -/
noncomputable def tree55 : Cover.Tree Split :=
  .cert (certificate3136)

theorem tree55_ok : checkTree (spec 2 3) [] tree55 = true := by
  tree_decide

/-- The cell tree of the base case 56, words [2, 4] (51 terms). -/
noncomputable def tree56 : Cover.Tree Split :=
  .cert (certificate3137)

theorem tree56_ok : checkTree (spec 2 4) [] tree56 = true := by
  tree_decide

/-- The cell tree of the base case 57, words [2, 6] (144 terms). -/
noncomputable def tree57 : Cover.Tree Split :=
  .cert (certificate3138)

theorem tree57_ok : checkTree (spec 2 6) [] tree57 = true := by
  tree_decide

/-- The cell tree of the base case 58, words [2, 7] (29 terms). -/
noncomputable def tree58 : Cover.Tree Split :=
  .cert (certificate3139)

theorem tree58_ok : checkTree (spec 2 7) [] tree58 = true := by
  tree_decide

/-- The cell tree of the base case 59, words [2, 9] (43 terms). -/
noncomputable def tree59 : Cover.Tree Split :=
  .cert (certificate3140)

theorem tree59_ok : checkTree (spec 2 9) [] tree59 = true := by
  tree_decide

/-- The cell tree of the base case 60, words [2, 11] (164 terms). -/
noncomputable def tree60 : Cover.Tree Split :=
  .cert (certificate3141)

theorem tree60_ok : checkTree (spec 2 11) [] tree60 = true := by
  tree_decide

/-- The cell tree of the base case 61, words [2, 12] (165 terms). -/
noncomputable def tree61 : Cover.Tree Split :=
  .cert (certificate3142)

theorem tree61_ok : checkTree (spec 2 12) [] tree61 = true := by
  tree_decide

/-- The cell tree of the base case 62, words [2, 13] (179 terms). -/
noncomputable def tree62 : Cover.Tree Split :=
  .cert (certificate3143)

theorem tree62_ok : checkTree (spec 2 13) [] tree62 = true := by
  tree_decide

/-- The cell tree of the base case 63, words [2, 14] (168 terms). -/
noncomputable def tree63 : Cover.Tree Split :=
  .cert (certificate3144)

theorem tree63_ok : checkTree (spec 2 14) [] tree63 = true := by
  tree_decide

/-- The cell tree of the base case 64, words [2, 15] (177 terms). -/
noncomputable def tree64 : Cover.Tree Split :=
  .cert (certificate3145)

theorem tree64_ok : checkTree (spec 2 15) [] tree64 = true := by
  tree_decide

/-- The cell tree of the base case 65, words [2, 17] (145 terms). -/
noncomputable def tree65 : Cover.Tree Split :=
  .cert (certificate3146)

theorem tree65_ok : checkTree (spec 2 17) [] tree65 = true := by
  tree_decide

/-- The cell tree of the base case 66, words [2, 18] (174 terms). -/
noncomputable def tree66 : Cover.Tree Split :=
  .cert (certificate3147)

theorem tree66_ok : checkTree (spec 2 18) [] tree66 = true := by
  tree_decide

/-- The cell tree of the base case 67, words [2, 19] (19 terms). -/
noncomputable def tree67 : Cover.Tree Split :=
  .cert (certificate3148)

theorem tree67_ok : checkTree (spec 2 19) [] tree67 = true := by
  tree_decide

/-- The cell tree of the base case 68, words [2, 20] (181 terms). -/
noncomputable def tree68 : Cover.Tree Split :=
  .cert (certificate3149)

theorem tree68_ok : checkTree (spec 2 20) [] tree68 = true := by
  tree_decide

/-- The cell tree of the base case 69, words [2, 21] (68 terms). -/
noncomputable def tree69 : Cover.Tree Split :=
  .cert (certificate3150)

theorem tree69_ok : checkTree (spec 2 21) [] tree69 = true := by
  tree_decide

/-- The cell tree of the base case 70, words [2, 23] (42 terms). -/
noncomputable def tree70 : Cover.Tree Split :=
  .cert (certificate3151)

theorem tree70_ok : checkTree (spec 2 23) [] tree70 = true := by
  tree_decide

/-- The cell tree of the base case 71, words [2, 24] (42 terms). -/
noncomputable def tree71 : Cover.Tree Split :=
  .cert (certificate3152)

theorem tree71_ok : checkTree (spec 2 24) [] tree71 = true := by
  tree_decide

/-- The cell tree of the base case 72, words [2, 26] (100 terms). -/
noncomputable def tree72 : Cover.Tree Split :=
  .cert (certificate3153)

theorem tree72_ok : checkTree (spec 2 26) [] tree72 = true := by
  tree_decide

/-- The cell tree of the base case 73, words [2, 27] (115 terms). -/
noncomputable def tree73 : Cover.Tree Split :=
  .cert (certificate3154)

theorem tree73_ok : checkTree (spec 2 27) [] tree73 = true := by
  tree_decide

/-- The base cases of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((1, 40), tree53),
    ((1, 41), tree54),
    ((2, 3), tree55),
    ((2, 4), tree56),
    ((2, 6), tree57),
    ((2, 7), tree58),
    ((2, 9), tree59),
    ((2, 11), tree60),
    ((2, 12), tree61),
    ((2, 13), tree62),
    ((2, 14), tree63),
    ((2, 15), tree64),
    ((2, 17), tree65),
    ((2, 18), tree66),
    ((2, 19), tree67),
    ((2, 20), tree68),
    ((2, 21), tree69),
    ((2, 23), tree70),
    ((2, 24), tree71),
    ((2, 26), tree72),
    ((2, 27), tree73)]

theorem chunk2_ok : ∀ x ∈ chunk2, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree53_ok, tree54_ok, tree55_ok, tree56_ok, tree57_ok, tree58_ok, tree59_ok, tree60_ok,
      tree61_ok, tree62_ok, tree63_ok, tree64_ok, tree65_ok, tree66_ok, tree67_ok, tree68_ok,
      tree69_ok, tree70_ok, tree71_ok, tree72_ok, tree73_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
