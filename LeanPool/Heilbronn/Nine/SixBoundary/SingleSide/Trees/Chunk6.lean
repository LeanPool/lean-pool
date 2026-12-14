/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block18
public import LeanPool.Heilbronn.Nine.CertificateData.Block19

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 6

The cell trees of 28 base cases (2483 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 153, words [8, 13] (209 terms). -/
noncomputable def tree153 : Cover.Tree Split :=
  .cert (certificate3234)

theorem tree153_ok : checkTree (spec 8 13) [] tree153 = true := by
  tree_decide

/-- The cell tree of the base case 154, words [8, 14] (3 terms). -/
noncomputable def tree154 : Cover.Tree Split :=
  .cert (certificate3235)

theorem tree154_ok : checkTree (spec 8 14) [] tree154 = true := by
  tree_decide

/-- The cell tree of the base case 155, words [8, 15] (3 terms). -/
noncomputable def tree155 : Cover.Tree Split :=
  .cert (certificate3236)

theorem tree155_ok : checkTree (spec 8 15) [] tree155 = true := by
  tree_decide

/-- The cell tree of the base case 156, words [8, 17] (9 terms). -/
noncomputable def tree156 : Cover.Tree Split :=
  .cert (certificate3237)

theorem tree156_ok : checkTree (spec 8 17) [] tree156 = true := by
  tree_decide

/-- The cell tree of the base case 157, words [8, 18] (9 terms). -/
noncomputable def tree157 : Cover.Tree Split :=
  .cert (certificate3238)

theorem tree157_ok : checkTree (spec 8 18) [] tree157 = true := by
  tree_decide

/-- The cell tree of the base case 158, words [8, 19] (9 terms). -/
noncomputable def tree158 : Cover.Tree Split :=
  .cert (certificate3239)

theorem tree158_ok : checkTree (spec 8 19) [] tree158 = true := by
  tree_decide

/-- The cell tree of the base case 159, words [8, 20] (3 terms). -/
noncomputable def tree159 : Cover.Tree Split :=
  .cert (certificate3240)

theorem tree159_ok : checkTree (spec 8 20) [] tree159 = true := by
  tree_decide

/-- The cell tree of the base case 160, words [8, 21] (3 terms). -/
noncomputable def tree160 : Cover.Tree Split :=
  .cert (certificate3241)

theorem tree160_ok : checkTree (spec 8 21) [] tree160 = true := by
  tree_decide

/-- The cell tree of the base case 161, words [8, 23] (60 terms). -/
noncomputable def tree161 : Cover.Tree Split :=
  .cert (certificate3242)

theorem tree161_ok : checkTree (spec 8 23) [] tree161 = true := by
  tree_decide

/-- The cell tree of the base case 162, words [8, 24] (60 terms). -/
noncomputable def tree162 : Cover.Tree Split :=
  .cert (certificate3243)

theorem tree162_ok : checkTree (spec 8 24) [] tree162 = true := by
  tree_decide

/-- The cell tree of the base case 163, words [8, 26] (42 terms). -/
noncomputable def tree163 : Cover.Tree Split :=
  .cert (certificate3244)

theorem tree163_ok : checkTree (spec 8 26) [] tree163 = true := by
  tree_decide

/-- The cell tree of the base case 164, words [8, 27] (162 terms). -/
noncomputable def tree164 : Cover.Tree Split :=
  .cert (certificate3245)

theorem tree164_ok : checkTree (spec 8 27) [] tree164 = true := by
  tree_decide

/-- The cell tree of the base case 165, words [8, 28] (66 terms). -/
noncomputable def tree165 : Cover.Tree Split :=
  .cert (certificate3246)

theorem tree165_ok : checkTree (spec 8 28) [] tree165 = true := by
  tree_decide

/-- The cell tree of the base case 166, words [8, 29] (123 terms). -/
noncomputable def tree166 : Cover.Tree Split :=
  .cert (certificate3247)

theorem tree166_ok : checkTree (spec 8 29) [] tree166 = true := by
  tree_decide

/-- The cell tree of the base case 167, words [8, 30] (175 terms). -/
noncomputable def tree167 : Cover.Tree Split :=
  .cert (certificate3248)

theorem tree167_ok : checkTree (spec 8 30) [] tree167 = true := by
  tree_decide

/-- The cell tree of the base case 168, words [8, 31] (3 terms). -/
noncomputable def tree168 : Cover.Tree Split :=
  .cert (certificate3249)

theorem tree168_ok : checkTree (spec 8 31) [] tree168 = true := by
  tree_decide

/-- The cell tree of the base case 169, words [8, 32] (3 terms). -/
noncomputable def tree169 : Cover.Tree Split :=
  .cert (certificate3250)

theorem tree169_ok : checkTree (spec 8 32) [] tree169 = true := by
  tree_decide

/-- The cell tree of the base case 170, words [8, 33] (3 terms). -/
noncomputable def tree170 : Cover.Tree Split :=
  .cert (certificate3251)

theorem tree170_ok : checkTree (spec 8 33) [] tree170 = true := by
  tree_decide

/-- The cell tree of the base case 171, words [8, 35] (115 terms). -/
noncomputable def tree171 : Cover.Tree Split :=
  .cert (certificate3252)

theorem tree171_ok : checkTree (spec 8 35) [] tree171 = true := by
  tree_decide

/-- The cell tree of the base case 172, words [8, 36] (156 terms). -/
noncomputable def tree172 : Cover.Tree Split :=
  .cert (certificate3253)

theorem tree172_ok : checkTree (spec 8 36) [] tree172 = true := by
  tree_decide

/-- The cell tree of the base case 173, words [8, 37] (186 terms). -/
noncomputable def tree173 : Cover.Tree Split :=
  .cert (certificate3254)

theorem tree173_ok : checkTree (spec 8 37) [] tree173 = true := by
  tree_decide

/-- The cell tree of the base case 174, words [8, 39] (166 terms). -/
noncomputable def tree174 : Cover.Tree Split :=
  .cert (certificate3255)

theorem tree174_ok : checkTree (spec 8 39) [] tree174 = true := by
  tree_decide

/-- The cell tree of the base case 175, words [8, 40] (205 terms). -/
noncomputable def tree175 : Cover.Tree Split :=
  .cert (certificate3256)

theorem tree175_ok : checkTree (spec 8 40) [] tree175 = true := by
  tree_decide

/-- The cell tree of the base case 176, words [8, 41] (208 terms). -/
noncomputable def tree176 : Cover.Tree Split :=
  .cert (certificate3257)

theorem tree176_ok : checkTree (spec 8 41) [] tree176 = true := by
  tree_decide

/-- The cell tree of the base case 177, words [9, 11] (114 terms). -/
noncomputable def tree177 : Cover.Tree Split :=
  .cert (certificate3258)

theorem tree177_ok : checkTree (spec 9 11) [] tree177 = true := by
  tree_decide

/-- The cell tree of the base case 178, words [9, 12] (157 terms). -/
noncomputable def tree178 : Cover.Tree Split :=
  .cert (certificate3259)

theorem tree178_ok : checkTree (spec 9 12) [] tree178 = true := by
  tree_decide

/-- The cell tree of the base case 179, words [9, 13] (89 terms). -/
noncomputable def tree179 : Cover.Tree Split :=
  .cert (certificate3260)

theorem tree179_ok : checkTree (spec 9 13) [] tree179 = true := by
  tree_decide

/-- The cell tree of the base case 180, words [9, 17] (142 terms). -/
noncomputable def tree180 : Cover.Tree Split :=
  .cert (certificate3261)

theorem tree180_ok : checkTree (spec 9 17) [] tree180 = true := by
  tree_decide

/-- The base cases of chunk 6 with their trees. -/
noncomputable def chunk6 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((8, 13), tree153),
    ((8, 14), tree154),
    ((8, 15), tree155),
    ((8, 17), tree156),
    ((8, 18), tree157),
    ((8, 19), tree158),
    ((8, 20), tree159),
    ((8, 21), tree160),
    ((8, 23), tree161),
    ((8, 24), tree162),
    ((8, 26), tree163),
    ((8, 27), tree164),
    ((8, 28), tree165),
    ((8, 29), tree166),
    ((8, 30), tree167),
    ((8, 31), tree168),
    ((8, 32), tree169),
    ((8, 33), tree170),
    ((8, 35), tree171),
    ((8, 36), tree172),
    ((8, 37), tree173),
    ((8, 39), tree174),
    ((8, 40), tree175),
    ((8, 41), tree176),
    ((9, 11), tree177),
    ((9, 12), tree178),
    ((9, 13), tree179),
    ((9, 17), tree180)]

theorem chunk6_ok : ∀ x ∈ chunk6, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree153_ok, tree154_ok, tree155_ok, tree156_ok, tree157_ok, tree158_ok, tree159_ok,
      tree160_ok, tree161_ok, tree162_ok, tree163_ok, tree164_ok, tree165_ok, tree166_ok,
      tree167_ok, tree168_ok, tree169_ok, tree170_ok, tree171_ok, tree172_ok, tree173_ok,
      tree174_ok, tree175_ok, tree176_ok, tree177_ok, tree178_ok, tree179_ok, tree180_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
