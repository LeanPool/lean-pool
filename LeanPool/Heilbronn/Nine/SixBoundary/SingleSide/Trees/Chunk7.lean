/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block19

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 7

The cell trees of 28 base cases (2473 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 181, words [9, 18] (208 terms). -/
noncomputable def tree181 : Cover.Tree Split :=
  .cert (certificate3262)

theorem tree181_ok : checkTree (spec 9 18) [] tree181 = true := by
  tree_decide

/-- The cell tree of the base case 182, words [9, 19] (14 terms). -/
noncomputable def tree182 : Cover.Tree Split :=
  .cert (certificate3263)

theorem tree182_ok : checkTree (spec 9 19) [] tree182 = true := by
  tree_decide

/-- The cell tree of the base case 183, words [9, 26] (112 terms). -/
noncomputable def tree183 : Cover.Tree Split :=
  .cert (certificate3264)

theorem tree183_ok : checkTree (spec 9 26) [] tree183 = true := by
  tree_decide

/-- The cell tree of the base case 184, words [9, 28] (142 terms). -/
noncomputable def tree184 : Cover.Tree Split :=
  .cert (certificate3265)

theorem tree184_ok : checkTree (spec 9 28) [] tree184 = true := by
  tree_decide

/-- The cell tree of the base case 185, words [9, 35] (12 terms). -/
noncomputable def tree185 : Cover.Tree Split :=
  .cert (certificate3266)

theorem tree185_ok : checkTree (spec 9 35) [] tree185 = true := by
  tree_decide

/-- The cell tree of the base case 186, words [9, 39] (12 terms). -/
noncomputable def tree186 : Cover.Tree Split :=
  .cert (certificate3267)

theorem tree186_ok : checkTree (spec 9 39) [] tree186 = true := by
  tree_decide

/-- The cell tree of the base case 187, words [10, 3] (14 terms). -/
noncomputable def tree187 : Cover.Tree Split :=
  .cert (certificate3268)

theorem tree187_ok : checkTree (spec 10 3) [] tree187 = true := by
  tree_decide

/-- The cell tree of the base case 188, words [10, 4] (14 terms). -/
noncomputable def tree188 : Cover.Tree Split :=
  .cert (certificate3269)

theorem tree188_ok : checkTree (spec 10 4) [] tree188 = true := by
  tree_decide

/-- The cell tree of the base case 189, words [10, 6] (14 terms). -/
noncomputable def tree189 : Cover.Tree Split :=
  .cert (certificate3270)

theorem tree189_ok : checkTree (spec 10 6) [] tree189 = true := by
  tree_decide

/-- The cell tree of the base case 190, words [10, 7] (14 terms). -/
noncomputable def tree190 : Cover.Tree Split :=
  .cert (certificate3271)

theorem tree190_ok : checkTree (spec 10 7) [] tree190 = true := by
  tree_decide

/-- The cell tree of the base case 191, words [10, 9] (14 terms). -/
noncomputable def tree191 : Cover.Tree Split :=
  .cert (certificate3272)

theorem tree191_ok : checkTree (spec 10 9) [] tree191 = true := by
  tree_decide

/-- The cell tree of the base case 192, words [10, 11] (150 terms). -/
noncomputable def tree192 : Cover.Tree Split :=
  .cert (certificate3273)

theorem tree192_ok : checkTree (spec 10 11) [] tree192 = true := by
  tree_decide

/-- The cell tree of the base case 193, words [10, 12] (170 terms). -/
noncomputable def tree193 : Cover.Tree Split :=
  .cert (certificate3274)

theorem tree193_ok : checkTree (spec 10 12) [] tree193 = true := by
  tree_decide

/-- The cell tree of the base case 194, words [10, 13] (211 terms). -/
noncomputable def tree194 : Cover.Tree Split :=
  .cert (certificate3275)

theorem tree194_ok : checkTree (spec 10 13) [] tree194 = true := by
  tree_decide

/-- The cell tree of the base case 195, words [10, 14] (96 terms). -/
noncomputable def tree195 : Cover.Tree Split :=
  .cert (certificate3276)

theorem tree195_ok : checkTree (spec 10 14) [] tree195 = true := by
  tree_decide

/-- The cell tree of the base case 196, words [10, 15] (198 terms). -/
noncomputable def tree196 : Cover.Tree Split :=
  .cert (certificate3277)

theorem tree196_ok : checkTree (spec 10 15) [] tree196 = true := by
  tree_decide

/-- The cell tree of the base case 197, words [10, 17] (73 terms). -/
noncomputable def tree197 : Cover.Tree Split :=
  .cert (certificate3278)

theorem tree197_ok : checkTree (spec 10 17) [] tree197 = true := by
  tree_decide

/-- The cell tree of the base case 198, words [10, 18] (62 terms). -/
noncomputable def tree198 : Cover.Tree Split :=
  .cert (certificate3279)

theorem tree198_ok : checkTree (spec 10 18) [] tree198 = true := by
  tree_decide

/-- The cell tree of the base case 199, words [10, 19] (14 terms). -/
noncomputable def tree199 : Cover.Tree Split :=
  .cert (certificate3280)

theorem tree199_ok : checkTree (spec 10 19) [] tree199 = true := by
  tree_decide

/-- The cell tree of the base case 200, words [10, 20] (63 terms). -/
noncomputable def tree200 : Cover.Tree Split :=
  .cert (certificate3281)

theorem tree200_ok : checkTree (spec 10 20) [] tree200 = true := by
  tree_decide

/-- The cell tree of the base case 201, words [10, 21] (77 terms). -/
noncomputable def tree201 : Cover.Tree Split :=
  .cert (certificate3282)

theorem tree201_ok : checkTree (spec 10 21) [] tree201 = true := by
  tree_decide

/-- The cell tree of the base case 202, words [10, 23] (51 terms). -/
noncomputable def tree202 : Cover.Tree Split :=
  .cert (certificate3283)

theorem tree202_ok : checkTree (spec 10 23) [] tree202 = true := by
  tree_decide

/-- The cell tree of the base case 203, words [10, 24] (40 terms). -/
noncomputable def tree203 : Cover.Tree Split :=
  .cert (certificate3284)

theorem tree203_ok : checkTree (spec 10 24) [] tree203 = true := by
  tree_decide

/-- The cell tree of the base case 204, words [10, 26] (96 terms). -/
noncomputable def tree204 : Cover.Tree Split :=
  .cert (certificate3285)

theorem tree204_ok : checkTree (spec 10 26) [] tree204 = true := by
  tree_decide

/-- The cell tree of the base case 205, words [10, 27] (203 terms). -/
noncomputable def tree205 : Cover.Tree Split :=
  .cert (certificate3286)

theorem tree205_ok : checkTree (spec 10 27) [] tree205 = true := by
  tree_decide

/-- The cell tree of the base case 206, words [10, 28] (47 terms). -/
noncomputable def tree206 : Cover.Tree Split :=
  .cert (certificate3287)

theorem tree206_ok : checkTree (spec 10 28) [] tree206 = true := by
  tree_decide

/-- The cell tree of the base case 207, words [10, 29] (179 terms). -/
noncomputable def tree207 : Cover.Tree Split :=
  .cert (certificate3288)

theorem tree207_ok : checkTree (spec 10 29) [] tree207 = true := by
  tree_decide

/-- The cell tree of the base case 208, words [10, 30] (173 terms). -/
noncomputable def tree208 : Cover.Tree Split :=
  .cert (certificate3289)

theorem tree208_ok : checkTree (spec 10 30) [] tree208 = true := by
  tree_decide

/-- The base cases of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((9, 18), tree181),
    ((9, 19), tree182),
    ((9, 26), tree183),
    ((9, 28), tree184),
    ((9, 35), tree185),
    ((9, 39), tree186),
    ((10, 3), tree187),
    ((10, 4), tree188),
    ((10, 6), tree189),
    ((10, 7), tree190),
    ((10, 9), tree191),
    ((10, 11), tree192),
    ((10, 12), tree193),
    ((10, 13), tree194),
    ((10, 14), tree195),
    ((10, 15), tree196),
    ((10, 17), tree197),
    ((10, 18), tree198),
    ((10, 19), tree199),
    ((10, 20), tree200),
    ((10, 21), tree201),
    ((10, 23), tree202),
    ((10, 24), tree203),
    ((10, 26), tree204),
    ((10, 27), tree205),
    ((10, 28), tree206),
    ((10, 29), tree207),
    ((10, 30), tree208)]

theorem chunk7_ok : ∀ x ∈ chunk7, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree181_ok, tree182_ok, tree183_ok, tree184_ok, tree185_ok, tree186_ok, tree187_ok,
      tree188_ok, tree189_ok, tree190_ok, tree191_ok, tree192_ok, tree193_ok, tree194_ok,
      tree195_ok, tree196_ok, tree197_ok, tree198_ok, tree199_ok, tree200_ok, tree201_ok,
      tree202_ok, tree203_ok, tree204_ok, tree205_ok, tree206_ok, tree207_ok, tree208_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
