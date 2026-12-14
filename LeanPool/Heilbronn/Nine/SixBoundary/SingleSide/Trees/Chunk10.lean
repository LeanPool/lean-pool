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

/-! # Single-side cover, chunk 10

The cell trees of 36 base cases (2473 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 284, words [16, 40] (205 terms). -/
noncomputable def tree284 : Cover.Tree Split :=
  .cert (certificate3365)

theorem tree284_ok : checkTree (spec 16 40) [] tree284 = true := by
  tree_decide

/-- The cell tree of the base case 285, words [16, 41] (223 terms). -/
noncomputable def tree285 : Cover.Tree Split :=
  .cert (certificate3366)

theorem tree285_ok : checkTree (spec 16 41) [] tree285 = true := by
  tree_decide

/-- The cell tree of the base case 286, words [17, 20] (4 terms). -/
noncomputable def tree286 : Cover.Tree Split :=
  .cert (certificate3367)

theorem tree286_ok : checkTree (spec 17 20) [] tree286 = true := by
  tree_decide

/-- The cell tree of the base case 287, words [17, 21] (4 terms). -/
noncomputable def tree287 : Cover.Tree Split :=
  .cert (certificate3368)

theorem tree287_ok : checkTree (spec 17 21) [] tree287 = true := by
  tree_decide

/-- The cell tree of the base case 288, words [17, 23] (4 terms). -/
noncomputable def tree288 : Cover.Tree Split :=
  .cert (certificate3369)

theorem tree288_ok : checkTree (spec 17 23) [] tree288 = true := by
  tree_decide

/-- The cell tree of the base case 289, words [17, 24] (4 terms). -/
noncomputable def tree289 : Cover.Tree Split :=
  .cert (certificate3370)

theorem tree289_ok : checkTree (spec 17 24) [] tree289 = true := by
  tree_decide

/-- The cell tree of the base case 290, words [17, 31] (107 terms). -/
noncomputable def tree290 : Cover.Tree Split :=
  .cert (certificate3371)

theorem tree290_ok : checkTree (spec 17 31) [] tree290 = true := by
  tree_decide

/-- The cell tree of the base case 291, words [17, 32] (7 terms). -/
noncomputable def tree291 : Cover.Tree Split :=
  .cert (certificate3372)

theorem tree291_ok : checkTree (spec 17 32) [] tree291 = true := by
  tree_decide

/-- The cell tree of the base case 292, words [17, 33] (211 terms). -/
noncomputable def tree292 : Cover.Tree Split :=
  .cert (certificate3373)

theorem tree292_ok : checkTree (spec 17 33) [] tree292 = true := by
  tree_decide

/-- The cell tree of the base case 293, words [17, 35] (115 terms). -/
noncomputable def tree293 : Cover.Tree Split :=
  .cert (certificate3374)

theorem tree293_ok : checkTree (spec 17 35) [] tree293 = true := by
  tree_decide

/-- The cell tree of the base case 294, words [17, 36] (7 terms). -/
noncomputable def tree294 : Cover.Tree Split :=
  .cert (certificate3375)

theorem tree294_ok : checkTree (spec 17 36) [] tree294 = true := by
  tree_decide

/-- The cell tree of the base case 295, words [17, 37] (203 terms). -/
noncomputable def tree295 : Cover.Tree Split :=
  .cert (certificate3376)

theorem tree295_ok : checkTree (spec 17 37) [] tree295 = true := by
  tree_decide

/-- The cell tree of the base case 296, words [17, 39] (135 terms). -/
noncomputable def tree296 : Cover.Tree Split :=
  .cert (certificate3377)

theorem tree296_ok : checkTree (spec 17 39) [] tree296 = true := by
  tree_decide

/-- The cell tree of the base case 297, words [17, 40] (7 terms). -/
noncomputable def tree297 : Cover.Tree Split :=
  .cert (certificate3378)

theorem tree297_ok : checkTree (spec 17 40) [] tree297 = true := by
  tree_decide

/-- The cell tree of the base case 298, words [17, 41] (182 terms). -/
noncomputable def tree298 : Cover.Tree Split :=
  .cert (certificate3379)

theorem tree298_ok : checkTree (spec 17 41) [] tree298 = true := by
  tree_decide

/-- The cell tree of the base case 299, words [18, 20] (4 terms). -/
noncomputable def tree299 : Cover.Tree Split :=
  .cert (certificate3380)

theorem tree299_ok : checkTree (spec 18 20) [] tree299 = true := by
  tree_decide

/-- The cell tree of the base case 300, words [18, 21] (4 terms). -/
noncomputable def tree300 : Cover.Tree Split :=
  .cert (certificate3381)

theorem tree300_ok : checkTree (spec 18 21) [] tree300 = true := by
  tree_decide

/-- The cell tree of the base case 301, words [18, 23] (4 terms). -/
noncomputable def tree301 : Cover.Tree Split :=
  .cert (certificate3382)

theorem tree301_ok : checkTree (spec 18 23) [] tree301 = true := by
  tree_decide

/-- The cell tree of the base case 302, words [18, 24] (4 terms). -/
noncomputable def tree302 : Cover.Tree Split :=
  .cert (certificate3383)

theorem tree302_ok : checkTree (spec 18 24) [] tree302 = true := by
  tree_decide

/-- The cell tree of the base case 303, words [18, 31] (6 terms). -/
noncomputable def tree303 : Cover.Tree Split :=
  .cert (certificate3384)

theorem tree303_ok : checkTree (spec 18 31) [] tree303 = true := by
  tree_decide

/-- The cell tree of the base case 304, words [18, 32] (6 terms). -/
noncomputable def tree304 : Cover.Tree Split :=
  .cert (certificate3385)

theorem tree304_ok : checkTree (spec 18 32) [] tree304 = true := by
  tree_decide

/-- The cell tree of the base case 305, words [18, 33] (188 terms). -/
noncomputable def tree305 : Cover.Tree Split :=
  .cert (certificate3386)

theorem tree305_ok : checkTree (spec 18 33) [] tree305 = true := by
  tree_decide

/-- The cell tree of the base case 306, words [18, 35] (6 terms). -/
noncomputable def tree306 : Cover.Tree Split :=
  .cert (certificate3387)

theorem tree306_ok : checkTree (spec 18 35) [] tree306 = true := by
  tree_decide

/-- The cell tree of the base case 307, words [18, 36] (6 terms). -/
noncomputable def tree307 : Cover.Tree Split :=
  .cert (certificate3388)

theorem tree307_ok : checkTree (spec 18 36) [] tree307 = true := by
  tree_decide

/-- The cell tree of the base case 308, words [18, 37] (181 terms). -/
noncomputable def tree308 : Cover.Tree Split :=
  .cert (certificate3389)

theorem tree308_ok : checkTree (spec 18 37) [] tree308 = true := by
  tree_decide

/-- The cell tree of the base case 309, words [18, 39] (6 terms). -/
noncomputable def tree309 : Cover.Tree Split :=
  .cert (certificate3390)

theorem tree309_ok : checkTree (spec 18 39) [] tree309 = true := by
  tree_decide

/-- The cell tree of the base case 310, words [18, 40] (6 terms). -/
noncomputable def tree310 : Cover.Tree Split :=
  .cert (certificate3391)

theorem tree310_ok : checkTree (spec 18 40) [] tree310 = true := by
  tree_decide

/-- The cell tree of the base case 311, words [18, 41] (221 terms). -/
noncomputable def tree311 : Cover.Tree Split :=
  .cert (certificate3392)

theorem tree311_ok : checkTree (spec 18 41) [] tree311 = true := by
  tree_decide

/-- The cell tree of the base case 312, words [19, 21] (4 terms). -/
noncomputable def tree312 : Cover.Tree Split :=
  .cert (certificate3393)

theorem tree312_ok : checkTree (spec 19 21) [] tree312 = true := by
  tree_decide

/-- The cell tree of the base case 313, words [19, 24] (4 terms). -/
noncomputable def tree313 : Cover.Tree Split :=
  .cert (certificate3394)

theorem tree313_ok : checkTree (spec 19 24) [] tree313 = true := by
  tree_decide

/-- The cell tree of the base case 314, words [19, 31] (106 terms). -/
noncomputable def tree314 : Cover.Tree Split :=
  .cert (certificate3395)

theorem tree314_ok : checkTree (spec 19 31) [] tree314 = true := by
  tree_decide

/-- The cell tree of the base case 315, words [19, 33] (23 terms). -/
noncomputable def tree315 : Cover.Tree Split :=
  .cert (certificate3396)

theorem tree315_ok : checkTree (spec 19 33) [] tree315 = true := by
  tree_decide

/-- The cell tree of the base case 316, words [19, 35] (90 terms). -/
noncomputable def tree316 : Cover.Tree Split :=
  .cert (certificate3397)

theorem tree316_ok : checkTree (spec 19 35) [] tree316 = true := by
  tree_decide

/-- The cell tree of the base case 317, words [19, 37] (29 terms). -/
noncomputable def tree317 : Cover.Tree Split :=
  .cert (certificate3398)

theorem tree317_ok : checkTree (spec 19 37) [] tree317 = true := by
  tree_decide

/-- The cell tree of the base case 318, words [19, 39] (128 terms). -/
noncomputable def tree318 : Cover.Tree Split :=
  .cert (certificate3399)

theorem tree318_ok : checkTree (spec 19 39) [] tree318 = true := by
  tree_decide

/-- The cell tree of the base case 319, words [19, 41] (29 terms). -/
noncomputable def tree319 : Cover.Tree Split :=
  .cert (certificate3400)

theorem tree319_ok : checkTree (spec 19 41) [] tree319 = true := by
  tree_decide

/-- The base cases of chunk 10 with their trees. -/
noncomputable def chunk10 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((16, 40), tree284),
    ((16, 41), tree285),
    ((17, 20), tree286),
    ((17, 21), tree287),
    ((17, 23), tree288),
    ((17, 24), tree289),
    ((17, 31), tree290),
    ((17, 32), tree291),
    ((17, 33), tree292),
    ((17, 35), tree293),
    ((17, 36), tree294),
    ((17, 37), tree295),
    ((17, 39), tree296),
    ((17, 40), tree297),
    ((17, 41), tree298),
    ((18, 20), tree299),
    ((18, 21), tree300),
    ((18, 23), tree301),
    ((18, 24), tree302),
    ((18, 31), tree303),
    ((18, 32), tree304),
    ((18, 33), tree305),
    ((18, 35), tree306),
    ((18, 36), tree307),
    ((18, 37), tree308),
    ((18, 39), tree309),
    ((18, 40), tree310),
    ((18, 41), tree311),
    ((19, 21), tree312),
    ((19, 24), tree313),
    ((19, 31), tree314),
    ((19, 33), tree315),
    ((19, 35), tree316),
    ((19, 37), tree317),
    ((19, 39), tree318),
    ((19, 41), tree319)]

theorem chunk10_ok : ∀ x ∈ chunk10, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree284_ok, tree285_ok, tree286_ok, tree287_ok, tree288_ok, tree289_ok, tree290_ok,
      tree291_ok, tree292_ok, tree293_ok, tree294_ok, tree295_ok, tree296_ok, tree297_ok,
      tree298_ok, tree299_ok, tree300_ok, tree301_ok, tree302_ok, tree303_ok, tree304_ok,
      tree305_ok, tree306_ok, tree307_ok, tree308_ok, tree309_ok, tree310_ok, tree311_ok,
      tree312_ok, tree313_ok, tree314_ok, tree315_ok, tree316_ok, tree317_ok, tree318_ok,
      tree319_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
