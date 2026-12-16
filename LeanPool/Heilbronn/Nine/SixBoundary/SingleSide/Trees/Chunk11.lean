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

/-! # Single-side cover, chunk 11

The cell trees of 46 base cases (2444 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 320, words [20, 26] (103 terms). -/
noncomputable def tree320 : Cover.Tree Split :=
  .cert (certificate3401)

theorem tree320_ok : checkTree (spec 20 26) [] tree320 = true := by
  tree_decide

/-- The cell tree of the base case 321, words [20, 28] (6 terms). -/
noncomputable def tree321 : Cover.Tree Split :=
  .cert (certificate3402)

theorem tree321_ok : checkTree (spec 20 28) [] tree321 = true := by
  tree_decide

/-- The cell tree of the base case 322, words [20, 31] (3 terms). -/
noncomputable def tree322 : Cover.Tree Split :=
  .cert (certificate3403)

theorem tree322_ok : checkTree (spec 20 31) [] tree322 = true := by
  tree_decide

/-- The cell tree of the base case 323, words [20, 35] (6 terms). -/
noncomputable def tree323 : Cover.Tree Split :=
  .cert (certificate3404)

theorem tree323_ok : checkTree (spec 20 35) [] tree323 = true := by
  tree_decide

/-- The cell tree of the base case 324, words [20, 39] (6 terms). -/
noncomputable def tree324 : Cover.Tree Split :=
  .cert (certificate3405)

theorem tree324_ok : checkTree (spec 20 39) [] tree324 = true := by
  tree_decide

/-- The cell tree of the base case 325, words [21, 26] (107 terms). -/
noncomputable def tree325 : Cover.Tree Split :=
  .cert (certificate3406)

theorem tree325_ok : checkTree (spec 21 26) [] tree325 = true := by
  tree_decide

/-- The cell tree of the base case 326, words [21, 28] (74 terms). -/
noncomputable def tree326 : Cover.Tree Split :=
  .cert (certificate3407)

theorem tree326_ok : checkTree (spec 21 28) [] tree326 = true := by
  tree_decide

/-- The cell tree of the base case 327, words [21, 31] (3 terms). -/
noncomputable def tree327 : Cover.Tree Split :=
  .cert (certificate3408)

theorem tree327_ok : checkTree (spec 21 31) [] tree327 = true := by
  tree_decide

/-- The cell tree of the base case 328, words [21, 35] (12 terms). -/
noncomputable def tree328 : Cover.Tree Split :=
  .cert (certificate3409)

theorem tree328_ok : checkTree (spec 21 35) [] tree328 = true := by
  tree_decide

/-- The cell tree of the base case 329, words [21, 39] (12 terms). -/
noncomputable def tree329 : Cover.Tree Split :=
  .cert (certificate3410)

theorem tree329_ok : checkTree (spec 21 39) [] tree329 = true := by
  tree_decide

/-- The cell tree of the base case 330, words [22, 3] (188 terms). -/
noncomputable def tree330 : Cover.Tree Split :=
  .cert (certificate3411)

theorem tree330_ok : checkTree (spec 22 3) [] tree330 = true := by
  tree_decide

/-- The cell tree of the base case 331, words [22, 4] (3 terms). -/
noncomputable def tree331 : Cover.Tree Split :=
  .cert (certificate3412)

theorem tree331_ok : checkTree (spec 22 4) [] tree331 = true := by
  tree_decide

/-- The cell tree of the base case 332, words [22, 6] (9 terms). -/
noncomputable def tree332 : Cover.Tree Split :=
  .cert (certificate3413)

theorem tree332_ok : checkTree (spec 22 6) [] tree332 = true := by
  tree_decide

/-- The cell tree of the base case 333, words [22, 7] (3 terms). -/
noncomputable def tree333 : Cover.Tree Split :=
  .cert (certificate3414)

theorem tree333_ok : checkTree (spec 22 7) [] tree333 = true := by
  tree_decide

/-- The cell tree of the base case 334, words [22, 9] (60 terms). -/
noncomputable def tree334 : Cover.Tree Split :=
  .cert (certificate3415)

theorem tree334_ok : checkTree (spec 22 9) [] tree334 = true := by
  tree_decide

/-- The cell tree of the base case 335, words [22, 11] (4 terms). -/
noncomputable def tree335 : Cover.Tree Split :=
  .cert (certificate3416)

theorem tree335_ok : checkTree (spec 22 11) [] tree335 = true := by
  tree_decide

/-- The cell tree of the base case 336, words [22, 12] (4 terms). -/
noncomputable def tree336 : Cover.Tree Split :=
  .cert (certificate3417)

theorem tree336_ok : checkTree (spec 22 12) [] tree336 = true := by
  tree_decide

/-- The cell tree of the base case 337, words [22, 13] (4 terms). -/
noncomputable def tree337 : Cover.Tree Split :=
  .cert (certificate3418)

theorem tree337_ok : checkTree (spec 22 13) [] tree337 = true := by
  tree_decide

/-- The cell tree of the base case 338, words [22, 14] (3 terms). -/
noncomputable def tree338 : Cover.Tree Split :=
  .cert (certificate3419)

theorem tree338_ok : checkTree (spec 22 14) [] tree338 = true := by
  tree_decide

/-- The cell tree of the base case 339, words [22, 15] (3 terms). -/
noncomputable def tree339 : Cover.Tree Split :=
  .cert (certificate3420)

theorem tree339_ok : checkTree (spec 22 15) [] tree339 = true := by
  tree_decide

/-- The cell tree of the base case 340, words [22, 17] (4 terms). -/
noncomputable def tree340 : Cover.Tree Split :=
  .cert (certificate3421)

theorem tree340_ok : checkTree (spec 22 17) [] tree340 = true := by
  tree_decide

/-- The cell tree of the base case 341, words [22, 18] (4 terms). -/
noncomputable def tree341 : Cover.Tree Split :=
  .cert (certificate3422)

theorem tree341_ok : checkTree (spec 22 18) [] tree341 = true := by
  tree_decide

/-- The cell tree of the base case 342, words [22, 19] (4 terms). -/
noncomputable def tree342 : Cover.Tree Split :=
  .cert (certificate3423)

theorem tree342_ok : checkTree (spec 22 19) [] tree342 = true := by
  tree_decide

/-- The cell tree of the base case 343, words [22, 20] (3 terms). -/
noncomputable def tree343 : Cover.Tree Split :=
  .cert (certificate3424)

theorem tree343_ok : checkTree (spec 22 20) [] tree343 = true := by
  tree_decide

/-- The cell tree of the base case 344, words [22, 21] (3 terms). -/
noncomputable def tree344 : Cover.Tree Split :=
  .cert (certificate3425)

theorem tree344_ok : checkTree (spec 22 21) [] tree344 = true := by
  tree_decide

/-- The cell tree of the base case 345, words [22, 23] (4 terms). -/
noncomputable def tree345 : Cover.Tree Split :=
  .cert (certificate3426)

theorem tree345_ok : checkTree (spec 22 23) [] tree345 = true := by
  tree_decide

/-- The cell tree of the base case 346, words [22, 24] (4 terms). -/
noncomputable def tree346 : Cover.Tree Split :=
  .cert (certificate3427)

theorem tree346_ok : checkTree (spec 22 24) [] tree346 = true := by
  tree_decide

/-- The cell tree of the base case 347, words [22, 26] (42 terms). -/
noncomputable def tree347 : Cover.Tree Split :=
  .cert (certificate3428)

theorem tree347_ok : checkTree (spec 22 26) [] tree347 = true := by
  tree_decide

/-- The cell tree of the base case 348, words [22, 27] (278 terms). -/
noncomputable def tree348 : Cover.Tree Split :=
  .node (.tri 1 7 8) [.cert (certificate3429),
    .cert (certificate3430)]

theorem tree348_ok : checkTree (spec 22 27) [] tree348 = true := by
  tree_decide

/-- The cell tree of the base case 349, words [22, 28] (61 terms). -/
noncomputable def tree349 : Cover.Tree Split :=
  .cert (certificate3431)

theorem tree349_ok : checkTree (spec 22 28) [] tree349 = true := by
  tree_decide

/-- The cell tree of the base case 350, words [22, 29] (126 terms). -/
noncomputable def tree350 : Cover.Tree Split :=
  .cert (certificate3432)

theorem tree350_ok : checkTree (spec 22 29) [] tree350 = true := by
  tree_decide

/-- The cell tree of the base case 351, words [22, 30] (23 terms). -/
noncomputable def tree351 : Cover.Tree Split :=
  .cert (certificate3433)

theorem tree351_ok : checkTree (spec 22 30) [] tree351 = true := by
  tree_decide

/-- The cell tree of the base case 352, words [22, 31] (3 terms). -/
noncomputable def tree352 : Cover.Tree Split :=
  .cert (certificate3434)

theorem tree352_ok : checkTree (spec 22 31) [] tree352 = true := by
  tree_decide

/-- The cell tree of the base case 353, words [22, 32] (3 terms). -/
noncomputable def tree353 : Cover.Tree Split :=
  .cert (certificate3435)

theorem tree353_ok : checkTree (spec 22 32) [] tree353 = true := by
  tree_decide

/-- The cell tree of the base case 354, words [22, 33] (3 terms). -/
noncomputable def tree354 : Cover.Tree Split :=
  .cert (certificate3436)

theorem tree354_ok : checkTree (spec 22 33) [] tree354 = true := by
  tree_decide

/-- The cell tree of the base case 355, words [22, 35] (154 terms). -/
noncomputable def tree355 : Cover.Tree Split :=
  .cert (certificate3437)

theorem tree355_ok : checkTree (spec 22 35) [] tree355 = true := by
  tree_decide

/-- The cell tree of the base case 356, words [22, 36] (161 terms). -/
noncomputable def tree356 : Cover.Tree Split :=
  .cert (certificate3438)

theorem tree356_ok : checkTree (spec 22 36) [] tree356 = true := by
  tree_decide

/-- The cell tree of the base case 357, words [22, 37] (179 terms). -/
noncomputable def tree357 : Cover.Tree Split :=
  .cert (certificate3439)

theorem tree357_ok : checkTree (spec 22 37) [] tree357 = true := by
  tree_decide

/-- The cell tree of the base case 358, words [22, 39] (157 terms). -/
noncomputable def tree358 : Cover.Tree Split :=
  .cert (certificate3440)

theorem tree358_ok : checkTree (spec 22 39) [] tree358 = true := by
  tree_decide

/-- The cell tree of the base case 359, words [22, 40] (211 terms). -/
noncomputable def tree359 : Cover.Tree Split :=
  .cert (certificate3441)

theorem tree359_ok : checkTree (spec 22 40) [] tree359 = true := by
  tree_decide

/-- The cell tree of the base case 360, words [22, 41] (196 terms). -/
noncomputable def tree360 : Cover.Tree Split :=
  .cert (certificate3442)

theorem tree360_ok : checkTree (spec 22 41) [] tree360 = true := by
  tree_decide

/-- The cell tree of the base case 361, words [23, 26] (76 terms). -/
noncomputable def tree361 : Cover.Tree Split :=
  .cert (certificate3443)

theorem tree361_ok : checkTree (spec 23 26) [] tree361 = true := by
  tree_decide

/-- The cell tree of the base case 362, words [23, 28] (6 terms). -/
noncomputable def tree362 : Cover.Tree Split :=
  .cert (certificate3444)

theorem tree362_ok : checkTree (spec 23 28) [] tree362 = true := by
  tree_decide

/-- The cell tree of the base case 363, words [23, 35] (6 terms). -/
noncomputable def tree363 : Cover.Tree Split :=
  .cert (certificate3445)

theorem tree363_ok : checkTree (spec 23 35) [] tree363 = true := by
  tree_decide

/-- The cell tree of the base case 364, words [23, 39] (6 terms). -/
noncomputable def tree364 : Cover.Tree Split :=
  .cert (certificate3446)

theorem tree364_ok : checkTree (spec 23 39) [] tree364 = true := by
  tree_decide

/-- The cell tree of the base case 365, words [24, 26] (114 terms). -/
noncomputable def tree365 : Cover.Tree Split :=
  .cert (certificate3447)

theorem tree365_ok : checkTree (spec 24 26) [] tree365 = true := by
  tree_decide

/-- The base cases of chunk 11 with their trees. -/
noncomputable def chunk11 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((20, 26), tree320),
    ((20, 28), tree321),
    ((20, 31), tree322),
    ((20, 35), tree323),
    ((20, 39), tree324),
    ((21, 26), tree325),
    ((21, 28), tree326),
    ((21, 31), tree327),
    ((21, 35), tree328),
    ((21, 39), tree329),
    ((22, 3), tree330),
    ((22, 4), tree331),
    ((22, 6), tree332),
    ((22, 7), tree333),
    ((22, 9), tree334),
    ((22, 11), tree335),
    ((22, 12), tree336),
    ((22, 13), tree337),
    ((22, 14), tree338),
    ((22, 15), tree339),
    ((22, 17), tree340),
    ((22, 18), tree341),
    ((22, 19), tree342),
    ((22, 20), tree343),
    ((22, 21), tree344),
    ((22, 23), tree345),
    ((22, 24), tree346),
    ((22, 26), tree347),
    ((22, 27), tree348),
    ((22, 28), tree349),
    ((22, 29), tree350),
    ((22, 30), tree351),
    ((22, 31), tree352),
    ((22, 32), tree353),
    ((22, 33), tree354),
    ((22, 35), tree355),
    ((22, 36), tree356),
    ((22, 37), tree357),
    ((22, 39), tree358),
    ((22, 40), tree359),
    ((22, 41), tree360),
    ((23, 26), tree361),
    ((23, 28), tree362),
    ((23, 35), tree363),
    ((23, 39), tree364),
    ((24, 26), tree365)]

theorem chunk11_ok : ∀ x ∈ chunk11, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree320_ok, tree321_ok, tree322_ok, tree323_ok, tree324_ok, tree325_ok, tree326_ok,
      tree327_ok, tree328_ok, tree329_ok, tree330_ok, tree331_ok, tree332_ok, tree333_ok,
      tree334_ok, tree335_ok, tree336_ok, tree337_ok, tree338_ok, tree339_ok, tree340_ok,
      tree341_ok, tree342_ok, tree343_ok, tree344_ok, tree345_ok, tree346_ok, tree347_ok,
      tree348_ok, tree349_ok, tree350_ok, tree351_ok, tree352_ok, tree353_ok, tree354_ok,
      tree355_ok, tree356_ok, tree357_ok, tree358_ok, tree359_ok, tree360_ok, tree361_ok,
      tree362_ok, tree363_ok, tree364_ok, tree365_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
