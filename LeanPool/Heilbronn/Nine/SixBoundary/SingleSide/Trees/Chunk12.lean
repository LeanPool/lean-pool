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

/-! # Single-side cover, chunk 12

The cell trees of 32 base cases (2185 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 366, words [24, 28] (125 terms). -/
noncomputable def tree366 : Cover.Tree Split :=
  .cert (certificate3448)

theorem tree366_ok : checkTree (spec 24 28) [] tree366 = true := by
  tree_decide

/-- The cell tree of the base case 367, words [24, 35] (12 terms). -/
noncomputable def tree367 : Cover.Tree Split :=
  .cert (certificate3449)

theorem tree367_ok : checkTree (spec 24 35) [] tree367 = true := by
  tree_decide

/-- The cell tree of the base case 368, words [24, 39] (12 terms). -/
noncomputable def tree368 : Cover.Tree Split :=
  .cert (certificate3450)

theorem tree368_ok : checkTree (spec 24 39) [] tree368 = true := by
  tree_decide

/-- The cell tree of the base case 369, words [25, 3] (169 terms). -/
noncomputable def tree369 : Cover.Tree Split :=
  .cert (certificate3451)

theorem tree369_ok : checkTree (spec 25 3) [] tree369 = true := by
  tree_decide

/-- The cell tree of the base case 370, words [25, 4] (105 terms). -/
noncomputable def tree370 : Cover.Tree Split :=
  .cert (certificate3452)

theorem tree370_ok : checkTree (spec 25 4) [] tree370 = true := by
  tree_decide

/-- The cell tree of the base case 371, words [25, 6] (130 terms). -/
noncomputable def tree371 : Cover.Tree Split :=
  .cert (certificate3453)

theorem tree371_ok : checkTree (spec 25 6) [] tree371 = true := by
  tree_decide

/-- The cell tree of the base case 372, words [25, 7] (100 terms). -/
noncomputable def tree372 : Cover.Tree Split :=
  .cert (certificate3454)

theorem tree372_ok : checkTree (spec 25 7) [] tree372 = true := by
  tree_decide

/-- The cell tree of the base case 373, words [25, 9] (40 terms). -/
noncomputable def tree373 : Cover.Tree Split :=
  .cert (certificate3455)

theorem tree373_ok : checkTree (spec 25 9) [] tree373 = true := by
  tree_decide

/-- The cell tree of the base case 374, words [25, 11] (4 terms). -/
noncomputable def tree374 : Cover.Tree Split :=
  .cert (certificate3456)

theorem tree374_ok : checkTree (spec 25 11) [] tree374 = true := by
  tree_decide

/-- The cell tree of the base case 375, words [25, 12] (4 terms). -/
noncomputable def tree375 : Cover.Tree Split :=
  .cert (certificate3457)

theorem tree375_ok : checkTree (spec 25 12) [] tree375 = true := by
  tree_decide

/-- The cell tree of the base case 376, words [25, 13] (4 terms). -/
noncomputable def tree376 : Cover.Tree Split :=
  .cert (certificate3458)

theorem tree376_ok : checkTree (spec 25 13) [] tree376 = true := by
  tree_decide

/-- The cell tree of the base case 377, words [25, 14] (4 terms). -/
noncomputable def tree377 : Cover.Tree Split :=
  .cert (certificate3459)

theorem tree377_ok : checkTree (spec 25 14) [] tree377 = true := by
  tree_decide

/-- The cell tree of the base case 378, words [25, 15] (4 terms). -/
noncomputable def tree378 : Cover.Tree Split :=
  .cert (certificate3460)

theorem tree378_ok : checkTree (spec 25 15) [] tree378 = true := by
  tree_decide

/-- The cell tree of the base case 379, words [25, 17] (4 terms). -/
noncomputable def tree379 : Cover.Tree Split :=
  .cert (certificate3461)

theorem tree379_ok : checkTree (spec 25 17) [] tree379 = true := by
  tree_decide

/-- The cell tree of the base case 380, words [25, 18] (4 terms). -/
noncomputable def tree380 : Cover.Tree Split :=
  .cert (certificate3462)

theorem tree380_ok : checkTree (spec 25 18) [] tree380 = true := by
  tree_decide

/-- The cell tree of the base case 381, words [25, 19] (4 terms). -/
noncomputable def tree381 : Cover.Tree Split :=
  .cert (certificate3463)

theorem tree381_ok : checkTree (spec 25 19) [] tree381 = true := by
  tree_decide

/-- The cell tree of the base case 382, words [25, 20] (4 terms). -/
noncomputable def tree382 : Cover.Tree Split :=
  .cert (certificate3464)

theorem tree382_ok : checkTree (spec 25 20) [] tree382 = true := by
  tree_decide

/-- The cell tree of the base case 383, words [25, 21] (4 terms). -/
noncomputable def tree383 : Cover.Tree Split :=
  .cert (certificate3465)

theorem tree383_ok : checkTree (spec 25 21) [] tree383 = true := by
  tree_decide

/-- The cell tree of the base case 384, words [25, 23] (4 terms). -/
noncomputable def tree384 : Cover.Tree Split :=
  .cert (certificate3466)

theorem tree384_ok : checkTree (spec 25 23) [] tree384 = true := by
  tree_decide

/-- The cell tree of the base case 385, words [25, 24] (4 terms). -/
noncomputable def tree385 : Cover.Tree Split :=
  .cert (certificate3467)

theorem tree385_ok : checkTree (spec 25 24) [] tree385 = true := by
  tree_decide

/-- The cell tree of the base case 386, words [25, 26] (104 terms). -/
noncomputable def tree386 : Cover.Tree Split :=
  .cert (certificate3468)

theorem tree386_ok : checkTree (spec 25 26) [] tree386 = true := by
  tree_decide

/-- The cell tree of the base case 387, words [25, 27] (188 terms). -/
noncomputable def tree387 : Cover.Tree Split :=
  .cert (certificate3469)

theorem tree387_ok : checkTree (spec 25 27) [] tree387 = true := by
  tree_decide

/-- The cell tree of the base case 388, words [25, 28] (47 terms). -/
noncomputable def tree388 : Cover.Tree Split :=
  .cert (certificate3470)

theorem tree388_ok : checkTree (spec 25 28) [] tree388 = true := by
  tree_decide

/-- The cell tree of the base case 389, words [25, 29] (215 terms). -/
noncomputable def tree389 : Cover.Tree Split :=
  .cert (certificate3471)

theorem tree389_ok : checkTree (spec 25 29) [] tree389 = true := by
  tree_decide

/-- The cell tree of the base case 390, words [25, 30] (126 terms). -/
noncomputable def tree390 : Cover.Tree Split :=
  .cert (certificate3472)

theorem tree390_ok : checkTree (spec 25 30) [] tree390 = true := by
  tree_decide

/-- The cell tree of the base case 391, words [25, 31] (112 terms). -/
noncomputable def tree391 : Cover.Tree Split :=
  .cert (certificate3473)

theorem tree391_ok : checkTree (spec 25 31) [] tree391 = true := by
  tree_decide

/-- The cell tree of the base case 392, words [25, 32] (220 terms). -/
noncomputable def tree392 : Cover.Tree Split :=
  .cert (certificate3474)

theorem tree392_ok : checkTree (spec 25 32) [] tree392 = true := by
  tree_decide

/-- The cell tree of the base case 393, words [25, 33] (220 terms). -/
noncomputable def tree393 : Cover.Tree Split :=
  .cert (certificate3475)

theorem tree393_ok : checkTree (spec 25 33) [] tree393 = true := by
  tree_decide

/-- The cell tree of the base case 394, words [25, 35] (69 terms). -/
noncomputable def tree394 : Cover.Tree Split :=
  .cert (certificate3476)

theorem tree394_ok : checkTree (spec 25 35) [] tree394 = true := by
  tree_decide

/-- The cell tree of the base case 395, words [25, 36] (27 terms). -/
noncomputable def tree395 : Cover.Tree Split :=
  .cert (certificate3477)

theorem tree395_ok : checkTree (spec 25 36) [] tree395 = true := by
  tree_decide

/-- The cell tree of the base case 396, words [25, 37] (9 terms). -/
noncomputable def tree396 : Cover.Tree Split :=
  .cert (certificate3478)

theorem tree396_ok : checkTree (spec 25 37) [] tree396 = true := by
  tree_decide

/-- The cell tree of the base case 397, words [25, 39] (107 terms). -/
noncomputable def tree397 : Cover.Tree Split :=
  .cert (certificate3479)

theorem tree397_ok : checkTree (spec 25 39) [] tree397 = true := by
  tree_decide

/-- The base cases of chunk 12 with their trees. -/
noncomputable def chunk12 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((24, 28), tree366),
    ((24, 35), tree367),
    ((24, 39), tree368),
    ((25, 3), tree369),
    ((25, 4), tree370),
    ((25, 6), tree371),
    ((25, 7), tree372),
    ((25, 9), tree373),
    ((25, 11), tree374),
    ((25, 12), tree375),
    ((25, 13), tree376),
    ((25, 14), tree377),
    ((25, 15), tree378),
    ((25, 17), tree379),
    ((25, 18), tree380),
    ((25, 19), tree381),
    ((25, 20), tree382),
    ((25, 21), tree383),
    ((25, 23), tree384),
    ((25, 24), tree385),
    ((25, 26), tree386),
    ((25, 27), tree387),
    ((25, 28), tree388),
    ((25, 29), tree389),
    ((25, 30), tree390),
    ((25, 31), tree391),
    ((25, 32), tree392),
    ((25, 33), tree393),
    ((25, 35), tree394),
    ((25, 36), tree395),
    ((25, 37), tree396),
    ((25, 39), tree397)]

theorem chunk12_ok : ∀ x ∈ chunk12, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree366_ok, tree367_ok, tree368_ok, tree369_ok, tree370_ok, tree371_ok, tree372_ok,
      tree373_ok, tree374_ok, tree375_ok, tree376_ok, tree377_ok, tree378_ok, tree379_ok,
      tree380_ok, tree381_ok, tree382_ok, tree383_ok, tree384_ok, tree385_ok, tree386_ok,
      tree387_ok, tree388_ok, tree389_ok, tree390_ok, tree391_ok, tree392_ok, tree393_ok,
      tree394_ok, tree395_ok, tree396_ok, tree397_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
