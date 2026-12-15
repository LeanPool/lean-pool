/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block20

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 15

The cell trees of 29 base cases (2494 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 479, words [38, 6] (178 terms). -/
noncomputable def tree479 : Cover.Tree Split :=
  .cert (certificate3562)

theorem tree479_ok : checkTree (spec 38 6) [] tree479 = true := by
  tree_decide

/-- The cell tree of the base case 480, words [38, 7] (135 terms). -/
noncomputable def tree480 : Cover.Tree Split :=
  .cert (certificate3563)

theorem tree480_ok : checkTree (spec 38 7) [] tree480 = true := by
  tree_decide

/-- The cell tree of the base case 481, words [38, 9] (19 terms). -/
noncomputable def tree481 : Cover.Tree Split :=
  .cert (certificate3564)

theorem tree481_ok : checkTree (spec 38 9) [] tree481 = true := by
  tree_decide

/-- The cell tree of the base case 482, words [38, 11] (189 terms). -/
noncomputable def tree482 : Cover.Tree Split :=
  .cert (certificate3565)

theorem tree482_ok : checkTree (spec 38 11) [] tree482 = true := by
  tree_decide

/-- The cell tree of the base case 483, words [38, 12] (182 terms). -/
noncomputable def tree483 : Cover.Tree Split :=
  .cert (certificate3566)

theorem tree483_ok : checkTree (spec 38 12) [] tree483 = true := by
  tree_decide

/-- The cell tree of the base case 484, words [38, 13] (161 terms). -/
noncomputable def tree484 : Cover.Tree Split :=
  .cert (certificate3567)

theorem tree484_ok : checkTree (spec 38 13) [] tree484 = true := by
  tree_decide

/-- The cell tree of the base case 485, words [38, 14] (192 terms). -/
noncomputable def tree485 : Cover.Tree Split :=
  .cert (certificate3568)

theorem tree485_ok : checkTree (spec 38 14) [] tree485 = true := by
  tree_decide

/-- The cell tree of the base case 486, words [38, 15] (192 terms). -/
noncomputable def tree486 : Cover.Tree Split :=
  .cert (certificate3569)

theorem tree486_ok : checkTree (spec 38 15) [] tree486 = true := by
  tree_decide

/-- The cell tree of the base case 487, words [38, 17] (200 terms). -/
noncomputable def tree487 : Cover.Tree Split :=
  .cert (certificate3570)

theorem tree487_ok : checkTree (spec 38 17) [] tree487 = true := by
  tree_decide

/-- The cell tree of the base case 488, words [38, 18] (201 terms). -/
noncomputable def tree488 : Cover.Tree Split :=
  .cert (certificate3571)

theorem tree488_ok : checkTree (spec 38 18) [] tree488 = true := by
  tree_decide

/-- The cell tree of the base case 489, words [38, 19] (153 terms). -/
noncomputable def tree489 : Cover.Tree Split :=
  .cert (certificate3572)

theorem tree489_ok : checkTree (spec 38 19) [] tree489 = true := by
  tree_decide

/-- The cell tree of the base case 490, words [38, 20] (205 terms). -/
noncomputable def tree490 : Cover.Tree Split :=
  .cert (certificate3573)

theorem tree490_ok : checkTree (spec 38 20) [] tree490 = true := by
  tree_decide

/-- The cell tree of the base case 491, words [38, 21] (183 terms). -/
noncomputable def tree491 : Cover.Tree Split :=
  .cert (certificate3574)

theorem tree491_ok : checkTree (spec 38 21) [] tree491 = true := by
  tree_decide

/-- The cell tree of the base case 492, words [38, 23] (27 terms). -/
noncomputable def tree492 : Cover.Tree Split :=
  .cert (certificate3575)

theorem tree492_ok : checkTree (spec 38 23) [] tree492 = true := by
  tree_decide

/-- The cell tree of the base case 493, words [38, 24] (9 terms). -/
noncomputable def tree493 : Cover.Tree Split :=
  .cert (certificate3576)

theorem tree493_ok : checkTree (spec 38 24) [] tree493 = true := by
  tree_decide

/-- The cell tree of the base case 494, words [38, 26] (5 terms). -/
noncomputable def tree494 : Cover.Tree Split :=
  .cert (certificate3577)

theorem tree494_ok : checkTree (spec 38 26) [] tree494 = true := by
  tree_decide

/-- The cell tree of the base case 495, words [38, 27] (5 terms). -/
noncomputable def tree495 : Cover.Tree Split :=
  .cert (certificate3578)

theorem tree495_ok : checkTree (spec 38 27) [] tree495 = true := by
  tree_decide

/-- The cell tree of the base case 496, words [38, 28] (5 terms). -/
noncomputable def tree496 : Cover.Tree Split :=
  .cert (certificate3579)

theorem tree496_ok : checkTree (spec 38 28) [] tree496 = true := by
  tree_decide

/-- The cell tree of the base case 497, words [38, 29] (5 terms). -/
noncomputable def tree497 : Cover.Tree Split :=
  .cert (certificate3580)

theorem tree497_ok : checkTree (spec 38 29) [] tree497 = true := by
  tree_decide

/-- The cell tree of the base case 498, words [38, 30] (5 terms). -/
noncomputable def tree498 : Cover.Tree Split :=
  .cert (certificate3581)

theorem tree498_ok : checkTree (spec 38 30) [] tree498 = true := by
  tree_decide

/-- The cell tree of the base case 499, words [38, 31] (5 terms). -/
noncomputable def tree499 : Cover.Tree Split :=
  .cert (certificate3582)

theorem tree499_ok : checkTree (spec 38 31) [] tree499 = true := by
  tree_decide

/-- The cell tree of the base case 500, words [38, 32] (5 terms). -/
noncomputable def tree500 : Cover.Tree Split :=
  .cert (certificate3583)

theorem tree500_ok : checkTree (spec 38 32) [] tree500 = true := by
  tree_decide

/-- The cell tree of the base case 501, words [38, 33] (5 terms). -/
noncomputable def tree501 : Cover.Tree Split :=
  .cert (certificate3584)

theorem tree501_ok : checkTree (spec 38 33) [] tree501 = true := by
  tree_decide

/-- The cell tree of the base case 502, words [38, 35] (6 terms). -/
noncomputable def tree502 : Cover.Tree Split :=
  .cert (certificate3585)

theorem tree502_ok : checkTree (spec 38 35) [] tree502 = true := by
  tree_decide

/-- The cell tree of the base case 503, words [38, 36] (6 terms). -/
noncomputable def tree503 : Cover.Tree Split :=
  .cert (certificate3586)

theorem tree503_ok : checkTree (spec 38 36) [] tree503 = true := by
  tree_decide

/-- The cell tree of the base case 504, words [38, 37] (6 terms). -/
noncomputable def tree504 : Cover.Tree Split :=
  .cert (certificate3587)

theorem tree504_ok : checkTree (spec 38 37) [] tree504 = true := by
  tree_decide

/-- The cell tree of the base case 505, words [38, 39] (70 terms). -/
noncomputable def tree505 : Cover.Tree Split :=
  .cert (certificate3588)

theorem tree505_ok : checkTree (spec 38 39) [] tree505 = true := by
  tree_decide

/-- The cell tree of the base case 506, words [38, 40] (70 terms). -/
noncomputable def tree506 : Cover.Tree Split :=
  .cert (certificate3589)

theorem tree506_ok : checkTree (spec 38 40) [] tree506 = true := by
  tree_decide

/-- The cell tree of the base case 507, words [38, 41] (70 terms). -/
noncomputable def tree507 : Cover.Tree Split :=
  .cert (certificate3590)

theorem tree507_ok : checkTree (spec 38 41) [] tree507 = true := by
  tree_decide

/-- The base cases of chunk 15 with their trees. -/
noncomputable def chunk15 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((38, 6), tree479),
    ((38, 7), tree480),
    ((38, 9), tree481),
    ((38, 11), tree482),
    ((38, 12), tree483),
    ((38, 13), tree484),
    ((38, 14), tree485),
    ((38, 15), tree486),
    ((38, 17), tree487),
    ((38, 18), tree488),
    ((38, 19), tree489),
    ((38, 20), tree490),
    ((38, 21), tree491),
    ((38, 23), tree492),
    ((38, 24), tree493),
    ((38, 26), tree494),
    ((38, 27), tree495),
    ((38, 28), tree496),
    ((38, 29), tree497),
    ((38, 30), tree498),
    ((38, 31), tree499),
    ((38, 32), tree500),
    ((38, 33), tree501),
    ((38, 35), tree502),
    ((38, 36), tree503),
    ((38, 37), tree504),
    ((38, 39), tree505),
    ((38, 40), tree506),
    ((38, 41), tree507)]

theorem chunk15_ok : ∀ x ∈ chunk15, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree479_ok, tree480_ok, tree481_ok, tree482_ok, tree483_ok, tree484_ok, tree485_ok,
      tree486_ok, tree487_ok, tree488_ok, tree489_ok, tree490_ok, tree491_ok, tree492_ok,
      tree493_ok, tree494_ok, tree495_ok, tree496_ok, tree497_ok, tree498_ok, tree499_ok,
      tree500_ok, tree501_ok, tree502_ok, tree503_ok, tree504_ok, tree505_ok, tree506_ok,
      tree507_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
