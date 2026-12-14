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

/-! # Single-side cover, chunk 14

The cell trees of 33 base cases (2483 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 446, words [34, 9] (78 terms). -/
noncomputable def tree446 : Cover.Tree Split :=
  .cert (certificate3529)

theorem tree446_ok : checkTree (spec 34 9) [] tree446 = true := by
  tree_decide

/-- The cell tree of the base case 447, words [34, 11] (198 terms). -/
noncomputable def tree447 : Cover.Tree Split :=
  .cert (certificate3530)

theorem tree447_ok : checkTree (spec 34 11) [] tree447 = true := by
  tree_decide

/-- The cell tree of the base case 448, words [34, 12] (195 terms). -/
noncomputable def tree448 : Cover.Tree Split :=
  .cert (certificate3531)

theorem tree448_ok : checkTree (spec 34 12) [] tree448 = true := by
  tree_decide

/-- The cell tree of the base case 449, words [34, 13] (220 terms). -/
noncomputable def tree449 : Cover.Tree Split :=
  .cert (certificate3532)

theorem tree449_ok : checkTree (spec 34 13) [] tree449 = true := by
  tree_decide

/-- The cell tree of the base case 450, words [34, 14] (3 terms). -/
noncomputable def tree450 : Cover.Tree Split :=
  .cert (certificate3533)

theorem tree450_ok : checkTree (spec 34 14) [] tree450 = true := by
  tree_decide

/-- The cell tree of the base case 451, words [34, 15] (3 terms). -/
noncomputable def tree451 : Cover.Tree Split :=
  .cert (certificate3534)

theorem tree451_ok : checkTree (spec 34 15) [] tree451 = true := by
  tree_decide

/-- The cell tree of the base case 452, words [34, 17] (162 terms). -/
noncomputable def tree452 : Cover.Tree Split :=
  .cert (certificate3535)

theorem tree452_ok : checkTree (spec 34 17) [] tree452 = true := by
  tree_decide

/-- The cell tree of the base case 453, words [34, 18] (158 terms). -/
noncomputable def tree453 : Cover.Tree Split :=
  .cert (certificate3536)

theorem tree453_ok : checkTree (spec 34 18) [] tree453 = true := by
  tree_decide

/-- The cell tree of the base case 454, words [34, 19] (23 terms). -/
noncomputable def tree454 : Cover.Tree Split :=
  .cert (certificate3537)

theorem tree454_ok : checkTree (spec 34 19) [] tree454 = true := by
  tree_decide

/-- The cell tree of the base case 455, words [34, 20] (3 terms). -/
noncomputable def tree455 : Cover.Tree Split :=
  .cert (certificate3538)

theorem tree455_ok : checkTree (spec 34 20) [] tree455 = true := by
  tree_decide

/-- The cell tree of the base case 456, words [34, 21] (3 terms). -/
noncomputable def tree456 : Cover.Tree Split :=
  .cert (certificate3539)

theorem tree456_ok : checkTree (spec 34 21) [] tree456 = true := by
  tree_decide

/-- The cell tree of the base case 457, words [34, 23] (72 terms). -/
noncomputable def tree457 : Cover.Tree Split :=
  .cert (certificate3540)

theorem tree457_ok : checkTree (spec 34 23) [] tree457 = true := by
  tree_decide

/-- The cell tree of the base case 458, words [34, 24] (82 terms). -/
noncomputable def tree458 : Cover.Tree Split :=
  .cert (certificate3541)

theorem tree458_ok : checkTree (spec 34 24) [] tree458 = true := by
  tree_decide

/-- The cell tree of the base case 459, words [34, 26] (42 terms). -/
noncomputable def tree459 : Cover.Tree Split :=
  .cert (certificate3542)

theorem tree459_ok : checkTree (spec 34 26) [] tree459 = true := by
  tree_decide

/-- The cell tree of the base case 460, words [34, 27] (92 terms). -/
noncomputable def tree460 : Cover.Tree Split :=
  .cert (certificate3543)

theorem tree460_ok : checkTree (spec 34 27) [] tree460 = true := by
  tree_decide

/-- The cell tree of the base case 461, words [34, 28] (80 terms). -/
noncomputable def tree461 : Cover.Tree Split :=
  .cert (certificate3544)

theorem tree461_ok : checkTree (spec 34 28) [] tree461 = true := by
  tree_decide

/-- The cell tree of the base case 462, words [34, 29] (16 terms). -/
noncomputable def tree462 : Cover.Tree Split :=
  .cert (certificate3545)

theorem tree462_ok : checkTree (spec 34 29) [] tree462 = true := by
  tree_decide

/-- The cell tree of the base case 463, words [34, 30] (136 terms). -/
noncomputable def tree463 : Cover.Tree Split :=
  .cert (certificate3546)

theorem tree463_ok : checkTree (spec 34 30) [] tree463 = true := by
  tree_decide

/-- The cell tree of the base case 464, words [34, 31] (3 terms). -/
noncomputable def tree464 : Cover.Tree Split :=
  .cert (certificate3547)

theorem tree464_ok : checkTree (spec 34 31) [] tree464 = true := by
  tree_decide

/-- The cell tree of the base case 465, words [34, 32] (3 terms). -/
noncomputable def tree465 : Cover.Tree Split :=
  .cert (certificate3548)

theorem tree465_ok : checkTree (spec 34 32) [] tree465 = true := by
  tree_decide

/-- The cell tree of the base case 466, words [34, 33] (3 terms). -/
noncomputable def tree466 : Cover.Tree Split :=
  .cert (certificate3549)

theorem tree466_ok : checkTree (spec 34 33) [] tree466 = true := by
  tree_decide

/-- The cell tree of the base case 467, words [34, 35] (5 terms). -/
noncomputable def tree467 : Cover.Tree Split :=
  .cert (certificate3550)

theorem tree467_ok : checkTree (spec 34 35) [] tree467 = true := by
  tree_decide

/-- The cell tree of the base case 468, words [34, 36] (5 terms). -/
noncomputable def tree468 : Cover.Tree Split :=
  .cert (certificate3551)

theorem tree468_ok : checkTree (spec 34 36) [] tree468 = true := by
  tree_decide

/-- The cell tree of the base case 469, words [34, 37] (5 terms). -/
noncomputable def tree469 : Cover.Tree Split :=
  .cert (certificate3552)

theorem tree469_ok : checkTree (spec 34 37) [] tree469 = true := by
  tree_decide

/-- The cell tree of the base case 470, words [34, 39] (153 terms). -/
noncomputable def tree470 : Cover.Tree Split :=
  .cert (certificate3553)

theorem tree470_ok : checkTree (spec 34 39) [] tree470 = true := by
  tree_decide

/-- The cell tree of the base case 471, words [34, 40] (161 terms). -/
noncomputable def tree471 : Cover.Tree Split :=
  .cert (certificate3554)

theorem tree471_ok : checkTree (spec 34 40) [] tree471 = true := by
  tree_decide

/-- The cell tree of the base case 472, words [34, 41] (189 terms). -/
noncomputable def tree472 : Cover.Tree Split :=
  .cert (certificate3555)

theorem tree472_ok : checkTree (spec 34 41) [] tree472 = true := by
  tree_decide

/-- The cell tree of the base case 473, words [35, 36] (6 terms). -/
noncomputable def tree473 : Cover.Tree Split :=
  .cert (certificate3556)

theorem tree473_ok : checkTree (spec 35 36) [] tree473 = true := by
  tree_decide

/-- The cell tree of the base case 474, words [35, 37] (6 terms). -/
noncomputable def tree474 : Cover.Tree Split :=
  .cert (certificate3557)

theorem tree474_ok : checkTree (spec 35 37) [] tree474 = true := by
  tree_decide

/-- The cell tree of the base case 475, words [36, 39] (6 terms). -/
noncomputable def tree475 : Cover.Tree Split :=
  .cert (certificate3558)

theorem tree475_ok : checkTree (spec 36 39) [] tree475 = true := by
  tree_decide

/-- The cell tree of the base case 476, words [37, 39] (12 terms). -/
noncomputable def tree476 : Cover.Tree Split :=
  .cert (certificate3559)

theorem tree476_ok : checkTree (spec 37 39) [] tree476 = true := by
  tree_decide

/-- The cell tree of the base case 477, words [38, 3] (202 terms). -/
noncomputable def tree477 : Cover.Tree Split :=
  .cert (certificate3560)

theorem tree477_ok : checkTree (spec 38 3) [] tree477 = true := by
  tree_decide

/-- The cell tree of the base case 478, words [38, 4] (158 terms). -/
noncomputable def tree478 : Cover.Tree Split :=
  .cert (certificate3561)

theorem tree478_ok : checkTree (spec 38 4) [] tree478 = true := by
  tree_decide

/-- The base cases of chunk 14 with their trees. -/
noncomputable def chunk14 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((34, 9), tree446),
    ((34, 11), tree447),
    ((34, 12), tree448),
    ((34, 13), tree449),
    ((34, 14), tree450),
    ((34, 15), tree451),
    ((34, 17), tree452),
    ((34, 18), tree453),
    ((34, 19), tree454),
    ((34, 20), tree455),
    ((34, 21), tree456),
    ((34, 23), tree457),
    ((34, 24), tree458),
    ((34, 26), tree459),
    ((34, 27), tree460),
    ((34, 28), tree461),
    ((34, 29), tree462),
    ((34, 30), tree463),
    ((34, 31), tree464),
    ((34, 32), tree465),
    ((34, 33), tree466),
    ((34, 35), tree467),
    ((34, 36), tree468),
    ((34, 37), tree469),
    ((34, 39), tree470),
    ((34, 40), tree471),
    ((34, 41), tree472),
    ((35, 36), tree473),
    ((35, 37), tree474),
    ((36, 39), tree475),
    ((37, 39), tree476),
    ((38, 3), tree477),
    ((38, 4), tree478)]

theorem chunk14_ok : ∀ x ∈ chunk14, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree446_ok, tree447_ok, tree448_ok, tree449_ok, tree450_ok, tree451_ok, tree452_ok,
      tree453_ok, tree454_ok, tree455_ok, tree456_ok, tree457_ok, tree458_ok, tree459_ok,
      tree460_ok, tree461_ok, tree462_ok, tree463_ok, tree464_ok, tree465_ok, tree466_ok,
      tree467_ok, tree468_ok, tree469_ok, tree470_ok, tree471_ok, tree472_ok, tree473_ok,
      tree474_ok, tree475_ok, tree476_ok, tree477_ok, tree478_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
