/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 29

The cell trees of 22 base pairs (2445 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 575, words [20, 41]. -/
noncomputable def coverTree787 : Cover.Tree Split :=
  .cert (certificate4208)

theorem tree29_0_ok : checkTree (spec 20 41) [] coverTree787 = true := by
  tree_decide

/-- The cell tree of the base pair 576, words [20, 42]. -/
noncomputable def coverTree788 : Cover.Tree Split :=
  .cert (certificate4209)

theorem tree29_1_ok : checkTree (spec 20 42) [] coverTree788 = true := by
  tree_decide

/-- The cell tree of the base pair 577, words [20, 43]. -/
noncomputable def coverTree789 : Cover.Tree Split :=
  .cert (certificate4210)

theorem tree29_2_ok : checkTree (spec 20 43) [] coverTree789 = true := by
  tree_decide

/-- The cell tree of the base pair 578, words [20, 44]. -/
noncomputable def coverTree790 : Cover.Tree Split :=
  .cert (certificate4211)

theorem tree29_3_ok : checkTree (spec 20 44) [] coverTree790 = true := by
  tree_decide

/-- The cell tree of the base pair 579, words [20, 45]. -/
noncomputable def coverTree791 : Cover.Tree Split :=
  .cert (certificate4212)

theorem tree29_4_ok : checkTree (spec 20 45) [] coverTree791 = true := by
  tree_decide

/-- The cell tree of the base pair 580, words [20, 46]. -/
noncomputable def coverTree792 : Cover.Tree Split :=
  .cert (certificate4213)

theorem tree29_5_ok : checkTree (spec 20 46) [] coverTree792 = true := by
  tree_decide

/-- The cell tree of the base pair 581, words [20, 47]. -/
noncomputable def coverTree793 : Cover.Tree Split :=
  .cert (certificate4214)

theorem tree29_6_ok : checkTree (spec 20 47) [] coverTree793 = true := by
  tree_decide

/-- The cell tree of the base pair 582, words [20, 48]. -/
noncomputable def coverTree794 : Cover.Tree Split :=
  .cert (certificate4215)

theorem tree29_7_ok : checkTree (spec 20 48) [] coverTree794 = true := by
  tree_decide

/-- The cell tree of the base pair 583, words [20, 49]. -/
noncomputable def coverTree795 : Cover.Tree Split :=
  .cert (certificate4216)

theorem tree29_8_ok : checkTree (spec 20 49) [] coverTree795 = true := by
  tree_decide

/-- The cell tree of the base pair 584, words [20, 50]. -/
noncomputable def coverTree796 : Cover.Tree Split :=
  .cert (certificate4217)

theorem tree29_9_ok : checkTree (spec 20 50) [] coverTree796 = true := by
  tree_decide

/-- The cell tree of the base pair 585, words [20, 51]. -/
noncomputable def coverTree797 : Cover.Tree Split :=
  .cert (certificate4218)

theorem tree29_10_ok : checkTree (spec 20 51) [] coverTree797 = true := by
  tree_decide

/-- The cell tree of the base pair 586, words [21, 24]. -/
noncomputable def coverTree798 : Cover.Tree Split :=
  .cert (certificate4219)

theorem tree29_11_ok : checkTree (spec 21 24) [] coverTree798 = true := by
  tree_decide

/-- The cell tree of the base pair 587, words [21, 25]. -/
noncomputable def coverTree799 : Cover.Tree Split :=
  .cert (certificate4220)

theorem tree29_12_ok : checkTree (spec 21 25) [] coverTree799 = true := by
  tree_decide

/-- The cell tree of the base pair 588, words [21, 29]. -/
noncomputable def coverTree800 : Cover.Tree Split :=
  .cert (certificate4221)

theorem tree29_13_ok : checkTree (spec 21 29) [] coverTree800 = true := by
  tree_decide

/-- The cell tree of the base pair 589, words [21, 30]. -/
noncomputable def coverTree801 : Cover.Tree Split :=
  .cert (certificate4222)

theorem tree29_14_ok : checkTree (spec 21 30) [] coverTree801 = true := by
  tree_decide

/-- The cell tree of the base pair 590, words [21, 32]. -/
noncomputable def coverTree802 : Cover.Tree Split :=
  .cert (certificate4223)

theorem tree29_15_ok : checkTree (spec 21 32) [] coverTree802 = true := by
  tree_decide

/-- The cell tree of the base pair 591, words [21, 33]. -/
noncomputable def coverTree803 : Cover.Tree Split :=
  .cert (certificate4224)

theorem tree29_16_ok : checkTree (spec 21 33) [] coverTree803 = true := by
  tree_decide

/-- The cell tree of the base pair 592, words [21, 34]. -/
noncomputable def coverTree804 : Cover.Tree Split :=
  .cert (certificate4225)

theorem tree29_17_ok : checkTree (spec 21 34) [] coverTree804 = true := by
  tree_decide

/-- The cell tree of the base pair 593, words [21, 40]. -/
noncomputable def coverTree805 : Cover.Tree Split :=
  .cert (certificate4226)

theorem tree29_18_ok : checkTree (spec 21 40) [] coverTree805 = true := by
  tree_decide

/-- The cell tree of the base pair 594, words [21, 41]. -/
noncomputable def coverTree806 : Cover.Tree Split :=
  .cert (certificate4227)

theorem tree29_19_ok : checkTree (spec 21 41) [] coverTree806 = true := by
  tree_decide

/-- The cell tree of the base pair 595, words [21, 44]. -/
noncomputable def coverTree807 : Cover.Tree Split :=
  .cert (certificate4228)

theorem tree29_20_ok : checkTree (spec 21 44) [] coverTree807 = true := by
  tree_decide

/-- The cell tree of the base pair 596, words [21, 45]. -/
noncomputable def coverTree808 : Cover.Tree Split :=
  .cert (certificate4229)

theorem tree29_21_ok : checkTree (spec 21 45) [] coverTree808 = true := by
  tree_decide

/-- The base pairs of chunk 29 with their trees. -/
noncomputable def chunk29 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((20, 41), coverTree787),
    ((20, 42), coverTree788),
    ((20, 43), coverTree789),
    ((20, 44), coverTree790),
    ((20, 45), coverTree791),
    ((20, 46), coverTree792),
    ((20, 47), coverTree793),
    ((20, 48), coverTree794),
    ((20, 49), coverTree795),
    ((20, 50), coverTree796),
    ((20, 51), coverTree797),
    ((21, 24), coverTree798),
    ((21, 25), coverTree799),
    ((21, 29), coverTree800),
    ((21, 30), coverTree801),
    ((21, 32), coverTree802),
    ((21, 33), coverTree803),
    ((21, 34), coverTree804),
    ((21, 40), coverTree805),
    ((21, 41), coverTree806),
    ((21, 44), coverTree807),
    ((21, 45), coverTree808)]

theorem chunk29_ok :
    chunk29.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, tree29_0_ok, tree29_1_ok, tree29_2_ok,
      tree29_3_ok, tree29_4_ok, tree29_5_ok, tree29_6_ok, tree29_7_ok, tree29_8_ok, tree29_9_ok,
      tree29_10_ok, tree29_11_ok, tree29_12_ok, tree29_13_ok, tree29_14_ok, tree29_15_ok,
      tree29_16_ok, tree29_17_ok, tree29_18_ok, tree29_19_ok, tree29_20_ok, tree29_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
