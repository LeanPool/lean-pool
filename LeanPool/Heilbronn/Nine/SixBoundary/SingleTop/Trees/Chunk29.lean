/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree29_0 : Cover.Tree Split :=
  .cert (certificate4208)

theorem tree29_0_ok : checkTree (spec 20 41) [] tree29_0 = true := by
  tree_decide

/-- The cell tree of the base pair 576, words [20, 42]. -/
noncomputable def tree29_1 : Cover.Tree Split :=
  .cert (certificate4209)

theorem tree29_1_ok : checkTree (spec 20 42) [] tree29_1 = true := by
  tree_decide

/-- The cell tree of the base pair 577, words [20, 43]. -/
noncomputable def tree29_2 : Cover.Tree Split :=
  .cert (certificate4210)

theorem tree29_2_ok : checkTree (spec 20 43) [] tree29_2 = true := by
  tree_decide

/-- The cell tree of the base pair 578, words [20, 44]. -/
noncomputable def tree29_3 : Cover.Tree Split :=
  .cert (certificate4211)

theorem tree29_3_ok : checkTree (spec 20 44) [] tree29_3 = true := by
  tree_decide

/-- The cell tree of the base pair 579, words [20, 45]. -/
noncomputable def tree29_4 : Cover.Tree Split :=
  .cert (certificate4212)

theorem tree29_4_ok : checkTree (spec 20 45) [] tree29_4 = true := by
  tree_decide

/-- The cell tree of the base pair 580, words [20, 46]. -/
noncomputable def tree29_5 : Cover.Tree Split :=
  .cert (certificate4213)

theorem tree29_5_ok : checkTree (spec 20 46) [] tree29_5 = true := by
  tree_decide

/-- The cell tree of the base pair 581, words [20, 47]. -/
noncomputable def tree29_6 : Cover.Tree Split :=
  .cert (certificate4214)

theorem tree29_6_ok : checkTree (spec 20 47) [] tree29_6 = true := by
  tree_decide

/-- The cell tree of the base pair 582, words [20, 48]. -/
noncomputable def tree29_7 : Cover.Tree Split :=
  .cert (certificate4215)

theorem tree29_7_ok : checkTree (spec 20 48) [] tree29_7 = true := by
  tree_decide

/-- The cell tree of the base pair 583, words [20, 49]. -/
noncomputable def tree29_8 : Cover.Tree Split :=
  .cert (certificate4216)

theorem tree29_8_ok : checkTree (spec 20 49) [] tree29_8 = true := by
  tree_decide

/-- The cell tree of the base pair 584, words [20, 50]. -/
noncomputable def tree29_9 : Cover.Tree Split :=
  .cert (certificate4217)

theorem tree29_9_ok : checkTree (spec 20 50) [] tree29_9 = true := by
  tree_decide

/-- The cell tree of the base pair 585, words [20, 51]. -/
noncomputable def tree29_10 : Cover.Tree Split :=
  .cert (certificate4218)

theorem tree29_10_ok : checkTree (spec 20 51) [] tree29_10 = true := by
  tree_decide

/-- The cell tree of the base pair 586, words [21, 24]. -/
noncomputable def tree29_11 : Cover.Tree Split :=
  .cert (certificate4219)

theorem tree29_11_ok : checkTree (spec 21 24) [] tree29_11 = true := by
  tree_decide

/-- The cell tree of the base pair 587, words [21, 25]. -/
noncomputable def tree29_12 : Cover.Tree Split :=
  .cert (certificate4220)

theorem tree29_12_ok : checkTree (spec 21 25) [] tree29_12 = true := by
  tree_decide

/-- The cell tree of the base pair 588, words [21, 29]. -/
noncomputable def tree29_13 : Cover.Tree Split :=
  .cert (certificate4221)

theorem tree29_13_ok : checkTree (spec 21 29) [] tree29_13 = true := by
  tree_decide

/-- The cell tree of the base pair 589, words [21, 30]. -/
noncomputable def tree29_14 : Cover.Tree Split :=
  .cert (certificate4222)

theorem tree29_14_ok : checkTree (spec 21 30) [] tree29_14 = true := by
  tree_decide

/-- The cell tree of the base pair 590, words [21, 32]. -/
noncomputable def tree29_15 : Cover.Tree Split :=
  .cert (certificate4223)

theorem tree29_15_ok : checkTree (spec 21 32) [] tree29_15 = true := by
  tree_decide

/-- The cell tree of the base pair 591, words [21, 33]. -/
noncomputable def tree29_16 : Cover.Tree Split :=
  .cert (certificate4224)

theorem tree29_16_ok : checkTree (spec 21 33) [] tree29_16 = true := by
  tree_decide

/-- The cell tree of the base pair 592, words [21, 34]. -/
noncomputable def tree29_17 : Cover.Tree Split :=
  .cert (certificate4225)

theorem tree29_17_ok : checkTree (spec 21 34) [] tree29_17 = true := by
  tree_decide

/-- The cell tree of the base pair 593, words [21, 40]. -/
noncomputable def tree29_18 : Cover.Tree Split :=
  .cert (certificate4226)

theorem tree29_18_ok : checkTree (spec 21 40) [] tree29_18 = true := by
  tree_decide

/-- The cell tree of the base pair 594, words [21, 41]. -/
noncomputable def tree29_19 : Cover.Tree Split :=
  .cert (certificate4227)

theorem tree29_19_ok : checkTree (spec 21 41) [] tree29_19 = true := by
  tree_decide

/-- The cell tree of the base pair 595, words [21, 44]. -/
noncomputable def tree29_20 : Cover.Tree Split :=
  .cert (certificate4228)

theorem tree29_20_ok : checkTree (spec 21 44) [] tree29_20 = true := by
  tree_decide

/-- The cell tree of the base pair 596, words [21, 45]. -/
noncomputable def tree29_21 : Cover.Tree Split :=
  .cert (certificate4229)

theorem tree29_21_ok : checkTree (spec 21 45) [] tree29_21 = true := by
  tree_decide

/-- The base pairs of chunk 29 with their trees. -/
noncomputable def chunk29 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((20, 41), tree29_0),
    ((20, 42), tree29_1),
    ((20, 43), tree29_2),
    ((20, 44), tree29_3),
    ((20, 45), tree29_4),
    ((20, 46), tree29_5),
    ((20, 47), tree29_6),
    ((20, 48), tree29_7),
    ((20, 49), tree29_8),
    ((20, 50), tree29_9),
    ((20, 51), tree29_10),
    ((21, 24), tree29_11),
    ((21, 25), tree29_12),
    ((21, 29), tree29_13),
    ((21, 30), tree29_14),
    ((21, 32), tree29_15),
    ((21, 33), tree29_16),
    ((21, 34), tree29_17),
    ((21, 40), tree29_18),
    ((21, 41), tree29_19),
    ((21, 44), tree29_20),
    ((21, 45), tree29_21)]

theorem chunk29_ok :
    chunk29.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, tree29_0_ok, tree29_1_ok, tree29_2_ok,
      tree29_3_ok, tree29_4_ok, tree29_5_ok, tree29_6_ok, tree29_7_ok, tree29_8_ok, tree29_9_ok,
      tree29_10_ok, tree29_11_ok, tree29_12_ok, tree29_13_ok, tree29_14_ok, tree29_15_ok,
      tree29_16_ok, tree29_17_ok, tree29_18_ok, tree29_19_ok, tree29_20_ok, tree29_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
