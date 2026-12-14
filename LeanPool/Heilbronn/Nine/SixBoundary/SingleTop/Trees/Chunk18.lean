/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 18

The cell trees of 15 base pairs (2307 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 321, words [10, 25]. -/
noncomputable def tree18_0 : Cover.Tree Split :=
  .cert (certificate3954)

theorem tree18_0_ok : checkTree (spec 10 25) [] tree18_0 = true := by
  tree_decide

/-- The cell tree of the base pair 322, words [10, 28]. -/
noncomputable def tree18_1 : Cover.Tree Split :=
  .cert (certificate3955)

theorem tree18_1_ok : checkTree (spec 10 28) [] tree18_1 = true := by
  tree_decide

/-- The cell tree of the base pair 323, words [10, 29]. -/
noncomputable def tree18_2 : Cover.Tree Split :=
  .cert (certificate3956)

theorem tree18_2_ok : checkTree (spec 10 29) [] tree18_2 = true := by
  tree_decide

/-- The cell tree of the base pair 324, words [10, 30]. -/
noncomputable def tree18_3 : Cover.Tree Split :=
  .cert (certificate3957)

theorem tree18_3_ok : checkTree (spec 10 30) [] tree18_3 = true := by
  tree_decide

/-- The cell tree of the base pair 325, words [10, 31]. -/
noncomputable def tree18_4 : Cover.Tree Split :=
  .cert (certificate3958)

theorem tree18_4_ok : checkTree (spec 10 31) [] tree18_4 = true := by
  tree_decide

/-- The cell tree of the base pair 326, words [10, 32]. -/
noncomputable def tree18_5 : Cover.Tree Split :=
  .cert (certificate3959)

theorem tree18_5_ok : checkTree (spec 10 32) [] tree18_5 = true := by
  tree_decide

/-- The cell tree of the base pair 327, words [10, 33]. -/
noncomputable def tree18_6 : Cover.Tree Split :=
  .cert (certificate3960)

theorem tree18_6_ok : checkTree (spec 10 33) [] tree18_6 = true := by
  tree_decide

/-- The cell tree of the base pair 328, words [10, 34]. -/
noncomputable def tree18_7 : Cover.Tree Split :=
  .cert (certificate3961)

theorem tree18_7_ok : checkTree (spec 10 34) [] tree18_7 = true := by
  tree_decide

/-- The cell tree of the base pair 329, words [10, 38]. -/
noncomputable def tree18_8 : Cover.Tree Split :=
  .cert (certificate3962)

theorem tree18_8_ok : checkTree (spec 10 38) [] tree18_8 = true := by
  tree_decide

/-- The cell tree of the base pair 330, words [10, 39]. -/
noncomputable def tree18_9 : Cover.Tree Split :=
  .cert (certificate3963)

theorem tree18_9_ok : checkTree (spec 10 39) [] tree18_9 = true := by
  tree_decide

/-- The cell tree of the base pair 331, words [10, 40]. -/
noncomputable def tree18_10 : Cover.Tree Split :=
  .cert (certificate3964)

theorem tree18_10_ok : checkTree (spec 10 40) [] tree18_10 = true := by
  tree_decide

/-- The cell tree of the base pair 332, words [10, 41]. -/
noncomputable def tree18_11 : Cover.Tree Split :=
  .cert (certificate3965)

theorem tree18_11_ok : checkTree (spec 10 41) [] tree18_11 = true := by
  tree_decide

/-- The cell tree of the base pair 333, words [10, 42]. -/
noncomputable def tree18_12 : Cover.Tree Split :=
  .cert (certificate3966)

theorem tree18_12_ok : checkTree (spec 10 42) [] tree18_12 = true := by
  tree_decide

/-- The cell tree of the base pair 334, words [10, 43]. -/
noncomputable def tree18_13 : Cover.Tree Split :=
  .cert (certificate3967)

theorem tree18_13_ok : checkTree (spec 10 43) [] tree18_13 = true := by
  tree_decide

/-- The cell tree of the base pair 335, words [10, 44]. -/
noncomputable def tree18_14 : Cover.Tree Split :=
  .cert (certificate3968)

theorem tree18_14_ok : checkTree (spec 10 44) [] tree18_14 = true := by
  tree_decide

/-- The base pairs of chunk 18 with their trees. -/
noncomputable def chunk18 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((10, 25), tree18_0),
    ((10, 28), tree18_1),
    ((10, 29), tree18_2),
    ((10, 30), tree18_3),
    ((10, 31), tree18_4),
    ((10, 32), tree18_5),
    ((10, 33), tree18_6),
    ((10, 34), tree18_7),
    ((10, 38), tree18_8),
    ((10, 39), tree18_9),
    ((10, 40), tree18_10),
    ((10, 41), tree18_11),
    ((10, 42), tree18_12),
    ((10, 43), tree18_13),
    ((10, 44), tree18_14)]

theorem chunk18_ok :
    chunk18.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, tree18_0_ok, tree18_1_ok, tree18_2_ok,
      tree18_3_ok, tree18_4_ok, tree18_5_ok, tree18_6_ok, tree18_7_ok, tree18_8_ok, tree18_9_ok,
      tree18_10_ok, tree18_11_ok, tree18_12_ok, tree18_13_ok, tree18_14_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
