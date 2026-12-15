/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree533 : Cover.Tree Split :=
  .cert (certificate3954)

theorem tree18_0_ok : checkTree (spec 10 25) [] coverTree533 = true := by
  tree_decide

/-- The cell tree of the base pair 322, words [10, 28]. -/
noncomputable def coverTree534 : Cover.Tree Split :=
  .cert (certificate3955)

theorem tree18_1_ok : checkTree (spec 10 28) [] coverTree534 = true := by
  tree_decide

/-- The cell tree of the base pair 323, words [10, 29]. -/
noncomputable def coverTree535 : Cover.Tree Split :=
  .cert (certificate3956)

theorem tree18_2_ok : checkTree (spec 10 29) [] coverTree535 = true := by
  tree_decide

/-- The cell tree of the base pair 324, words [10, 30]. -/
noncomputable def coverTree536 : Cover.Tree Split :=
  .cert (certificate3957)

theorem tree18_3_ok : checkTree (spec 10 30) [] coverTree536 = true := by
  tree_decide

/-- The cell tree of the base pair 325, words [10, 31]. -/
noncomputable def coverTree537 : Cover.Tree Split :=
  .cert (certificate3958)

theorem tree18_4_ok : checkTree (spec 10 31) [] coverTree537 = true := by
  tree_decide

/-- The cell tree of the base pair 326, words [10, 32]. -/
noncomputable def coverTree538 : Cover.Tree Split :=
  .cert (certificate3959)

theorem tree18_5_ok : checkTree (spec 10 32) [] coverTree538 = true := by
  tree_decide

/-- The cell tree of the base pair 327, words [10, 33]. -/
noncomputable def coverTree539 : Cover.Tree Split :=
  .cert (certificate3960)

theorem tree18_6_ok : checkTree (spec 10 33) [] coverTree539 = true := by
  tree_decide

/-- The cell tree of the base pair 328, words [10, 34]. -/
noncomputable def coverTree540 : Cover.Tree Split :=
  .cert (certificate3961)

theorem tree18_7_ok : checkTree (spec 10 34) [] coverTree540 = true := by
  tree_decide

/-- The cell tree of the base pair 329, words [10, 38]. -/
noncomputable def coverTree541 : Cover.Tree Split :=
  .cert (certificate3962)

theorem tree18_8_ok : checkTree (spec 10 38) [] coverTree541 = true := by
  tree_decide

/-- The cell tree of the base pair 330, words [10, 39]. -/
noncomputable def coverTree542 : Cover.Tree Split :=
  .cert (certificate3963)

theorem tree18_9_ok : checkTree (spec 10 39) [] coverTree542 = true := by
  tree_decide

/-- The cell tree of the base pair 331, words [10, 40]. -/
noncomputable def coverTree543 : Cover.Tree Split :=
  .cert (certificate3964)

theorem tree18_10_ok : checkTree (spec 10 40) [] coverTree543 = true := by
  tree_decide

/-- The cell tree of the base pair 332, words [10, 41]. -/
noncomputable def coverTree544 : Cover.Tree Split :=
  .cert (certificate3965)

theorem tree18_11_ok : checkTree (spec 10 41) [] coverTree544 = true := by
  tree_decide

/-- The cell tree of the base pair 333, words [10, 42]. -/
noncomputable def coverTree545 : Cover.Tree Split :=
  .cert (certificate3966)

theorem tree18_12_ok : checkTree (spec 10 42) [] coverTree545 = true := by
  tree_decide

/-- The cell tree of the base pair 334, words [10, 43]. -/
noncomputable def coverTree546 : Cover.Tree Split :=
  .cert (certificate3967)

theorem tree18_13_ok : checkTree (spec 10 43) [] coverTree546 = true := by
  tree_decide

/-- The cell tree of the base pair 335, words [10, 44]. -/
noncomputable def coverTree547 : Cover.Tree Split :=
  .cert (certificate3968)

theorem tree18_14_ok : checkTree (spec 10 44) [] coverTree547 = true := by
  tree_decide

/-- The base pairs of chunk 18 with their trees. -/
noncomputable def chunk18 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((10, 25), coverTree533),
    ((10, 28), coverTree534),
    ((10, 29), coverTree535),
    ((10, 30), coverTree536),
    ((10, 31), coverTree537),
    ((10, 32), coverTree538),
    ((10, 33), coverTree539),
    ((10, 34), coverTree540),
    ((10, 38), coverTree541),
    ((10, 39), coverTree542),
    ((10, 40), coverTree543),
    ((10, 41), coverTree544),
    ((10, 42), coverTree545),
    ((10, 43), coverTree546),
    ((10, 44), coverTree547)]

theorem chunk18_ok :
    chunk18.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, tree18_0_ok, tree18_1_ok, tree18_2_ok,
      tree18_3_ok, tree18_4_ok, tree18_5_ok, tree18_6_ok, tree18_7_ok, tree18_8_ok, tree18_9_ok,
      tree18_10_ok, tree18_11_ok, tree18_12_ok, tree18_13_ok, tree18_14_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
