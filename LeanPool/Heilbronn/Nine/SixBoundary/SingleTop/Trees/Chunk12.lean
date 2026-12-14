/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 12

The cell trees of 17 base pairs (2332 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 225, words [7, 15]. -/
noncomputable def coverTree426 : Cover.Tree Split :=
  .cert (certificate3851)

theorem tree12_0_ok : checkTree (spec 7 15) [] coverTree426 = true := by
  tree_decide

/-- The cell tree of the base pair 226, words [7, 17]. -/
noncomputable def coverTree427 : Cover.Tree Split :=
  .cert (certificate3852)

theorem tree12_1_ok : checkTree (spec 7 17) [] coverTree427 = true := by
  tree_decide

/-- The cell tree of the base pair 227, words [7, 18]. -/
noncomputable def coverTree428 : Cover.Tree Split :=
  .cert (certificate3853)

theorem tree12_2_ok : checkTree (spec 7 18) [] coverTree428 = true := by
  tree_decide

/-- The cell tree of the base pair 228, words [7, 19]. -/
noncomputable def coverTree429 : Cover.Tree Split :=
  .cert (certificate3854)

theorem tree12_3_ok : checkTree (spec 7 19) [] coverTree429 = true := by
  tree_decide

/-- The cell tree of the base pair 229, words [7, 21]. -/
noncomputable def coverTree430 : Cover.Tree Split :=
  .cert (certificate3855)

theorem tree12_4_ok : checkTree (spec 7 21) [] coverTree430 = true := by
  tree_decide

/-- The cell tree of the base pair 230, words [7, 23]. -/
noncomputable def coverTree431 : Cover.Tree Split :=
  .cert (certificate3856)

theorem tree12_5_ok : checkTree (spec 7 23) [] coverTree431 = true := by
  tree_decide

/-- The cell tree of the base pair 231, words [7, 25]. -/
noncomputable def coverTree432 : Cover.Tree Split :=
  .cert (certificate3857)

theorem tree12_6_ok : checkTree (spec 7 25) [] coverTree432 = true := by
  tree_decide

/-- The cell tree of the base pair 232, words [7, 26]. -/
noncomputable def coverTree433 : Cover.Tree Split :=
  .cert (certificate3858)

theorem tree12_7_ok : checkTree (spec 7 26) [] coverTree433 = true := by
  tree_decide

/-- The cell tree of the base pair 233, words [7, 28]. -/
noncomputable def coverTree434 : Cover.Tree Split :=
  .cert (certificate3859)

theorem tree12_8_ok : checkTree (spec 7 28) [] coverTree434 = true := by
  tree_decide

/-- The cell tree of the base pair 234, words [7, 30]. -/
noncomputable def coverTree435 : Cover.Tree Split :=
  .cert (certificate3860)

theorem tree12_9_ok : checkTree (spec 7 30) [] coverTree435 = true := by
  tree_decide

/-- The cell tree of the base pair 235, words [7, 31]. -/
noncomputable def coverTree436 : Cover.Tree Split :=
  .cert (certificate3861)

theorem tree12_10_ok : checkTree (spec 7 31) [] coverTree436 = true := by
  tree_decide

/-- The cell tree of the base pair 236, words [7, 33]. -/
noncomputable def coverTree437 : Cover.Tree Split :=
  .cert (certificate3862)

theorem tree12_11_ok : checkTree (spec 7 33) [] coverTree437 = true := by
  tree_decide

/-- The cell tree of the base pair 237, words [7, 34]. -/
noncomputable def coverTree438 : Cover.Tree Split :=
  .cert (certificate3863)

theorem tree12_12_ok : checkTree (spec 7 34) [] coverTree438 = true := by
  tree_decide

/-- The cell tree of the base pair 238, words [7, 35]. -/
noncomputable def coverTree439 : Cover.Tree Split :=
  .cert (certificate3864)

theorem tree12_13_ok : checkTree (spec 7 35) [] coverTree439 = true := by
  tree_decide

/-- The cell tree of the base pair 239, words [7, 36]. -/
noncomputable def coverTree440 : Cover.Tree Split :=
  .cert (certificate3865)

theorem tree12_14_ok : checkTree (spec 7 36) [] coverTree440 = true := by
  tree_decide

/-- The cell tree of the base pair 240, words [7, 38]. -/
noncomputable def coverTree441 : Cover.Tree Split :=
  .cert (certificate3866)

theorem tree12_15_ok : checkTree (spec 7 38) [] coverTree441 = true := by
  tree_decide

/-- The cell tree of the base pair 241, words [7, 39]. -/
noncomputable def coverTree442 : Cover.Tree Split :=
  .cert (certificate3867)

theorem tree12_16_ok : checkTree (spec 7 39) [] coverTree442 = true := by
  tree_decide

/-- The base pairs of chunk 12 with their trees. -/
noncomputable def chunk12 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((7, 15), coverTree426),
    ((7, 17), coverTree427),
    ((7, 18), coverTree428),
    ((7, 19), coverTree429),
    ((7, 21), coverTree430),
    ((7, 23), coverTree431),
    ((7, 25), coverTree432),
    ((7, 26), coverTree433),
    ((7, 28), coverTree434),
    ((7, 30), coverTree435),
    ((7, 31), coverTree436),
    ((7, 33), coverTree437),
    ((7, 34), coverTree438),
    ((7, 35), coverTree439),
    ((7, 36), coverTree440),
    ((7, 38), coverTree441),
    ((7, 39), coverTree442)]

theorem chunk12_ok :
    chunk12.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, tree12_0_ok, tree12_1_ok, tree12_2_ok,
      tree12_3_ok, tree12_4_ok, tree12_5_ok, tree12_6_ok, tree12_7_ok, tree12_8_ok, tree12_9_ok,
      tree12_10_ok, tree12_11_ok, tree12_12_ok, tree12_13_ok, tree12_14_ok, tree12_15_ok,
      tree12_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
