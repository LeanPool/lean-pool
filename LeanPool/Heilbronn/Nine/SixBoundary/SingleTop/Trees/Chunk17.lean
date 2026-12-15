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

/-! # Single-top cover, chunk 17

The cell trees of 24 base pairs (2476 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 297, words [9, 34]. -/
noncomputable def coverTree509 : Cover.Tree Split :=
  .cert (certificate3930)

theorem tree17_0_ok : checkTree (spec 9 34) [] coverTree509 = true := by
  tree_decide

/-- The cell tree of the base pair 298, words [9, 38]. -/
noncomputable def coverTree510 : Cover.Tree Split :=
  .cert (certificate3931)

theorem tree17_1_ok : checkTree (spec 9 38) [] coverTree510 = true := by
  tree_decide

/-- The cell tree of the base pair 299, words [9, 39]. -/
noncomputable def coverTree511 : Cover.Tree Split :=
  .cert (certificate3932)

theorem tree17_2_ok : checkTree (spec 9 39) [] coverTree511 = true := by
  tree_decide

/-- The cell tree of the base pair 300, words [9, 40]. -/
noncomputable def coverTree512 : Cover.Tree Split :=
  .cert (certificate3933)

theorem tree17_3_ok : checkTree (spec 9 40) [] coverTree512 = true := by
  tree_decide

/-- The cell tree of the base pair 301, words [9, 41]. -/
noncomputable def coverTree513 : Cover.Tree Split :=
  .cert (certificate3934)

theorem tree17_4_ok : checkTree (spec 9 41) [] coverTree513 = true := by
  tree_decide

/-- The cell tree of the base pair 302, words [9, 42]. -/
noncomputable def coverTree514 : Cover.Tree Split :=
  .cert (certificate3935)

theorem tree17_5_ok : checkTree (spec 9 42) [] coverTree514 = true := by
  tree_decide

/-- The cell tree of the base pair 303, words [9, 43]. -/
noncomputable def coverTree515 : Cover.Tree Split :=
  .cert (certificate3936)

theorem tree17_6_ok : checkTree (spec 9 43) [] coverTree515 = true := by
  tree_decide

/-- The cell tree of the base pair 304, words [9, 44]. -/
noncomputable def coverTree516 : Cover.Tree Split :=
  .cert (certificate3937)

theorem tree17_7_ok : checkTree (spec 9 44) [] coverTree516 = true := by
  tree_decide

/-- The cell tree of the base pair 305, words [9, 45]. -/
noncomputable def coverTree517 : Cover.Tree Split :=
  .cert (certificate3938)

theorem tree17_8_ok : checkTree (spec 9 45) [] coverTree517 = true := by
  tree_decide

/-- The cell tree of the base pair 306, words [9, 46]. -/
noncomputable def coverTree518 : Cover.Tree Split :=
  .cert (certificate3939)

theorem tree17_9_ok : checkTree (spec 9 46) [] coverTree518 = true := by
  tree_decide

/-- The cell tree of the base pair 307, words [9, 47]. -/
noncomputable def coverTree519 : Cover.Tree Split :=
  .cert (certificate3940)

theorem tree17_10_ok : checkTree (spec 9 47) [] coverTree519 = true := by
  tree_decide

/-- The cell tree of the base pair 308, words [9, 48]. -/
noncomputable def coverTree520 : Cover.Tree Split :=
  .cert (certificate3941)

theorem tree17_11_ok : checkTree (spec 9 48) [] coverTree520 = true := by
  tree_decide

/-- The cell tree of the base pair 309, words [9, 49]. -/
noncomputable def coverTree521 : Cover.Tree Split :=
  .cert (certificate3942)

theorem tree17_12_ok : checkTree (spec 9 49) [] coverTree521 = true := by
  tree_decide

/-- The cell tree of the base pair 310, words [9, 50]. -/
noncomputable def coverTree522 : Cover.Tree Split :=
  .cert (certificate3943)

theorem tree17_13_ok : checkTree (spec 9 50) [] coverTree522 = true := by
  tree_decide

/-- The cell tree of the base pair 311, words [9, 51]. -/
noncomputable def coverTree523 : Cover.Tree Split :=
  .cert (certificate3944)

theorem tree17_14_ok : checkTree (spec 9 51) [] coverTree523 = true := by
  tree_decide

/-- The cell tree of the base pair 312, words [10, 11]. -/
noncomputable def coverTree524 : Cover.Tree Split :=
  .cert (certificate3945)

theorem tree17_15_ok : checkTree (spec 10 11) [] coverTree524 = true := by
  tree_decide

/-- The cell tree of the base pair 313, words [10, 12]. -/
noncomputable def coverTree525 : Cover.Tree Split :=
  .cert (certificate3946)

theorem tree17_16_ok : checkTree (spec 10 12) [] coverTree525 = true := by
  tree_decide

/-- The cell tree of the base pair 314, words [10, 14]. -/
noncomputable def coverTree526 : Cover.Tree Split :=
  .cert (certificate3947)

theorem tree17_17_ok : checkTree (spec 10 14) [] coverTree526 = true := by
  tree_decide

/-- The cell tree of the base pair 315, words [10, 15]. -/
noncomputable def coverTree527 : Cover.Tree Split :=
  .cert (certificate3948)

theorem tree17_18_ok : checkTree (spec 10 15) [] coverTree527 = true := by
  tree_decide

/-- The cell tree of the base pair 316, words [10, 16]. -/
noncomputable def coverTree528 : Cover.Tree Split :=
  .cert (certificate3949)

theorem tree17_19_ok : checkTree (spec 10 16) [] coverTree528 = true := by
  tree_decide

/-- The cell tree of the base pair 317, words [10, 17]. -/
noncomputable def coverTree529 : Cover.Tree Split :=
  .cert (certificate3950)

theorem tree17_20_ok : checkTree (spec 10 17) [] coverTree529 = true := by
  tree_decide

/-- The cell tree of the base pair 318, words [10, 18]. -/
noncomputable def coverTree530 : Cover.Tree Split :=
  .cert (certificate3951)

theorem tree17_21_ok : checkTree (spec 10 18) [] coverTree530 = true := by
  tree_decide

/-- The cell tree of the base pair 319, words [10, 23]. -/
noncomputable def coverTree531 : Cover.Tree Split :=
  .cert (certificate3952)

theorem tree17_22_ok : checkTree (spec 10 23) [] coverTree531 = true := by
  tree_decide

/-- The cell tree of the base pair 320, words [10, 24]. -/
noncomputable def coverTree532 : Cover.Tree Split :=
  .cert (certificate3953)

theorem tree17_23_ok : checkTree (spec 10 24) [] coverTree532 = true := by
  tree_decide

/-- The base pairs of chunk 17 with their trees. -/
noncomputable def chunk17 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((9, 34), coverTree509),
    ((9, 38), coverTree510),
    ((9, 39), coverTree511),
    ((9, 40), coverTree512),
    ((9, 41), coverTree513),
    ((9, 42), coverTree514),
    ((9, 43), coverTree515),
    ((9, 44), coverTree516),
    ((9, 45), coverTree517),
    ((9, 46), coverTree518),
    ((9, 47), coverTree519),
    ((9, 48), coverTree520),
    ((9, 49), coverTree521),
    ((9, 50), coverTree522),
    ((9, 51), coverTree523),
    ((10, 11), coverTree524),
    ((10, 12), coverTree525),
    ((10, 14), coverTree526),
    ((10, 15), coverTree527),
    ((10, 16), coverTree528),
    ((10, 17), coverTree529),
    ((10, 18), coverTree530),
    ((10, 23), coverTree531),
    ((10, 24), coverTree532)]

theorem chunk17_ok :
    chunk17.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, tree17_0_ok, tree17_1_ok, tree17_2_ok,
      tree17_3_ok, tree17_4_ok, tree17_5_ok, tree17_6_ok, tree17_7_ok, tree17_8_ok, tree17_9_ok,
      tree17_10_ok, tree17_11_ok, tree17_12_ok, tree17_13_ok, tree17_14_ok, tree17_15_ok,
      tree17_16_ok, tree17_17_ok, tree17_18_ok, tree17_19_ok, tree17_20_ok, tree17_21_ok,
      tree17_22_ok, tree17_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
