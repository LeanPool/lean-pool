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

/-! # Single-top cover, chunk 20

The cell trees of 25 base pairs (2374 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 358, words [11, 35]. -/
noncomputable def coverTree570 : Cover.Tree Split :=
  .cert (certificate3991)

theorem tree20_0_ok : checkTree (spec 11 35) [] coverTree570 = true := by
  tree_decide

/-- The cell tree of the base pair 359, words [11, 36]. -/
noncomputable def coverTree571 : Cover.Tree Split :=
  .cert (certificate3992)

theorem tree20_1_ok : checkTree (spec 11 36) [] coverTree571 = true := by
  tree_decide

/-- The cell tree of the base pair 360, words [11, 38]. -/
noncomputable def coverTree572 : Cover.Tree Split :=
  .cert (certificate3993)

theorem tree20_2_ok : checkTree (spec 11 38) [] coverTree572 = true := by
  tree_decide

/-- The cell tree of the base pair 361, words [11, 39]. -/
noncomputable def coverTree573 : Cover.Tree Split :=
  .cert (certificate3994)

theorem tree20_3_ok : checkTree (spec 11 39) [] coverTree573 = true := by
  tree_decide

/-- The cell tree of the base pair 362, words [11, 41]. -/
noncomputable def coverTree574 : Cover.Tree Split :=
  .cert (certificate3995)

theorem tree20_4_ok : checkTree (spec 11 41) [] coverTree574 = true := by
  tree_decide

/-- The cell tree of the base pair 363, words [11, 42]. -/
noncomputable def coverTree575 : Cover.Tree Split :=
  .cert (certificate3996)

theorem tree20_5_ok : checkTree (spec 11 42) [] coverTree575 = true := by
  tree_decide

/-- The cell tree of the base pair 364, words [11, 43]. -/
noncomputable def coverTree576 : Cover.Tree Split :=
  .cert (certificate3997)

theorem tree20_6_ok : checkTree (spec 11 43) [] coverTree576 = true := by
  tree_decide

/-- The cell tree of the base pair 365, words [11, 45]. -/
noncomputable def coverTree577 : Cover.Tree Split :=
  .cert (certificate3998)

theorem tree20_7_ok : checkTree (spec 11 45) [] coverTree577 = true := by
  tree_decide

/-- The cell tree of the base pair 366, words [11, 46]. -/
noncomputable def coverTree578 : Cover.Tree Split :=
  .cert (certificate3999)

theorem tree20_8_ok : checkTree (spec 11 46) [] coverTree578 = true := by
  tree_decide

/-- The cell tree of the base pair 367, words [11, 47]. -/
noncomputable def coverTree579 : Cover.Tree Split :=
  .cert (certificate4000)

theorem tree20_9_ok : checkTree (spec 11 47) [] coverTree579 = true := by
  tree_decide

/-- The cell tree of the base pair 368, words [11, 48]. -/
noncomputable def coverTree580 : Cover.Tree Split :=
  .cert (certificate4001)

theorem tree20_10_ok : checkTree (spec 11 48) [] coverTree580 = true := by
  tree_decide

/-- The cell tree of the base pair 369, words [11, 50]. -/
noncomputable def coverTree581 : Cover.Tree Split :=
  .cert (certificate4002)

theorem tree20_11_ok : checkTree (spec 11 50) [] coverTree581 = true := by
  tree_decide

/-- The cell tree of the base pair 370, words [11, 51]. -/
noncomputable def coverTree582 : Cover.Tree Split :=
  .cert (certificate4003)

theorem tree20_12_ok : checkTree (spec 11 51) [] coverTree582 = true := by
  tree_decide

/-- The cell tree of the base pair 371, words [12, 13]. -/
noncomputable def coverTree583 : Cover.Tree Split :=
  .cert (certificate4004)

theorem tree20_13_ok : checkTree (spec 12 13) [] coverTree583 = true := by
  tree_decide

/-- The cell tree of the base pair 372, words [12, 14]. -/
noncomputable def coverTree584 : Cover.Tree Split :=
  .cert (certificate4005)

theorem tree20_14_ok : checkTree (spec 12 14) [] coverTree584 = true := by
  tree_decide

/-- The cell tree of the base pair 373, words [12, 16]. -/
noncomputable def coverTree585 : Cover.Tree Split :=
  .cert (certificate4006)

theorem tree20_15_ok : checkTree (spec 12 16) [] coverTree585 = true := by
  tree_decide

/-- The cell tree of the base pair 374, words [12, 19]. -/
noncomputable def coverTree586 : Cover.Tree Split :=
  .cert (certificate4007)

theorem tree20_16_ok : checkTree (spec 12 19) [] coverTree586 = true := by
  tree_decide

/-- The cell tree of the base pair 375, words [12, 20]. -/
noncomputable def coverTree587 : Cover.Tree Split :=
  .cert (certificate4008)

theorem tree20_17_ok : checkTree (spec 12 20) [] coverTree587 = true := by
  tree_decide

/-- The cell tree of the base pair 376, words [12, 21]. -/
noncomputable def coverTree588 : Cover.Tree Split :=
  .cert (certificate4009)

theorem tree20_18_ok : checkTree (spec 12 21) [] coverTree588 = true := by
  tree_decide

/-- The cell tree of the base pair 377, words [12, 22]. -/
noncomputable def coverTree589 : Cover.Tree Split :=
  .cert (certificate4010)

theorem tree20_19_ok : checkTree (spec 12 22) [] coverTree589 = true := by
  tree_decide

/-- The cell tree of the base pair 378, words [12, 23]. -/
noncomputable def coverTree590 : Cover.Tree Split :=
  .cert (certificate4011)

theorem tree20_20_ok : checkTree (spec 12 23) [] coverTree590 = true := by
  tree_decide

/-- The cell tree of the base pair 379, words [12, 24]. -/
noncomputable def coverTree591 : Cover.Tree Split :=
  .cert (certificate4012)

theorem tree20_21_ok : checkTree (spec 12 24) [] coverTree591 = true := by
  tree_decide

/-- The cell tree of the base pair 380, words [12, 26]. -/
noncomputable def coverTree592 : Cover.Tree Split :=
  .cert (certificate4013)

theorem tree20_22_ok : checkTree (spec 12 26) [] coverTree592 = true := by
  tree_decide

/-- The cell tree of the base pair 381, words [12, 27]. -/
noncomputable def coverTree593 : Cover.Tree Split :=
  .cert (certificate4014)

theorem tree20_23_ok : checkTree (spec 12 27) [] coverTree593 = true := by
  tree_decide

/-- The cell tree of the base pair 382, words [12, 28]. -/
noncomputable def coverTree594 : Cover.Tree Split :=
  .cert (certificate4015)

theorem tree20_24_ok : checkTree (spec 12 28) [] coverTree594 = true := by
  tree_decide

/-- The base pairs of chunk 20 with their trees. -/
noncomputable def chunk20 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((11, 35), coverTree570),
    ((11, 36), coverTree571),
    ((11, 38), coverTree572),
    ((11, 39), coverTree573),
    ((11, 41), coverTree574),
    ((11, 42), coverTree575),
    ((11, 43), coverTree576),
    ((11, 45), coverTree577),
    ((11, 46), coverTree578),
    ((11, 47), coverTree579),
    ((11, 48), coverTree580),
    ((11, 50), coverTree581),
    ((11, 51), coverTree582),
    ((12, 13), coverTree583),
    ((12, 14), coverTree584),
    ((12, 16), coverTree585),
    ((12, 19), coverTree586),
    ((12, 20), coverTree587),
    ((12, 21), coverTree588),
    ((12, 22), coverTree589),
    ((12, 23), coverTree590),
    ((12, 24), coverTree591),
    ((12, 26), coverTree592),
    ((12, 27), coverTree593),
    ((12, 28), coverTree594)]

theorem chunk20_ok :
    chunk20.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, tree20_0_ok, tree20_1_ok, tree20_2_ok,
      tree20_3_ok, tree20_4_ok, tree20_5_ok, tree20_6_ok, tree20_7_ok, tree20_8_ok, tree20_9_ok,
      tree20_10_ok, tree20_11_ok, tree20_12_ok, tree20_13_ok, tree20_14_ok, tree20_15_ok,
      tree20_16_ok, tree20_17_ok, tree20_18_ok, tree20_19_ok, tree20_20_ok, tree20_21_ok,
      tree20_22_ok, tree20_23_ok, tree20_24_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
