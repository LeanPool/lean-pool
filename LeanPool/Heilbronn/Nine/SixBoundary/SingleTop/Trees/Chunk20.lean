/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree20_0 : Cover.Tree Split :=
  .cert (certificate3991)

theorem tree20_0_ok : checkTree (spec 11 35) [] tree20_0 = true := by
  tree_decide

/-- The cell tree of the base pair 359, words [11, 36]. -/
noncomputable def tree20_1 : Cover.Tree Split :=
  .cert (certificate3992)

theorem tree20_1_ok : checkTree (spec 11 36) [] tree20_1 = true := by
  tree_decide

/-- The cell tree of the base pair 360, words [11, 38]. -/
noncomputable def tree20_2 : Cover.Tree Split :=
  .cert (certificate3993)

theorem tree20_2_ok : checkTree (spec 11 38) [] tree20_2 = true := by
  tree_decide

/-- The cell tree of the base pair 361, words [11, 39]. -/
noncomputable def tree20_3 : Cover.Tree Split :=
  .cert (certificate3994)

theorem tree20_3_ok : checkTree (spec 11 39) [] tree20_3 = true := by
  tree_decide

/-- The cell tree of the base pair 362, words [11, 41]. -/
noncomputable def tree20_4 : Cover.Tree Split :=
  .cert (certificate3995)

theorem tree20_4_ok : checkTree (spec 11 41) [] tree20_4 = true := by
  tree_decide

/-- The cell tree of the base pair 363, words [11, 42]. -/
noncomputable def tree20_5 : Cover.Tree Split :=
  .cert (certificate3996)

theorem tree20_5_ok : checkTree (spec 11 42) [] tree20_5 = true := by
  tree_decide

/-- The cell tree of the base pair 364, words [11, 43]. -/
noncomputable def tree20_6 : Cover.Tree Split :=
  .cert (certificate3997)

theorem tree20_6_ok : checkTree (spec 11 43) [] tree20_6 = true := by
  tree_decide

/-- The cell tree of the base pair 365, words [11, 45]. -/
noncomputable def tree20_7 : Cover.Tree Split :=
  .cert (certificate3998)

theorem tree20_7_ok : checkTree (spec 11 45) [] tree20_7 = true := by
  tree_decide

/-- The cell tree of the base pair 366, words [11, 46]. -/
noncomputable def tree20_8 : Cover.Tree Split :=
  .cert (certificate3999)

theorem tree20_8_ok : checkTree (spec 11 46) [] tree20_8 = true := by
  tree_decide

/-- The cell tree of the base pair 367, words [11, 47]. -/
noncomputable def tree20_9 : Cover.Tree Split :=
  .cert (certificate4000)

theorem tree20_9_ok : checkTree (spec 11 47) [] tree20_9 = true := by
  tree_decide

/-- The cell tree of the base pair 368, words [11, 48]. -/
noncomputable def tree20_10 : Cover.Tree Split :=
  .cert (certificate4001)

theorem tree20_10_ok : checkTree (spec 11 48) [] tree20_10 = true := by
  tree_decide

/-- The cell tree of the base pair 369, words [11, 50]. -/
noncomputable def tree20_11 : Cover.Tree Split :=
  .cert (certificate4002)

theorem tree20_11_ok : checkTree (spec 11 50) [] tree20_11 = true := by
  tree_decide

/-- The cell tree of the base pair 370, words [11, 51]. -/
noncomputable def tree20_12 : Cover.Tree Split :=
  .cert (certificate4003)

theorem tree20_12_ok : checkTree (spec 11 51) [] tree20_12 = true := by
  tree_decide

/-- The cell tree of the base pair 371, words [12, 13]. -/
noncomputable def tree20_13 : Cover.Tree Split :=
  .cert (certificate4004)

theorem tree20_13_ok : checkTree (spec 12 13) [] tree20_13 = true := by
  tree_decide

/-- The cell tree of the base pair 372, words [12, 14]. -/
noncomputable def tree20_14 : Cover.Tree Split :=
  .cert (certificate4005)

theorem tree20_14_ok : checkTree (spec 12 14) [] tree20_14 = true := by
  tree_decide

/-- The cell tree of the base pair 373, words [12, 16]. -/
noncomputable def tree20_15 : Cover.Tree Split :=
  .cert (certificate4006)

theorem tree20_15_ok : checkTree (spec 12 16) [] tree20_15 = true := by
  tree_decide

/-- The cell tree of the base pair 374, words [12, 19]. -/
noncomputable def tree20_16 : Cover.Tree Split :=
  .cert (certificate4007)

theorem tree20_16_ok : checkTree (spec 12 19) [] tree20_16 = true := by
  tree_decide

/-- The cell tree of the base pair 375, words [12, 20]. -/
noncomputable def tree20_17 : Cover.Tree Split :=
  .cert (certificate4008)

theorem tree20_17_ok : checkTree (spec 12 20) [] tree20_17 = true := by
  tree_decide

/-- The cell tree of the base pair 376, words [12, 21]. -/
noncomputable def tree20_18 : Cover.Tree Split :=
  .cert (certificate4009)

theorem tree20_18_ok : checkTree (spec 12 21) [] tree20_18 = true := by
  tree_decide

/-- The cell tree of the base pair 377, words [12, 22]. -/
noncomputable def tree20_19 : Cover.Tree Split :=
  .cert (certificate4010)

theorem tree20_19_ok : checkTree (spec 12 22) [] tree20_19 = true := by
  tree_decide

/-- The cell tree of the base pair 378, words [12, 23]. -/
noncomputable def tree20_20 : Cover.Tree Split :=
  .cert (certificate4011)

theorem tree20_20_ok : checkTree (spec 12 23) [] tree20_20 = true := by
  tree_decide

/-- The cell tree of the base pair 379, words [12, 24]. -/
noncomputable def tree20_21 : Cover.Tree Split :=
  .cert (certificate4012)

theorem tree20_21_ok : checkTree (spec 12 24) [] tree20_21 = true := by
  tree_decide

/-- The cell tree of the base pair 380, words [12, 26]. -/
noncomputable def tree20_22 : Cover.Tree Split :=
  .cert (certificate4013)

theorem tree20_22_ok : checkTree (spec 12 26) [] tree20_22 = true := by
  tree_decide

/-- The cell tree of the base pair 381, words [12, 27]. -/
noncomputable def tree20_23 : Cover.Tree Split :=
  .cert (certificate4014)

theorem tree20_23_ok : checkTree (spec 12 27) [] tree20_23 = true := by
  tree_decide

/-- The cell tree of the base pair 382, words [12, 28]. -/
noncomputable def tree20_24 : Cover.Tree Split :=
  .cert (certificate4015)

theorem tree20_24_ok : checkTree (spec 12 28) [] tree20_24 = true := by
  tree_decide

/-- The base pairs of chunk 20 with their trees. -/
noncomputable def chunk20 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((11, 35), tree20_0),
    ((11, 36), tree20_1),
    ((11, 38), tree20_2),
    ((11, 39), tree20_3),
    ((11, 41), tree20_4),
    ((11, 42), tree20_5),
    ((11, 43), tree20_6),
    ((11, 45), tree20_7),
    ((11, 46), tree20_8),
    ((11, 47), tree20_9),
    ((11, 48), tree20_10),
    ((11, 50), tree20_11),
    ((11, 51), tree20_12),
    ((12, 13), tree20_13),
    ((12, 14), tree20_14),
    ((12, 16), tree20_15),
    ((12, 19), tree20_16),
    ((12, 20), tree20_17),
    ((12, 21), tree20_18),
    ((12, 22), tree20_19),
    ((12, 23), tree20_20),
    ((12, 24), tree20_21),
    ((12, 26), tree20_22),
    ((12, 27), tree20_23),
    ((12, 28), tree20_24)]

theorem chunk20_ok :
    chunk20.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, tree20_0_ok, tree20_1_ok, tree20_2_ok,
      tree20_3_ok, tree20_4_ok, tree20_5_ok, tree20_6_ok, tree20_7_ok, tree20_8_ok, tree20_9_ok,
      tree20_10_ok, tree20_11_ok, tree20_12_ok, tree20_13_ok, tree20_14_ok, tree20_15_ok,
      tree20_16_ok, tree20_17_ok, tree20_18_ok, tree20_19_ok, tree20_20_ok, tree20_21_ok,
      tree20_22_ok, tree20_23_ok, tree20_24_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
