/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block24

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 23

The cell trees of 30 base pairs (2382 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 421, words [13, 46]. -/
noncomputable def tree23_0 : Cover.Tree Split :=
  .cert (certificate4054)

theorem tree23_0_ok : checkTree (spec 13 46) [] tree23_0 = true := by
  tree_decide

/-- The cell tree of the base pair 422, words [13, 47]. -/
noncomputable def tree23_1 : Cover.Tree Split :=
  .cert (certificate4055)

theorem tree23_1_ok : checkTree (spec 13 47) [] tree23_1 = true := by
  tree_decide

/-- The cell tree of the base pair 423, words [13, 48]. -/
noncomputable def tree23_2 : Cover.Tree Split :=
  .cert (certificate4056)

theorem tree23_2_ok : checkTree (spec 13 48) [] tree23_2 = true := by
  tree_decide

/-- The cell tree of the base pair 424, words [13, 49]. -/
noncomputable def tree23_3 : Cover.Tree Split :=
  .cert (certificate4057)

theorem tree23_3_ok : checkTree (spec 13 49) [] tree23_3 = true := by
  tree_decide

/-- The cell tree of the base pair 425, words [13, 50]. -/
noncomputable def tree23_4 : Cover.Tree Split :=
  .cert (certificate4058)

theorem tree23_4_ok : checkTree (spec 13 50) [] tree23_4 = true := by
  tree_decide

/-- The cell tree of the base pair 426, words [13, 51]. -/
noncomputable def tree23_5 : Cover.Tree Split :=
  .cert (certificate4059)

theorem tree23_5_ok : checkTree (spec 13 51) [] tree23_5 = true := by
  tree_decide

/-- The cell tree of the base pair 427, words [14, 15]. -/
noncomputable def tree23_6 : Cover.Tree Split :=
  .cert (certificate4060)

theorem tree23_6_ok : checkTree (spec 14 15) [] tree23_6 = true := by
  tree_decide

/-- The cell tree of the base pair 428, words [14, 17]. -/
noncomputable def tree23_7 : Cover.Tree Split :=
  .cert (certificate4061)

theorem tree23_7_ok : checkTree (spec 14 17) [] tree23_7 = true := by
  tree_decide

/-- The cell tree of the base pair 429, words [14, 18]. -/
noncomputable def tree23_8 : Cover.Tree Split :=
  .cert (certificate4062)

theorem tree23_8_ok : checkTree (spec 14 18) [] tree23_8 = true := by
  tree_decide

/-- The cell tree of the base pair 430, words [14, 19]. -/
noncomputable def tree23_9 : Cover.Tree Split :=
  .cert (certificate4063)

theorem tree23_9_ok : checkTree (spec 14 19) [] tree23_9 = true := by
  tree_decide

/-- The cell tree of the base pair 431, words [14, 21]. -/
noncomputable def tree23_10 : Cover.Tree Split :=
  .cert (certificate4064)

theorem tree23_10_ok : checkTree (spec 14 21) [] tree23_10 = true := by
  tree_decide

/-- The cell tree of the base pair 432, words [14, 23]. -/
noncomputable def tree23_11 : Cover.Tree Split :=
  .cert (certificate4065)

theorem tree23_11_ok : checkTree (spec 14 23) [] tree23_11 = true := by
  tree_decide

/-- The cell tree of the base pair 433, words [14, 25]. -/
noncomputable def tree23_12 : Cover.Tree Split :=
  .cert (certificate4066)

theorem tree23_12_ok : checkTree (spec 14 25) [] tree23_12 = true := by
  tree_decide

/-- The cell tree of the base pair 434, words [14, 26]. -/
noncomputable def tree23_13 : Cover.Tree Split :=
  .cert (certificate4067)

theorem tree23_13_ok : checkTree (spec 14 26) [] tree23_13 = true := by
  tree_decide

/-- The cell tree of the base pair 435, words [14, 28]. -/
noncomputable def tree23_14 : Cover.Tree Split :=
  .cert (certificate4068)

theorem tree23_14_ok : checkTree (spec 14 28) [] tree23_14 = true := by
  tree_decide

/-- The cell tree of the base pair 436, words [14, 30]. -/
noncomputable def tree23_15 : Cover.Tree Split :=
  .cert (certificate4069)

theorem tree23_15_ok : checkTree (spec 14 30) [] tree23_15 = true := by
  tree_decide

/-- The cell tree of the base pair 437, words [14, 31]. -/
noncomputable def tree23_16 : Cover.Tree Split :=
  .cert (certificate4070)

theorem tree23_16_ok : checkTree (spec 14 31) [] tree23_16 = true := by
  tree_decide

/-- The cell tree of the base pair 438, words [14, 33]. -/
noncomputable def tree23_17 : Cover.Tree Split :=
  .cert (certificate4071)

theorem tree23_17_ok : checkTree (spec 14 33) [] tree23_17 = true := by
  tree_decide

/-- The cell tree of the base pair 439, words [14, 34]. -/
noncomputable def tree23_18 : Cover.Tree Split :=
  .cert (certificate4072)

theorem tree23_18_ok : checkTree (spec 14 34) [] tree23_18 = true := by
  tree_decide

/-- The cell tree of the base pair 440, words [14, 35]. -/
noncomputable def tree23_19 : Cover.Tree Split :=
  .cert (certificate4073)

theorem tree23_19_ok : checkTree (spec 14 35) [] tree23_19 = true := by
  tree_decide

/-- The cell tree of the base pair 441, words [14, 36]. -/
noncomputable def tree23_20 : Cover.Tree Split :=
  .cert (certificate4074)

theorem tree23_20_ok : checkTree (spec 14 36) [] tree23_20 = true := by
  tree_decide

/-- The cell tree of the base pair 442, words [14, 38]. -/
noncomputable def tree23_21 : Cover.Tree Split :=
  .cert (certificate4075)

theorem tree23_21_ok : checkTree (spec 14 38) [] tree23_21 = true := by
  tree_decide

/-- The cell tree of the base pair 443, words [14, 39]. -/
noncomputable def tree23_22 : Cover.Tree Split :=
  .cert (certificate4076)

theorem tree23_22_ok : checkTree (spec 14 39) [] tree23_22 = true := by
  tree_decide

/-- The cell tree of the base pair 444, words [14, 41]. -/
noncomputable def tree23_23 : Cover.Tree Split :=
  .cert (certificate4077)

theorem tree23_23_ok : checkTree (spec 14 41) [] tree23_23 = true := by
  tree_decide

/-- The cell tree of the base pair 445, words [14, 42]. -/
noncomputable def tree23_24 : Cover.Tree Split :=
  .cert (certificate4078)

theorem tree23_24_ok : checkTree (spec 14 42) [] tree23_24 = true := by
  tree_decide

/-- The cell tree of the base pair 446, words [14, 43]. -/
noncomputable def tree23_25 : Cover.Tree Split :=
  .cert (certificate4079)

theorem tree23_25_ok : checkTree (spec 14 43) [] tree23_25 = true := by
  tree_decide

/-- The cell tree of the base pair 447, words [14, 45]. -/
noncomputable def tree23_26 : Cover.Tree Split :=
  .cert (certificate4080)

theorem tree23_26_ok : checkTree (spec 14 45) [] tree23_26 = true := by
  tree_decide

/-- The cell tree of the base pair 448, words [14, 46]. -/
noncomputable def tree23_27 : Cover.Tree Split :=
  .cert (certificate4081)

theorem tree23_27_ok : checkTree (spec 14 46) [] tree23_27 = true := by
  tree_decide

/-- The cell tree of the base pair 449, words [14, 47]. -/
noncomputable def tree23_28 : Cover.Tree Split :=
  .cert (certificate4082)

theorem tree23_28_ok : checkTree (spec 14 47) [] tree23_28 = true := by
  tree_decide

/-- The cell tree of the base pair 450, words [14, 48]. -/
noncomputable def tree23_29 : Cover.Tree Split :=
  .cert (certificate4083)

theorem tree23_29_ok : checkTree (spec 14 48) [] tree23_29 = true := by
  tree_decide

/-- The base pairs of chunk 23 with their trees. -/
noncomputable def chunk23 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((13, 46), tree23_0),
    ((13, 47), tree23_1),
    ((13, 48), tree23_2),
    ((13, 49), tree23_3),
    ((13, 50), tree23_4),
    ((13, 51), tree23_5),
    ((14, 15), tree23_6),
    ((14, 17), tree23_7),
    ((14, 18), tree23_8),
    ((14, 19), tree23_9),
    ((14, 21), tree23_10),
    ((14, 23), tree23_11),
    ((14, 25), tree23_12),
    ((14, 26), tree23_13),
    ((14, 28), tree23_14),
    ((14, 30), tree23_15),
    ((14, 31), tree23_16),
    ((14, 33), tree23_17),
    ((14, 34), tree23_18),
    ((14, 35), tree23_19),
    ((14, 36), tree23_20),
    ((14, 38), tree23_21),
    ((14, 39), tree23_22),
    ((14, 41), tree23_23),
    ((14, 42), tree23_24),
    ((14, 43), tree23_25),
    ((14, 45), tree23_26),
    ((14, 46), tree23_27),
    ((14, 47), tree23_28),
    ((14, 48), tree23_29)]

theorem chunk23_ok :
    chunk23.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, tree23_0_ok, tree23_1_ok, tree23_2_ok,
      tree23_3_ok, tree23_4_ok, tree23_5_ok, tree23_6_ok, tree23_7_ok, tree23_8_ok, tree23_9_ok,
      tree23_10_ok, tree23_11_ok, tree23_12_ok, tree23_13_ok, tree23_14_ok, tree23_15_ok,
      tree23_16_ok, tree23_17_ok, tree23_18_ok, tree23_19_ok, tree23_20_ok, tree23_21_ok,
      tree23_22_ok, tree23_23_ok, tree23_24_ok, tree23_25_ok, tree23_26_ok, tree23_27_ok,
      tree23_28_ok, tree23_29_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
