/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 19

The cell trees of 22 base pairs (2394 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 336, words [10, 45]. -/
noncomputable def tree19_0 : Cover.Tree Split :=
  .cert (certificate3969)

theorem tree19_0_ok : checkTree (spec 10 45) [] tree19_0 = true := by
  tree_decide

/-- The cell tree of the base pair 337, words [10, 46]. -/
noncomputable def tree19_1 : Cover.Tree Split :=
  .cert (certificate3970)

theorem tree19_1_ok : checkTree (spec 10 46) [] tree19_1 = true := by
  tree_decide

/-- The cell tree of the base pair 338, words [10, 47]. -/
noncomputable def tree19_2 : Cover.Tree Split :=
  .cert (certificate3971)

theorem tree19_2_ok : checkTree (spec 10 47) [] tree19_2 = true := by
  tree_decide

/-- The cell tree of the base pair 339, words [10, 48]. -/
noncomputable def tree19_3 : Cover.Tree Split :=
  .cert (certificate3972)

theorem tree19_3_ok : checkTree (spec 10 48) [] tree19_3 = true := by
  tree_decide

/-- The cell tree of the base pair 340, words [10, 49]. -/
noncomputable def tree19_4 : Cover.Tree Split :=
  .cert (certificate3973)

theorem tree19_4_ok : checkTree (spec 10 49) [] tree19_4 = true := by
  tree_decide

/-- The cell tree of the base pair 341, words [10, 50]. -/
noncomputable def tree19_5 : Cover.Tree Split :=
  .cert (certificate3974)

theorem tree19_5_ok : checkTree (spec 10 50) [] tree19_5 = true := by
  tree_decide

/-- The cell tree of the base pair 342, words [10, 51]. -/
noncomputable def tree19_6 : Cover.Tree Split :=
  .cert (certificate3975)

theorem tree19_6_ok : checkTree (spec 10 51) [] tree19_6 = true := by
  tree_decide

/-- The cell tree of the base pair 343, words [11, 12]. -/
noncomputable def tree19_7 : Cover.Tree Split :=
  .cert (certificate3976)

theorem tree19_7_ok : checkTree (spec 11 12) [] tree19_7 = true := by
  tree_decide

/-- The cell tree of the base pair 344, words [11, 13]. -/
noncomputable def tree19_8 : Cover.Tree Split :=
  .cert (certificate3977)

theorem tree19_8_ok : checkTree (spec 11 13) [] tree19_8 = true := by
  tree_decide

/-- The cell tree of the base pair 345, words [11, 15]. -/
noncomputable def tree19_9 : Cover.Tree Split :=
  .cert (certificate3978)

theorem tree19_9_ok : checkTree (spec 11 15) [] tree19_9 = true := by
  tree_decide

/-- The cell tree of the base pair 346, words [11, 17]. -/
noncomputable def tree19_10 : Cover.Tree Split :=
  .cert (certificate3979)

theorem tree19_10_ok : checkTree (spec 11 17) [] tree19_10 = true := by
  tree_decide

/-- The cell tree of the base pair 347, words [11, 18]. -/
noncomputable def tree19_11 : Cover.Tree Split :=
  .cert (certificate3980)

theorem tree19_11_ok : checkTree (spec 11 18) [] tree19_11 = true := by
  tree_decide

/-- The cell tree of the base pair 348, words [11, 19]. -/
noncomputable def tree19_12 : Cover.Tree Split :=
  .cert (certificate3981)

theorem tree19_12_ok : checkTree (spec 11 19) [] tree19_12 = true := by
  tree_decide

/-- The cell tree of the base pair 349, words [11, 21]. -/
noncomputable def tree19_13 : Cover.Tree Split :=
  .cert (certificate3982)

theorem tree19_13_ok : checkTree (spec 11 21) [] tree19_13 = true := by
  tree_decide

/-- The cell tree of the base pair 350, words [11, 23]. -/
noncomputable def tree19_14 : Cover.Tree Split :=
  .cert (certificate3983)

theorem tree19_14_ok : checkTree (spec 11 23) [] tree19_14 = true := by
  tree_decide

/-- The cell tree of the base pair 351, words [11, 25]. -/
noncomputable def tree19_15 : Cover.Tree Split :=
  .cert (certificate3984)

theorem tree19_15_ok : checkTree (spec 11 25) [] tree19_15 = true := by
  tree_decide

/-- The cell tree of the base pair 352, words [11, 26]. -/
noncomputable def tree19_16 : Cover.Tree Split :=
  .cert (certificate3985)

theorem tree19_16_ok : checkTree (spec 11 26) [] tree19_16 = true := by
  tree_decide

/-- The cell tree of the base pair 353, words [11, 28]. -/
noncomputable def tree19_17 : Cover.Tree Split :=
  .cert (certificate3986)

theorem tree19_17_ok : checkTree (spec 11 28) [] tree19_17 = true := by
  tree_decide

/-- The cell tree of the base pair 354, words [11, 30]. -/
noncomputable def tree19_18 : Cover.Tree Split :=
  .cert (certificate3987)

theorem tree19_18_ok : checkTree (spec 11 30) [] tree19_18 = true := by
  tree_decide

/-- The cell tree of the base pair 355, words [11, 31]. -/
noncomputable def tree19_19 : Cover.Tree Split :=
  .cert (certificate3988)

theorem tree19_19_ok : checkTree (spec 11 31) [] tree19_19 = true := by
  tree_decide

/-- The cell tree of the base pair 356, words [11, 33]. -/
noncomputable def tree19_20 : Cover.Tree Split :=
  .cert (certificate3989)

theorem tree19_20_ok : checkTree (spec 11 33) [] tree19_20 = true := by
  tree_decide

/-- The cell tree of the base pair 357, words [11, 34]. -/
noncomputable def tree19_21 : Cover.Tree Split :=
  .cert (certificate3990)

theorem tree19_21_ok : checkTree (spec 11 34) [] tree19_21 = true := by
  tree_decide

/-- The base pairs of chunk 19 with their trees. -/
noncomputable def chunk19 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((10, 45), tree19_0),
    ((10, 46), tree19_1),
    ((10, 47), tree19_2),
    ((10, 48), tree19_3),
    ((10, 49), tree19_4),
    ((10, 50), tree19_5),
    ((10, 51), tree19_6),
    ((11, 12), tree19_7),
    ((11, 13), tree19_8),
    ((11, 15), tree19_9),
    ((11, 17), tree19_10),
    ((11, 18), tree19_11),
    ((11, 19), tree19_12),
    ((11, 21), tree19_13),
    ((11, 23), tree19_14),
    ((11, 25), tree19_15),
    ((11, 26), tree19_16),
    ((11, 28), tree19_17),
    ((11, 30), tree19_18),
    ((11, 31), tree19_19),
    ((11, 33), tree19_20),
    ((11, 34), tree19_21)]

theorem chunk19_ok :
    chunk19.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, tree19_0_ok, tree19_1_ok, tree19_2_ok,
      tree19_3_ok, tree19_4_ok, tree19_5_ok, tree19_6_ok, tree19_7_ok, tree19_8_ok, tree19_9_ok,
      tree19_10_ok, tree19_11_ok, tree19_12_ok, tree19_13_ok, tree19_14_ok, tree19_15_ok,
      tree19_16_ok, tree19_17_ok, tree19_18_ok, tree19_19_ok, tree19_20_ok, tree19_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
