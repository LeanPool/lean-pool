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

/-! # Single-top cover, chunk 19

The cell trees of 22 base pairs (2394 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 336, words [10, 45]. -/
noncomputable def coverTree548 : Cover.Tree Split :=
  .cert (certificate3969)

theorem tree19_0_ok : checkTree (spec 10 45) [] coverTree548 = true := by
  tree_decide

/-- The cell tree of the base pair 337, words [10, 46]. -/
noncomputable def coverTree549 : Cover.Tree Split :=
  .cert (certificate3970)

theorem tree19_1_ok : checkTree (spec 10 46) [] coverTree549 = true := by
  tree_decide

/-- The cell tree of the base pair 338, words [10, 47]. -/
noncomputable def coverTree550 : Cover.Tree Split :=
  .cert (certificate3971)

theorem tree19_2_ok : checkTree (spec 10 47) [] coverTree550 = true := by
  tree_decide

/-- The cell tree of the base pair 339, words [10, 48]. -/
noncomputable def coverTree551 : Cover.Tree Split :=
  .cert (certificate3972)

theorem tree19_3_ok : checkTree (spec 10 48) [] coverTree551 = true := by
  tree_decide

/-- The cell tree of the base pair 340, words [10, 49]. -/
noncomputable def coverTree552 : Cover.Tree Split :=
  .cert (certificate3973)

theorem tree19_4_ok : checkTree (spec 10 49) [] coverTree552 = true := by
  tree_decide

/-- The cell tree of the base pair 341, words [10, 50]. -/
noncomputable def coverTree553 : Cover.Tree Split :=
  .cert (certificate3974)

theorem tree19_5_ok : checkTree (spec 10 50) [] coverTree553 = true := by
  tree_decide

/-- The cell tree of the base pair 342, words [10, 51]. -/
noncomputable def coverTree554 : Cover.Tree Split :=
  .cert (certificate3975)

theorem tree19_6_ok : checkTree (spec 10 51) [] coverTree554 = true := by
  tree_decide

/-- The cell tree of the base pair 343, words [11, 12]. -/
noncomputable def coverTree555 : Cover.Tree Split :=
  .cert (certificate3976)

theorem tree19_7_ok : checkTree (spec 11 12) [] coverTree555 = true := by
  tree_decide

/-- The cell tree of the base pair 344, words [11, 13]. -/
noncomputable def coverTree556 : Cover.Tree Split :=
  .cert (certificate3977)

theorem tree19_8_ok : checkTree (spec 11 13) [] coverTree556 = true := by
  tree_decide

/-- The cell tree of the base pair 345, words [11, 15]. -/
noncomputable def coverTree557 : Cover.Tree Split :=
  .cert (certificate3978)

theorem tree19_9_ok : checkTree (spec 11 15) [] coverTree557 = true := by
  tree_decide

/-- The cell tree of the base pair 346, words [11, 17]. -/
noncomputable def coverTree558 : Cover.Tree Split :=
  .cert (certificate3979)

theorem tree19_10_ok : checkTree (spec 11 17) [] coverTree558 = true := by
  tree_decide

/-- The cell tree of the base pair 347, words [11, 18]. -/
noncomputable def coverTree559 : Cover.Tree Split :=
  .cert (certificate3980)

theorem tree19_11_ok : checkTree (spec 11 18) [] coverTree559 = true := by
  tree_decide

/-- The cell tree of the base pair 348, words [11, 19]. -/
noncomputable def coverTree560 : Cover.Tree Split :=
  .cert (certificate3981)

theorem tree19_12_ok : checkTree (spec 11 19) [] coverTree560 = true := by
  tree_decide

/-- The cell tree of the base pair 349, words [11, 21]. -/
noncomputable def coverTree561 : Cover.Tree Split :=
  .cert (certificate3982)

theorem tree19_13_ok : checkTree (spec 11 21) [] coverTree561 = true := by
  tree_decide

/-- The cell tree of the base pair 350, words [11, 23]. -/
noncomputable def coverTree562 : Cover.Tree Split :=
  .cert (certificate3983)

theorem tree19_14_ok : checkTree (spec 11 23) [] coverTree562 = true := by
  tree_decide

/-- The cell tree of the base pair 351, words [11, 25]. -/
noncomputable def coverTree563 : Cover.Tree Split :=
  .cert (certificate3984)

theorem tree19_15_ok : checkTree (spec 11 25) [] coverTree563 = true := by
  tree_decide

/-- The cell tree of the base pair 352, words [11, 26]. -/
noncomputable def coverTree564 : Cover.Tree Split :=
  .cert (certificate3985)

theorem tree19_16_ok : checkTree (spec 11 26) [] coverTree564 = true := by
  tree_decide

/-- The cell tree of the base pair 353, words [11, 28]. -/
noncomputable def coverTree565 : Cover.Tree Split :=
  .cert (certificate3986)

theorem tree19_17_ok : checkTree (spec 11 28) [] coverTree565 = true := by
  tree_decide

/-- The cell tree of the base pair 354, words [11, 30]. -/
noncomputable def coverTree566 : Cover.Tree Split :=
  .cert (certificate3987)

theorem tree19_18_ok : checkTree (spec 11 30) [] coverTree566 = true := by
  tree_decide

/-- The cell tree of the base pair 355, words [11, 31]. -/
noncomputable def coverTree567 : Cover.Tree Split :=
  .cert (certificate3988)

theorem tree19_19_ok : checkTree (spec 11 31) [] coverTree567 = true := by
  tree_decide

/-- The cell tree of the base pair 356, words [11, 33]. -/
noncomputable def coverTree568 : Cover.Tree Split :=
  .cert (certificate3989)

theorem tree19_20_ok : checkTree (spec 11 33) [] coverTree568 = true := by
  tree_decide

/-- The cell tree of the base pair 357, words [11, 34]. -/
noncomputable def coverTree569 : Cover.Tree Split :=
  .cert (certificate3990)

theorem tree19_21_ok : checkTree (spec 11 34) [] coverTree569 = true := by
  tree_decide

/-- The base pairs of chunk 19 with their trees. -/
noncomputable def chunk19 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((10, 45), coverTree548),
    ((10, 46), coverTree549),
    ((10, 47), coverTree550),
    ((10, 48), coverTree551),
    ((10, 49), coverTree552),
    ((10, 50), coverTree553),
    ((10, 51), coverTree554),
    ((11, 12), coverTree555),
    ((11, 13), coverTree556),
    ((11, 15), coverTree557),
    ((11, 17), coverTree558),
    ((11, 18), coverTree559),
    ((11, 19), coverTree560),
    ((11, 21), coverTree561),
    ((11, 23), coverTree562),
    ((11, 25), coverTree563),
    ((11, 26), coverTree564),
    ((11, 28), coverTree565),
    ((11, 30), coverTree566),
    ((11, 31), coverTree567),
    ((11, 33), coverTree568),
    ((11, 34), coverTree569)]

theorem chunk19_ok :
    chunk19.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, tree19_0_ok, tree19_1_ok, tree19_2_ok,
      tree19_3_ok, tree19_4_ok, tree19_5_ok, tree19_6_ok, tree19_7_ok, tree19_8_ok, tree19_9_ok,
      tree19_10_ok, tree19_11_ok, tree19_12_ok, tree19_13_ok, tree19_14_ok, tree19_15_ok,
      tree19_16_ok, tree19_17_ok, tree19_18_ok, tree19_19_ok, tree19_20_ok, tree19_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
