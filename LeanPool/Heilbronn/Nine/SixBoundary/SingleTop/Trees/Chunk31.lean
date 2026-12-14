/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 31

The cell trees of 20 base pairs (2442 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 620, words [22, 47]. -/
noncomputable def tree31_0 : Cover.Tree Split :=
  .cert (certificate4253)

theorem tree31_0_ok : checkTree (spec 22 47) [] tree31_0 = true := by
  tree_decide

/-- The cell tree of the base pair 621, words [22, 48]. -/
noncomputable def tree31_1 : Cover.Tree Split :=
  .cert (certificate4254)

theorem tree31_1_ok : checkTree (spec 22 48) [] tree31_1 = true := by
  tree_decide

/-- The cell tree of the base pair 622, words [22, 49]. -/
noncomputable def tree31_2 : Cover.Tree Split :=
  .cert (certificate4255)

theorem tree31_2_ok : checkTree (spec 22 49) [] tree31_2 = true := by
  tree_decide

/-- The cell tree of the base pair 623, words [22, 50]. -/
noncomputable def tree31_3 : Cover.Tree Split :=
  .cert (certificate4256)

theorem tree31_3_ok : checkTree (spec 22 50) [] tree31_3 = true := by
  tree_decide

/-- The cell tree of the base pair 624, words [22, 51]. -/
noncomputable def tree31_4 : Cover.Tree Split :=
  .cert (certificate4257)

theorem tree31_4_ok : checkTree (spec 22 51) [] tree31_4 = true := by
  tree_decide

/-- The cell tree of the base pair 625, words [23, 24]. -/
noncomputable def tree31_5 : Cover.Tree Split :=
  .cert (certificate4258)

theorem tree31_5_ok : checkTree (spec 23 24) [] tree31_5 = true := by
  tree_decide

/-- The cell tree of the base pair 626, words [23, 25]. -/
noncomputable def tree31_6 : Cover.Tree Split :=
  .cert (certificate4259)

theorem tree31_6_ok : checkTree (spec 23 25) [] tree31_6 = true := by
  tree_decide

/-- The cell tree of the base pair 627, words [23, 27]. -/
noncomputable def tree31_7 : Cover.Tree Split :=
  .cert (certificate4260)

theorem tree31_7_ok : checkTree (spec 23 27) [] tree31_7 = true := by
  tree_decide

/-- The cell tree of the base pair 628, words [23, 29]. -/
noncomputable def tree31_8 : Cover.Tree Split :=
  .cert (certificate4261)

theorem tree31_8_ok : checkTree (spec 23 29) [] tree31_8 = true := by
  tree_decide

/-- The cell tree of the base pair 629, words [23, 30]. -/
noncomputable def tree31_9 : Cover.Tree Split :=
  .cert (certificate4262)

theorem tree31_9_ok : checkTree (spec 23 30) [] tree31_9 = true := by
  tree_decide

/-- The cell tree of the base pair 630, words [23, 33]. -/
noncomputable def tree31_10 : Cover.Tree Split :=
  .cert (certificate4263)

theorem tree31_10_ok : checkTree (spec 23 33) [] tree31_10 = true := by
  tree_decide

/-- The cell tree of the base pair 631, words [23, 34]. -/
noncomputable def tree31_11 : Cover.Tree Split :=
  .cert (certificate4264)

theorem tree31_11_ok : checkTree (spec 23 34) [] tree31_11 = true := by
  tree_decide

/-- The cell tree of the base pair 632, words [23, 37]. -/
noncomputable def tree31_12 : Cover.Tree Split :=
  .cert (certificate4265)

theorem tree31_12_ok : checkTree (spec 23 37) [] tree31_12 = true := by
  tree_decide

/-- The cell tree of the base pair 633, words [23, 40]. -/
noncomputable def tree31_13 : Cover.Tree Split :=
  .cert (certificate4266)

theorem tree31_13_ok : checkTree (spec 23 40) [] tree31_13 = true := by
  tree_decide

/-- The cell tree of the base pair 634, words [23, 41]. -/
noncomputable def tree31_14 : Cover.Tree Split :=
  .cert (certificate4267)

theorem tree31_14_ok : checkTree (spec 23 41) [] tree31_14 = true := by
  tree_decide

/-- The cell tree of the base pair 635, words [23, 45]. -/
noncomputable def tree31_15 : Cover.Tree Split :=
  .cert (certificate4268)

theorem tree31_15_ok : checkTree (spec 23 45) [] tree31_15 = true := by
  tree_decide

/-- The cell tree of the base pair 636, words [23, 46]. -/
noncomputable def tree31_16 : Cover.Tree Split :=
  .cert (certificate4269)

theorem tree31_16_ok : checkTree (spec 23 46) [] tree31_16 = true := by
  tree_decide

/-- The cell tree of the base pair 637, words [23, 50]. -/
noncomputable def tree31_17 : Cover.Tree Split :=
  .cert (certificate4270)

theorem tree31_17_ok : checkTree (spec 23 50) [] tree31_17 = true := by
  tree_decide

/-- The cell tree of the base pair 638, words [23, 51]. -/
noncomputable def tree31_18 : Cover.Tree Split :=
  .cert (certificate4271)

theorem tree31_18_ok : checkTree (spec 23 51) [] tree31_18 = true := by
  tree_decide

/-- The cell tree of the base pair 639, words [24, 25]. -/
noncomputable def tree31_19 : Cover.Tree Split :=
  .cert (certificate4272)

theorem tree31_19_ok : checkTree (spec 24 25) [] tree31_19 = true := by
  tree_decide

/-- The base pairs of chunk 31 with their trees. -/
noncomputable def chunk31 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((22, 47), tree31_0),
    ((22, 48), tree31_1),
    ((22, 49), tree31_2),
    ((22, 50), tree31_3),
    ((22, 51), tree31_4),
    ((23, 24), tree31_5),
    ((23, 25), tree31_6),
    ((23, 27), tree31_7),
    ((23, 29), tree31_8),
    ((23, 30), tree31_9),
    ((23, 33), tree31_10),
    ((23, 34), tree31_11),
    ((23, 37), tree31_12),
    ((23, 40), tree31_13),
    ((23, 41), tree31_14),
    ((23, 45), tree31_15),
    ((23, 46), tree31_16),
    ((23, 50), tree31_17),
    ((23, 51), tree31_18),
    ((24, 25), tree31_19)]

theorem chunk31_ok :
    chunk31.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, tree31_0_ok, tree31_1_ok, tree31_2_ok,
      tree31_3_ok, tree31_4_ok, tree31_5_ok, tree31_6_ok, tree31_7_ok, tree31_8_ok, tree31_9_ok,
      tree31_10_ok, tree31_11_ok, tree31_12_ok, tree31_13_ok, tree31_14_ok, tree31_15_ok,
      tree31_16_ok, tree31_17_ok, tree31_18_ok, tree31_19_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
