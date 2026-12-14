/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 30

The cell trees of 23 base pairs (2452 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 597, words [21, 46]. -/
noncomputable def tree30_0 : Cover.Tree Split :=
  .cert (certificate4230)

theorem tree30_0_ok : checkTree (spec 21 46) [] tree30_0 = true := by
  tree_decide

/-- The cell tree of the base pair 598, words [21, 49]. -/
noncomputable def tree30_1 : Cover.Tree Split :=
  .cert (certificate4231)

theorem tree30_1_ok : checkTree (spec 21 49) [] tree30_1 = true := by
  tree_decide

/-- The cell tree of the base pair 599, words [21, 50]. -/
noncomputable def tree30_2 : Cover.Tree Split :=
  .cert (certificate4232)

theorem tree30_2_ok : checkTree (spec 21 50) [] tree30_2 = true := by
  tree_decide

/-- The cell tree of the base pair 600, words [21, 51]. -/
noncomputable def tree30_3 : Cover.Tree Split :=
  .cert (certificate4233)

theorem tree30_3_ok : checkTree (spec 21 51) [] tree30_3 = true := by
  tree_decide

/-- The cell tree of the base pair 601, words [22, 23]. -/
noncomputable def tree30_4 : Cover.Tree Split :=
  .cert (certificate4234)

theorem tree30_4_ok : checkTree (spec 22 23) [] tree30_4 = true := by
  tree_decide

/-- The cell tree of the base pair 602, words [22, 24]. -/
noncomputable def tree30_5 : Cover.Tree Split :=
  .cert (certificate4235)

theorem tree30_5_ok : checkTree (spec 22 24) [] tree30_5 = true := by
  tree_decide

/-- The cell tree of the base pair 603, words [22, 25]. -/
noncomputable def tree30_6 : Cover.Tree Split :=
  .cert (certificate4236)

theorem tree30_6_ok : checkTree (spec 22 25) [] tree30_6 = true := by
  tree_decide

/-- The cell tree of the base pair 604, words [22, 28]. -/
noncomputable def tree30_7 : Cover.Tree Split :=
  .cert (certificate4237)

theorem tree30_7_ok : checkTree (spec 22 28) [] tree30_7 = true := by
  tree_decide

/-- The cell tree of the base pair 605, words [22, 29]. -/
noncomputable def tree30_8 : Cover.Tree Split :=
  .cert (certificate4238)

theorem tree30_8_ok : checkTree (spec 22 29) [] tree30_8 = true := by
  tree_decide

/-- The cell tree of the base pair 606, words [22, 30]. -/
noncomputable def tree30_9 : Cover.Tree Split :=
  .cert (certificate4239)

theorem tree30_9_ok : checkTree (spec 22 30) [] tree30_9 = true := by
  tree_decide

/-- The cell tree of the base pair 607, words [22, 31]. -/
noncomputable def tree30_10 : Cover.Tree Split :=
  .cert (certificate4240)

theorem tree30_10_ok : checkTree (spec 22 31) [] tree30_10 = true := by
  tree_decide

/-- The cell tree of the base pair 608, words [22, 32]. -/
noncomputable def tree30_11 : Cover.Tree Split :=
  .cert (certificate4241)

theorem tree30_11_ok : checkTree (spec 22 32) [] tree30_11 = true := by
  tree_decide

/-- The cell tree of the base pair 609, words [22, 33]. -/
noncomputable def tree30_12 : Cover.Tree Split :=
  .cert (certificate4242)

theorem tree30_12_ok : checkTree (spec 22 33) [] tree30_12 = true := by
  tree_decide

/-- The cell tree of the base pair 610, words [22, 34]. -/
noncomputable def tree30_13 : Cover.Tree Split :=
  .cert (certificate4243)

theorem tree30_13_ok : checkTree (spec 22 34) [] tree30_13 = true := by
  tree_decide

/-- The cell tree of the base pair 611, words [22, 38]. -/
noncomputable def tree30_14 : Cover.Tree Split :=
  .cert (certificate4244)

theorem tree30_14_ok : checkTree (spec 22 38) [] tree30_14 = true := by
  tree_decide

/-- The cell tree of the base pair 612, words [22, 39]. -/
noncomputable def tree30_15 : Cover.Tree Split :=
  .cert (certificate4245)

theorem tree30_15_ok : checkTree (spec 22 39) [] tree30_15 = true := by
  tree_decide

/-- The cell tree of the base pair 613, words [22, 40]. -/
noncomputable def tree30_16 : Cover.Tree Split :=
  .cert (certificate4246)

theorem tree30_16_ok : checkTree (spec 22 40) [] tree30_16 = true := by
  tree_decide

/-- The cell tree of the base pair 614, words [22, 41]. -/
noncomputable def tree30_17 : Cover.Tree Split :=
  .cert (certificate4247)

theorem tree30_17_ok : checkTree (spec 22 41) [] tree30_17 = true := by
  tree_decide

/-- The cell tree of the base pair 615, words [22, 42]. -/
noncomputable def tree30_18 : Cover.Tree Split :=
  .cert (certificate4248)

theorem tree30_18_ok : checkTree (spec 22 42) [] tree30_18 = true := by
  tree_decide

/-- The cell tree of the base pair 616, words [22, 43]. -/
noncomputable def tree30_19 : Cover.Tree Split :=
  .cert (certificate4249)

theorem tree30_19_ok : checkTree (spec 22 43) [] tree30_19 = true := by
  tree_decide

/-- The cell tree of the base pair 617, words [22, 44]. -/
noncomputable def tree30_20 : Cover.Tree Split :=
  .cert (certificate4250)

theorem tree30_20_ok : checkTree (spec 22 44) [] tree30_20 = true := by
  tree_decide

/-- The cell tree of the base pair 618, words [22, 45]. -/
noncomputable def tree30_21 : Cover.Tree Split :=
  .cert (certificate4251)

theorem tree30_21_ok : checkTree (spec 22 45) [] tree30_21 = true := by
  tree_decide

/-- The cell tree of the base pair 619, words [22, 46]. -/
noncomputable def tree30_22 : Cover.Tree Split :=
  .cert (certificate4252)

theorem tree30_22_ok : checkTree (spec 22 46) [] tree30_22 = true := by
  tree_decide

/-- The base pairs of chunk 30 with their trees. -/
noncomputable def chunk30 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((21, 46), tree30_0),
    ((21, 49), tree30_1),
    ((21, 50), tree30_2),
    ((21, 51), tree30_3),
    ((22, 23), tree30_4),
    ((22, 24), tree30_5),
    ((22, 25), tree30_6),
    ((22, 28), tree30_7),
    ((22, 29), tree30_8),
    ((22, 30), tree30_9),
    ((22, 31), tree30_10),
    ((22, 32), tree30_11),
    ((22, 33), tree30_12),
    ((22, 34), tree30_13),
    ((22, 38), tree30_14),
    ((22, 39), tree30_15),
    ((22, 40), tree30_16),
    ((22, 41), tree30_17),
    ((22, 42), tree30_18),
    ((22, 43), tree30_19),
    ((22, 44), tree30_20),
    ((22, 45), tree30_21),
    ((22, 46), tree30_22)]

theorem chunk30_ok :
    chunk30.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, tree30_0_ok, tree30_1_ok, tree30_2_ok,
      tree30_3_ok, tree30_4_ok, tree30_5_ok, tree30_6_ok, tree30_7_ok, tree30_8_ok, tree30_9_ok,
      tree30_10_ok, tree30_11_ok, tree30_12_ok, tree30_13_ok, tree30_14_ok, tree30_15_ok,
      tree30_16_ok, tree30_17_ok, tree30_18_ok, tree30_19_ok, tree30_20_ok, tree30_21_ok,
      tree30_22_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
