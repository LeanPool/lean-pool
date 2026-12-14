/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 33

The cell trees of 17 base pairs (2479 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 668, words [25, 36]. -/
noncomputable def tree33_0 : Cover.Tree Split :=
  .cert (certificate4301)

theorem tree33_0_ok : checkTree (spec 25 36) [] tree33_0 = true := by
  tree_decide

/-- The cell tree of the base pair 669, words [25, 37]. -/
noncomputable def tree33_1 : Cover.Tree Split :=
  .cert (certificate4302)

theorem tree33_1_ok : checkTree (spec 25 37) [] tree33_1 = true := by
  tree_decide

/-- The cell tree of the base pair 670, words [25, 38]. -/
noncomputable def tree33_2 : Cover.Tree Split :=
  .cert (certificate4303)

theorem tree33_2_ok : checkTree (spec 25 38) [] tree33_2 = true := by
  tree_decide

/-- The cell tree of the base pair 671, words [25, 39]. -/
noncomputable def tree33_3 : Cover.Tree Split :=
  .cert (certificate4304)

theorem tree33_3_ok : checkTree (spec 25 39) [] tree33_3 = true := by
  tree_decide

/-- The cell tree of the base pair 672, words [25, 40]. -/
noncomputable def tree33_4 : Cover.Tree Split :=
  .cert (certificate4305)

theorem tree33_4_ok : checkTree (spec 25 40) [] tree33_4 = true := by
  tree_decide

/-- The cell tree of the base pair 673, words [25, 42]. -/
noncomputable def tree33_5 : Cover.Tree Split :=
  .cert (certificate4306)

theorem tree33_5_ok : checkTree (spec 25 42) [] tree33_5 = true := by
  tree_decide

/-- The cell tree of the base pair 674, words [25, 43]. -/
noncomputable def tree33_6 : Cover.Tree Split :=
  .cert (certificate4307)

theorem tree33_6_ok : checkTree (spec 25 43) [] tree33_6 = true := by
  tree_decide

/-- The cell tree of the base pair 675, words [25, 44]. -/
noncomputable def tree33_7 : Cover.Tree Split :=
  .cert (certificate4308)

theorem tree33_7_ok : checkTree (spec 25 44) [] tree33_7 = true := by
  tree_decide

/-- The cell tree of the base pair 676, words [25, 47]. -/
noncomputable def tree33_8 : Cover.Tree Split :=
  .cert (certificate4309)

theorem tree33_8_ok : checkTree (spec 25 47) [] tree33_8 = true := by
  tree_decide

/-- The cell tree of the base pair 677, words [25, 48]. -/
noncomputable def tree33_9 : Cover.Tree Split :=
  .cert (certificate4310)

theorem tree33_9_ok : checkTree (spec 25 48) [] tree33_9 = true := by
  tree_decide

/-- The cell tree of the base pair 678, words [25, 49]. -/
noncomputable def tree33_10 : Cover.Tree Split :=
  .cert (certificate4311)

theorem tree33_10_ok : checkTree (spec 25 49) [] tree33_10 = true := by
  tree_decide

/-- The cell tree of the base pair 679, words [26, 29]. -/
noncomputable def tree33_11 : Cover.Tree Split :=
  .cert (certificate4312)

theorem tree33_11_ok : checkTree (spec 26 29) [] tree33_11 = true := by
  tree_decide

/-- The cell tree of the base pair 680, words [26, 30]. -/
noncomputable def tree33_12 : Cover.Tree Split :=
  .cert (certificate4313)

theorem tree33_12_ok : checkTree (spec 26 30) [] tree33_12 = true := by
  tree_decide

/-- The cell tree of the base pair 681, words [26, 32]. -/
noncomputable def tree33_13 : Cover.Tree Split :=
  .cert (certificate4314)

theorem tree33_13_ok : checkTree (spec 26 32) [] tree33_13 = true := by
  tree_decide

/-- The cell tree of the base pair 682, words [26, 33]. -/
noncomputable def tree33_14 : Cover.Tree Split :=
  .cert (certificate4315)

theorem tree33_14_ok : checkTree (spec 26 33) [] tree33_14 = true := by
  tree_decide

/-- The cell tree of the base pair 683, words [26, 34]. -/
noncomputable def tree33_15 : Cover.Tree Split :=
  .cert (certificate4316)

theorem tree33_15_ok : checkTree (spec 26 34) [] tree33_15 = true := by
  tree_decide

/-- The cell tree of the base pair 684, words [26, 40]. -/
noncomputable def tree33_16 : Cover.Tree Split :=
  .cert (certificate4317)

theorem tree33_16_ok : checkTree (spec 26 40) [] tree33_16 = true := by
  tree_decide

/-- The base pairs of chunk 33 with their trees. -/
noncomputable def chunk33 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((25, 36), tree33_0),
    ((25, 37), tree33_1),
    ((25, 38), tree33_2),
    ((25, 39), tree33_3),
    ((25, 40), tree33_4),
    ((25, 42), tree33_5),
    ((25, 43), tree33_6),
    ((25, 44), tree33_7),
    ((25, 47), tree33_8),
    ((25, 48), tree33_9),
    ((25, 49), tree33_10),
    ((26, 29), tree33_11),
    ((26, 30), tree33_12),
    ((26, 32), tree33_13),
    ((26, 33), tree33_14),
    ((26, 34), tree33_15),
    ((26, 40), tree33_16)]

theorem chunk33_ok :
    chunk33.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, tree33_0_ok, tree33_1_ok, tree33_2_ok,
      tree33_3_ok, tree33_4_ok, tree33_5_ok, tree33_6_ok, tree33_7_ok, tree33_8_ok, tree33_9_ok,
      tree33_10_ok, tree33_11_ok, tree33_12_ok, tree33_13_ok, tree33_14_ok, tree33_15_ok,
      tree33_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
