/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block25
public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 34

The cell trees of 24 base pairs (2425 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 685, words [26, 41]. -/
noncomputable def tree34_0 : Cover.Tree Split :=
  .cert (certificate4318)

theorem tree34_0_ok : checkTree (spec 26 41) [] tree34_0 = true := by
  tree_decide

/-- The cell tree of the base pair 686, words [26, 44]. -/
noncomputable def tree34_1 : Cover.Tree Split :=
  .cert (certificate4319)

theorem tree34_1_ok : checkTree (spec 26 44) [] tree34_1 = true := by
  tree_decide

/-- The cell tree of the base pair 687, words [26, 45]. -/
noncomputable def tree34_2 : Cover.Tree Split :=
  .cert (certificate4320)

theorem tree34_2_ok : checkTree (spec 26 45) [] tree34_2 = true := by
  tree_decide

/-- The cell tree of the base pair 688, words [26, 46]. -/
noncomputable def tree34_3 : Cover.Tree Split :=
  .cert (certificate4321)

theorem tree34_3_ok : checkTree (spec 26 46) [] tree34_3 = true := by
  tree_decide

/-- The cell tree of the base pair 689, words [26, 49]. -/
noncomputable def tree34_4 : Cover.Tree Split :=
  .cert (certificate4322)

theorem tree34_4_ok : checkTree (spec 26 49) [] tree34_4 = true := by
  tree_decide

/-- The cell tree of the base pair 690, words [26, 50]. -/
noncomputable def tree34_5 : Cover.Tree Split :=
  .cert (certificate4323)

theorem tree34_5_ok : checkTree (spec 26 50) [] tree34_5 = true := by
  tree_decide

/-- The cell tree of the base pair 691, words [26, 51]. -/
noncomputable def tree34_6 : Cover.Tree Split :=
  .cert (certificate4324)

theorem tree34_6_ok : checkTree (spec 26 51) [] tree34_6 = true := by
  tree_decide

/-- The cell tree of the base pair 692, words [27, 28]. -/
noncomputable def tree34_7 : Cover.Tree Split :=
  .cert (certificate4325)

theorem tree34_7_ok : checkTree (spec 27 28) [] tree34_7 = true := by
  tree_decide

/-- The cell tree of the base pair 693, words [27, 29]. -/
noncomputable def tree34_8 : Cover.Tree Split :=
  .cert (certificate4326)

theorem tree34_8_ok : checkTree (spec 27 29) [] tree34_8 = true := by
  tree_decide

/-- The cell tree of the base pair 694, words [27, 30]. -/
noncomputable def tree34_9 : Cover.Tree Split :=
  .cert (certificate4327)

theorem tree34_9_ok : checkTree (spec 27 30) [] tree34_9 = true := by
  tree_decide

/-- The cell tree of the base pair 695, words [27, 31]. -/
noncomputable def tree34_10 : Cover.Tree Split :=
  .cert (certificate4328)

theorem tree34_10_ok : checkTree (spec 27 31) [] tree34_10 = true := by
  tree_decide

/-- The cell tree of the base pair 696, words [27, 32]. -/
noncomputable def tree34_11 : Cover.Tree Split :=
  .cert (certificate4329)

theorem tree34_11_ok : checkTree (spec 27 32) [] tree34_11 = true := by
  tree_decide

/-- The cell tree of the base pair 697, words [27, 33]. -/
noncomputable def tree34_12 : Cover.Tree Split :=
  .cert (certificate4330)

theorem tree34_12_ok : checkTree (spec 27 33) [] tree34_12 = true := by
  tree_decide

/-- The cell tree of the base pair 698, words [27, 34]. -/
noncomputable def tree34_13 : Cover.Tree Split :=
  .cert (certificate4331)

theorem tree34_13_ok : checkTree (spec 27 34) [] tree34_13 = true := by
  tree_decide

/-- The cell tree of the base pair 699, words [27, 38]. -/
noncomputable def tree34_14 : Cover.Tree Split :=
  .cert (certificate4332)

theorem tree34_14_ok : checkTree (spec 27 38) [] tree34_14 = true := by
  tree_decide

/-- The cell tree of the base pair 700, words [27, 39]. -/
noncomputable def tree34_15 : Cover.Tree Split :=
  .cert (certificate4333)

theorem tree34_15_ok : checkTree (spec 27 39) [] tree34_15 = true := by
  tree_decide

/-- The cell tree of the base pair 701, words [27, 40]. -/
noncomputable def tree34_16 : Cover.Tree Split :=
  .cert (certificate4334)

theorem tree34_16_ok : checkTree (spec 27 40) [] tree34_16 = true := by
  tree_decide

/-- The cell tree of the base pair 702, words [27, 41]. -/
noncomputable def tree34_17 : Cover.Tree Split :=
  .cert (certificate4335)

theorem tree34_17_ok : checkTree (spec 27 41) [] tree34_17 = true := by
  tree_decide

/-- The cell tree of the base pair 703, words [27, 42]. -/
noncomputable def tree34_18 : Cover.Tree Split :=
  .cert (certificate4336)

theorem tree34_18_ok : checkTree (spec 27 42) [] tree34_18 = true := by
  tree_decide

/-- The cell tree of the base pair 704, words [27, 43]. -/
noncomputable def tree34_19 : Cover.Tree Split :=
  .cert (certificate4337)

theorem tree34_19_ok : checkTree (spec 27 43) [] tree34_19 = true := by
  tree_decide

/-- The cell tree of the base pair 705, words [27, 44]. -/
noncomputable def tree34_20 : Cover.Tree Split :=
  .cert (certificate4338)

theorem tree34_20_ok : checkTree (spec 27 44) [] tree34_20 = true := by
  tree_decide

/-- The cell tree of the base pair 706, words [27, 45]. -/
noncomputable def tree34_21 : Cover.Tree Split :=
  .cert (certificate4339)

theorem tree34_21_ok : checkTree (spec 27 45) [] tree34_21 = true := by
  tree_decide

/-- The cell tree of the base pair 707, words [27, 46]. -/
noncomputable def tree34_22 : Cover.Tree Split :=
  .cert (certificate4340)

theorem tree34_22_ok : checkTree (spec 27 46) [] tree34_22 = true := by
  tree_decide

/-- The cell tree of the base pair 708, words [27, 47]. -/
noncomputable def tree34_23 : Cover.Tree Split :=
  .cert (certificate4341)

theorem tree34_23_ok : checkTree (spec 27 47) [] tree34_23 = true := by
  tree_decide

/-- The base pairs of chunk 34 with their trees. -/
noncomputable def chunk34 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((26, 41), tree34_0),
    ((26, 44), tree34_1),
    ((26, 45), tree34_2),
    ((26, 46), tree34_3),
    ((26, 49), tree34_4),
    ((26, 50), tree34_5),
    ((26, 51), tree34_6),
    ((27, 28), tree34_7),
    ((27, 29), tree34_8),
    ((27, 30), tree34_9),
    ((27, 31), tree34_10),
    ((27, 32), tree34_11),
    ((27, 33), tree34_12),
    ((27, 34), tree34_13),
    ((27, 38), tree34_14),
    ((27, 39), tree34_15),
    ((27, 40), tree34_16),
    ((27, 41), tree34_17),
    ((27, 42), tree34_18),
    ((27, 43), tree34_19),
    ((27, 44), tree34_20),
    ((27, 45), tree34_21),
    ((27, 46), tree34_22),
    ((27, 47), tree34_23)]

theorem chunk34_ok :
    chunk34.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, tree34_0_ok, tree34_1_ok, tree34_2_ok,
      tree34_3_ok, tree34_4_ok, tree34_5_ok, tree34_6_ok, tree34_7_ok, tree34_8_ok, tree34_9_ok,
      tree34_10_ok, tree34_11_ok, tree34_12_ok, tree34_13_ok, tree34_14_ok, tree34_15_ok,
      tree34_16_ok, tree34_17_ok, tree34_18_ok, tree34_19_ok, tree34_20_ok, tree34_21_ok,
      tree34_22_ok, tree34_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
