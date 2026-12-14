/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 36

The cell trees of 40 base pairs (2435 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 741, words [29, 51]. -/
noncomputable def tree36_0 : Cover.Tree Split :=
  .cert (certificate4374)

theorem tree36_0_ok : checkTree (spec 29 51) [] tree36_0 = true := by
  tree_decide

/-- The cell tree of the base pair 742, words [30, 31]. -/
noncomputable def tree36_1 : Cover.Tree Split :=
  .cert (certificate4375)

theorem tree36_1_ok : checkTree (spec 30 31) [] tree36_1 = true := by
  tree_decide

/-- The cell tree of the base pair 743, words [30, 32]. -/
noncomputable def tree36_2 : Cover.Tree Split :=
  .cert (certificate4376)

theorem tree36_2_ok : checkTree (spec 30 32) [] tree36_2 = true := by
  tree_decide

/-- The cell tree of the base pair 744, words [30, 35]. -/
noncomputable def tree36_3 : Cover.Tree Split :=
  .cert (certificate4377)

theorem tree36_3_ok : checkTree (spec 30 35) [] tree36_3 = true := by
  tree_decide

/-- The cell tree of the base pair 745, words [30, 36]. -/
noncomputable def tree36_4 : Cover.Tree Split :=
  .cert (certificate4378)

theorem tree36_4_ok : checkTree (spec 30 36) [] tree36_4 = true := by
  tree_decide

/-- The cell tree of the base pair 746, words [30, 37]. -/
noncomputable def tree36_5 : Cover.Tree Split :=
  .cert (certificate4379)

theorem tree36_5_ok : checkTree (spec 30 37) [] tree36_5 = true := by
  tree_decide

/-- The cell tree of the base pair 747, words [30, 38]. -/
noncomputable def tree36_6 : Cover.Tree Split :=
  .cert (certificate4380)

theorem tree36_6_ok : checkTree (spec 30 38) [] tree36_6 = true := by
  tree_decide

/-- The cell tree of the base pair 748, words [30, 39]. -/
noncomputable def tree36_7 : Cover.Tree Split :=
  .cert (certificate4381)

theorem tree36_7_ok : checkTree (spec 30 39) [] tree36_7 = true := by
  tree_decide

/-- The cell tree of the base pair 749, words [30, 40]. -/
noncomputable def tree36_8 : Cover.Tree Split :=
  .cert (certificate4382)

theorem tree36_8_ok : checkTree (spec 30 40) [] tree36_8 = true := by
  tree_decide

/-- The cell tree of the base pair 750, words [30, 42]. -/
noncomputable def tree36_9 : Cover.Tree Split :=
  .cert (certificate4383)

theorem tree36_9_ok : checkTree (spec 30 42) [] tree36_9 = true := by
  tree_decide

/-- The cell tree of the base pair 751, words [30, 43]. -/
noncomputable def tree36_10 : Cover.Tree Split :=
  .cert (certificate4384)

theorem tree36_10_ok : checkTree (spec 30 43) [] tree36_10 = true := by
  tree_decide

/-- The cell tree of the base pair 752, words [30, 44]. -/
noncomputable def tree36_11 : Cover.Tree Split :=
  .cert (certificate4385)

theorem tree36_11_ok : checkTree (spec 30 44) [] tree36_11 = true := by
  tree_decide

/-- The cell tree of the base pair 753, words [30, 47]. -/
noncomputable def tree36_12 : Cover.Tree Split :=
  .cert (certificate4386)

theorem tree36_12_ok : checkTree (spec 30 47) [] tree36_12 = true := by
  tree_decide

/-- The cell tree of the base pair 754, words [30, 48]. -/
noncomputable def tree36_13 : Cover.Tree Split :=
  .cert (certificate4387)

theorem tree36_13_ok : checkTree (spec 30 48) [] tree36_13 = true := by
  tree_decide

/-- The cell tree of the base pair 755, words [30, 49]. -/
noncomputable def tree36_14 : Cover.Tree Split :=
  .cert (certificate4388)

theorem tree36_14_ok : checkTree (spec 30 49) [] tree36_14 = true := by
  tree_decide

/-- The cell tree of the base pair 756, words [31, 32]. -/
noncomputable def tree36_15 : Cover.Tree Split :=
  .cert (certificate4389)

theorem tree36_15_ok : checkTree (spec 31 32) [] tree36_15 = true := by
  tree_decide

/-- The cell tree of the base pair 757, words [31, 33]. -/
noncomputable def tree36_16 : Cover.Tree Split :=
  .cert (certificate4390)

theorem tree36_16_ok : checkTree (spec 31 33) [] tree36_16 = true := by
  tree_decide

/-- The cell tree of the base pair 758, words [31, 34]. -/
noncomputable def tree36_17 : Cover.Tree Split :=
  .cert (certificate4391)

theorem tree36_17_ok : checkTree (spec 31 34) [] tree36_17 = true := by
  tree_decide

/-- The cell tree of the base pair 759, words [31, 37]. -/
noncomputable def tree36_18 : Cover.Tree Split :=
  .cert (certificate4392)

theorem tree36_18_ok : checkTree (spec 31 37) [] tree36_18 = true := by
  tree_decide

/-- The cell tree of the base pair 760, words [31, 40]. -/
noncomputable def tree36_19 : Cover.Tree Split :=
  .cert (certificate4393)

theorem tree36_19_ok : checkTree (spec 31 40) [] tree36_19 = true := by
  tree_decide

/-- The cell tree of the base pair 761, words [31, 41]. -/
noncomputable def tree36_20 : Cover.Tree Split :=
  .cert (certificate4394)

theorem tree36_20_ok : checkTree (spec 31 41) [] tree36_20 = true := by
  tree_decide

/-- The cell tree of the base pair 762, words [31, 44]. -/
noncomputable def tree36_21 : Cover.Tree Split :=
  .cert (certificate4395)

theorem tree36_21_ok : checkTree (spec 31 44) [] tree36_21 = true := by
  tree_decide

/-- The cell tree of the base pair 763, words [31, 45]. -/
noncomputable def tree36_22 : Cover.Tree Split :=
  .cert (certificate4396)

theorem tree36_22_ok : checkTree (spec 31 45) [] tree36_22 = true := by
  tree_decide

/-- The cell tree of the base pair 764, words [31, 46]. -/
noncomputable def tree36_23 : Cover.Tree Split :=
  .cert (certificate4397)

theorem tree36_23_ok : checkTree (spec 31 46) [] tree36_23 = true := by
  tree_decide

/-- The cell tree of the base pair 765, words [31, 50]. -/
noncomputable def tree36_24 : Cover.Tree Split :=
  .cert (certificate4398)

theorem tree36_24_ok : checkTree (spec 31 50) [] tree36_24 = true := by
  tree_decide

/-- The cell tree of the base pair 766, words [31, 51]. -/
noncomputable def tree36_25 : Cover.Tree Split :=
  .cert (certificate4399)

theorem tree36_25_ok : checkTree (spec 31 51) [] tree36_25 = true := by
  tree_decide

/-- The cell tree of the base pair 767, words [32, 33]. -/
noncomputable def tree36_26 : Cover.Tree Split :=
  .cert (certificate4400)

theorem tree36_26_ok : checkTree (spec 32 33) [] tree36_26 = true := by
  tree_decide

/-- The cell tree of the base pair 768, words [32, 34]. -/
noncomputable def tree36_27 : Cover.Tree Split :=
  .cert (certificate4401)

theorem tree36_27_ok : checkTree (spec 32 34) [] tree36_27 = true := by
  tree_decide

/-- The cell tree of the base pair 769, words [32, 35]. -/
noncomputable def tree36_28 : Cover.Tree Split :=
  .cert (certificate4402)

theorem tree36_28_ok : checkTree (spec 32 35) [] tree36_28 = true := by
  tree_decide

/-- The cell tree of the base pair 770, words [32, 36]. -/
noncomputable def tree36_29 : Cover.Tree Split :=
  .cert (certificate4403)

theorem tree36_29_ok : checkTree (spec 32 36) [] tree36_29 = true := by
  tree_decide

/-- The cell tree of the base pair 771, words [32, 37]. -/
noncomputable def tree36_30 : Cover.Tree Split :=
  .cert (certificate4404)

theorem tree36_30_ok : checkTree (spec 32 37) [] tree36_30 = true := by
  tree_decide

/-- The cell tree of the base pair 772, words [32, 41]. -/
noncomputable def tree36_31 : Cover.Tree Split :=
  .cert (certificate4405)

theorem tree36_31_ok : checkTree (spec 32 41) [] tree36_31 = true := by
  tree_decide

/-- The cell tree of the base pair 773, words [32, 42]. -/
noncomputable def tree36_32 : Cover.Tree Split :=
  .cert (certificate4406)

theorem tree36_32_ok : checkTree (spec 32 42) [] tree36_32 = true := by
  tree_decide

/-- The cell tree of the base pair 774, words [32, 43]. -/
noncomputable def tree36_33 : Cover.Tree Split :=
  .cert (certificate4407)

theorem tree36_33_ok : checkTree (spec 32 43) [] tree36_33 = true := by
  tree_decide

/-- The cell tree of the base pair 775, words [32, 45]. -/
noncomputable def tree36_34 : Cover.Tree Split :=
  .cert (certificate4408)

theorem tree36_34_ok : checkTree (spec 32 45) [] tree36_34 = true := by
  tree_decide

/-- The cell tree of the base pair 776, words [32, 46]. -/
noncomputable def tree36_35 : Cover.Tree Split :=
  .cert (certificate4409)

theorem tree36_35_ok : checkTree (spec 32 46) [] tree36_35 = true := by
  tree_decide

/-- The cell tree of the base pair 777, words [32, 47]. -/
noncomputable def tree36_36 : Cover.Tree Split :=
  .cert (certificate4410)

theorem tree36_36_ok : checkTree (spec 32 47) [] tree36_36 = true := by
  tree_decide

/-- The cell tree of the base pair 778, words [32, 48]. -/
noncomputable def tree36_37 : Cover.Tree Split :=
  .cert (certificate4411)

theorem tree36_37_ok : checkTree (spec 32 48) [] tree36_37 = true := by
  tree_decide

/-- The cell tree of the base pair 779, words [32, 50]. -/
noncomputable def tree36_38 : Cover.Tree Split :=
  .cert (certificate4412)

theorem tree36_38_ok : checkTree (spec 32 50) [] tree36_38 = true := by
  tree_decide

/-- The cell tree of the base pair 780, words [32, 51]. -/
noncomputable def tree36_39 : Cover.Tree Split :=
  .cert (certificate4413)

theorem tree36_39_ok : checkTree (spec 32 51) [] tree36_39 = true := by
  tree_decide

/-- The base pairs of chunk 36 with their trees. -/
noncomputable def chunk36 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((29, 51), tree36_0),
    ((30, 31), tree36_1),
    ((30, 32), tree36_2),
    ((30, 35), tree36_3),
    ((30, 36), tree36_4),
    ((30, 37), tree36_5),
    ((30, 38), tree36_6),
    ((30, 39), tree36_7),
    ((30, 40), tree36_8),
    ((30, 42), tree36_9),
    ((30, 43), tree36_10),
    ((30, 44), tree36_11),
    ((30, 47), tree36_12),
    ((30, 48), tree36_13),
    ((30, 49), tree36_14),
    ((31, 32), tree36_15),
    ((31, 33), tree36_16),
    ((31, 34), tree36_17),
    ((31, 37), tree36_18),
    ((31, 40), tree36_19),
    ((31, 41), tree36_20),
    ((31, 44), tree36_21),
    ((31, 45), tree36_22),
    ((31, 46), tree36_23),
    ((31, 50), tree36_24),
    ((31, 51), tree36_25),
    ((32, 33), tree36_26),
    ((32, 34), tree36_27),
    ((32, 35), tree36_28),
    ((32, 36), tree36_29),
    ((32, 37), tree36_30),
    ((32, 41), tree36_31),
    ((32, 42), tree36_32),
    ((32, 43), tree36_33),
    ((32, 45), tree36_34),
    ((32, 46), tree36_35),
    ((32, 47), tree36_36),
    ((32, 48), tree36_37),
    ((32, 50), tree36_38),
    ((32, 51), tree36_39)]

theorem chunk36_ok :
    chunk36.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, tree36_0_ok, tree36_1_ok, tree36_2_ok,
      tree36_3_ok, tree36_4_ok, tree36_5_ok, tree36_6_ok, tree36_7_ok, tree36_8_ok, tree36_9_ok,
      tree36_10_ok, tree36_11_ok, tree36_12_ok, tree36_13_ok, tree36_14_ok, tree36_15_ok,
      tree36_16_ok, tree36_17_ok, tree36_18_ok, tree36_19_ok, tree36_20_ok, tree36_21_ok,
      tree36_22_ok, tree36_23_ok, tree36_24_ok, tree36_25_ok, tree36_26_ok, tree36_27_ok,
      tree36_28_ok, tree36_29_ok, tree36_30_ok, tree36_31_ok, tree36_32_ok, tree36_33_ok,
      tree36_34_ok, tree36_35_ok, tree36_36_ok, tree36_37_ok, tree36_38_ok, tree36_39_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
