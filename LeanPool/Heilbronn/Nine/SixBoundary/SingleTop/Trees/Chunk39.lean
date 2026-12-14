/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 39

The cell trees of 32 base pairs (2449 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 834, words [37, 51]. -/
noncomputable def tree39_0 : Cover.Tree Split :=
  .cert (certificate4467)

theorem tree39_0_ok : checkTree (spec 37 51) [] tree39_0 = true := by
  tree_decide

/-- The cell tree of the base pair 835, words [38, 40]. -/
noncomputable def tree39_1 : Cover.Tree Split :=
  .cert (certificate4468)

theorem tree39_1_ok : checkTree (spec 38 40) [] tree39_1 = true := by
  tree_decide

/-- The cell tree of the base pair 836, words [38, 41]. -/
noncomputable def tree39_2 : Cover.Tree Split :=
  .cert (certificate4469)

theorem tree39_2_ok : checkTree (spec 38 41) [] tree39_2 = true := by
  tree_decide

/-- The cell tree of the base pair 837, words [38, 45]. -/
noncomputable def tree39_3 : Cover.Tree Split :=
  .cert (certificate4470)

theorem tree39_3_ok : checkTree (spec 38 45) [] tree39_3 = true := by
  tree_decide

/-- The cell tree of the base pair 838, words [38, 46]. -/
noncomputable def tree39_4 : Cover.Tree Split :=
  .cert (certificate4471)

theorem tree39_4_ok : checkTree (spec 38 46) [] tree39_4 = true := by
  tree_decide

/-- The cell tree of the base pair 839, words [38, 50]. -/
noncomputable def tree39_5 : Cover.Tree Split :=
  .cert (certificate4472)

theorem tree39_5_ok : checkTree (spec 38 50) [] tree39_5 = true := by
  tree_decide

/-- The cell tree of the base pair 840, words [38, 51]. -/
noncomputable def tree39_6 : Cover.Tree Split :=
  .cert (certificate4473)

theorem tree39_6_ok : checkTree (spec 38 51) [] tree39_6 = true := by
  tree_decide

/-- The cell tree of the base pair 841, words [39, 40]. -/
noncomputable def tree39_7 : Cover.Tree Split :=
  .cert (certificate4474)

theorem tree39_7_ok : checkTree (spec 39 40) [] tree39_7 = true := by
  tree_decide

/-- The cell tree of the base pair 842, words [39, 41]. -/
noncomputable def tree39_8 : Cover.Tree Split :=
  .cert (certificate4475)

theorem tree39_8_ok : checkTree (spec 39 41) [] tree39_8 = true := by
  tree_decide

/-- The cell tree of the base pair 843, words [39, 45]. -/
noncomputable def tree39_9 : Cover.Tree Split :=
  .cert (certificate4476)

theorem tree39_9_ok : checkTree (spec 39 45) [] tree39_9 = true := by
  tree_decide

/-- The cell tree of the base pair 844, words [39, 46]. -/
noncomputable def tree39_10 : Cover.Tree Split :=
  .cert (certificate4477)

theorem tree39_10_ok : checkTree (spec 39 46) [] tree39_10 = true := by
  tree_decide

/-- The cell tree of the base pair 845, words [39, 50]. -/
noncomputable def tree39_11 : Cover.Tree Split :=
  .cert (certificate4478)

theorem tree39_11_ok : checkTree (spec 39 50) [] tree39_11 = true := by
  tree_decide

/-- The cell tree of the base pair 846, words [39, 51]. -/
noncomputable def tree39_12 : Cover.Tree Split :=
  .cert (certificate4479)

theorem tree39_12_ok : checkTree (spec 39 51) [] tree39_12 = true := by
  tree_decide

/-- The cell tree of the base pair 847, words [40, 41]. -/
noncomputable def tree39_13 : Cover.Tree Split :=
  .cert (certificate4480)

theorem tree39_13_ok : checkTree (spec 40 41) [] tree39_13 = true := by
  tree_decide

/-- The cell tree of the base pair 848, words [40, 42]. -/
noncomputable def tree39_14 : Cover.Tree Split :=
  .cert (certificate4481)

theorem tree39_14_ok : checkTree (spec 40 42) [] tree39_14 = true := by
  tree_decide

/-- The cell tree of the base pair 849, words [40, 43]. -/
noncomputable def tree39_15 : Cover.Tree Split :=
  .cert (certificate4482)

theorem tree39_15_ok : checkTree (spec 40 43) [] tree39_15 = true := by
  tree_decide

/-- The cell tree of the base pair 850, words [40, 45]. -/
noncomputable def tree39_16 : Cover.Tree Split :=
  .cert (certificate4483)

theorem tree39_16_ok : checkTree (spec 40 45) [] tree39_16 = true := by
  tree_decide

/-- The cell tree of the base pair 851, words [40, 46]. -/
noncomputable def tree39_17 : Cover.Tree Split :=
  .cert (certificate4484)

theorem tree39_17_ok : checkTree (spec 40 46) [] tree39_17 = true := by
  tree_decide

/-- The cell tree of the base pair 852, words [40, 47]. -/
noncomputable def tree39_18 : Cover.Tree Split :=
  .cert (certificate4485)

theorem tree39_18_ok : checkTree (spec 40 47) [] tree39_18 = true := by
  tree_decide

/-- The cell tree of the base pair 853, words [40, 48]. -/
noncomputable def tree39_19 : Cover.Tree Split :=
  .cert (certificate4486)

theorem tree39_19_ok : checkTree (spec 40 48) [] tree39_19 = true := by
  tree_decide

/-- The cell tree of the base pair 854, words [40, 50]. -/
noncomputable def tree39_20 : Cover.Tree Split :=
  .cert (certificate4487)

theorem tree39_20_ok : checkTree (spec 40 50) [] tree39_20 = true := by
  tree_decide

/-- The cell tree of the base pair 855, words [40, 51]. -/
noncomputable def tree39_21 : Cover.Tree Split :=
  .cert (certificate4488)

theorem tree39_21_ok : checkTree (spec 40 51) [] tree39_21 = true := by
  tree_decide

/-- The cell tree of the base pair 856, words [41, 42]. -/
noncomputable def tree39_22 : Cover.Tree Split :=
  .cert (certificate4489)

theorem tree39_22_ok : checkTree (spec 41 42) [] tree39_22 = true := by
  tree_decide

/-- The cell tree of the base pair 857, words [41, 43]. -/
noncomputable def tree39_23 : Cover.Tree Split :=
  .cert (certificate4490)

theorem tree39_23_ok : checkTree (spec 41 43) [] tree39_23 = true := by
  tree_decide

/-- The cell tree of the base pair 858, words [41, 44]. -/
noncomputable def tree39_24 : Cover.Tree Split :=
  .cert (certificate4491)

theorem tree39_24_ok : checkTree (spec 41 44) [] tree39_24 = true := by
  tree_decide

/-- The cell tree of the base pair 859, words [41, 47]. -/
noncomputable def tree39_25 : Cover.Tree Split :=
  .cert (certificate4492)

theorem tree39_25_ok : checkTree (spec 41 47) [] tree39_25 = true := by
  tree_decide

/-- The cell tree of the base pair 860, words [41, 48]. -/
noncomputable def tree39_26 : Cover.Tree Split :=
  .cert (certificate4493)

theorem tree39_26_ok : checkTree (spec 41 48) [] tree39_26 = true := by
  tree_decide

/-- The cell tree of the base pair 861, words [41, 49]. -/
noncomputable def tree39_27 : Cover.Tree Split :=
  .cert (certificate4494)

theorem tree39_27_ok : checkTree (spec 41 49) [] tree39_27 = true := by
  tree_decide

/-- The cell tree of the base pair 862, words [42, 44]. -/
noncomputable def tree39_28 : Cover.Tree Split :=
  .cert (certificate4495)

theorem tree39_28_ok : checkTree (spec 42 44) [] tree39_28 = true := by
  tree_decide

/-- The cell tree of the base pair 863, words [42, 45]. -/
noncomputable def tree39_29 : Cover.Tree Split :=
  .cert (certificate4496)

theorem tree39_29_ok : checkTree (spec 42 45) [] tree39_29 = true := by
  tree_decide

/-- The cell tree of the base pair 864, words [42, 46]. -/
noncomputable def tree39_30 : Cover.Tree Split :=
  .cert (certificate4497)

theorem tree39_30_ok : checkTree (spec 42 46) [] tree39_30 = true := by
  tree_decide

/-- The cell tree of the base pair 865, words [42, 50]. -/
noncomputable def tree39_31 : Cover.Tree Split :=
  .cert (certificate4498)

theorem tree39_31_ok : checkTree (spec 42 50) [] tree39_31 = true := by
  tree_decide

/-- The base pairs of chunk 39 with their trees. -/
noncomputable def chunk39 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((37, 51), tree39_0),
    ((38, 40), tree39_1),
    ((38, 41), tree39_2),
    ((38, 45), tree39_3),
    ((38, 46), tree39_4),
    ((38, 50), tree39_5),
    ((38, 51), tree39_6),
    ((39, 40), tree39_7),
    ((39, 41), tree39_8),
    ((39, 45), tree39_9),
    ((39, 46), tree39_10),
    ((39, 50), tree39_11),
    ((39, 51), tree39_12),
    ((40, 41), tree39_13),
    ((40, 42), tree39_14),
    ((40, 43), tree39_15),
    ((40, 45), tree39_16),
    ((40, 46), tree39_17),
    ((40, 47), tree39_18),
    ((40, 48), tree39_19),
    ((40, 50), tree39_20),
    ((40, 51), tree39_21),
    ((41, 42), tree39_22),
    ((41, 43), tree39_23),
    ((41, 44), tree39_24),
    ((41, 47), tree39_25),
    ((41, 48), tree39_26),
    ((41, 49), tree39_27),
    ((42, 44), tree39_28),
    ((42, 45), tree39_29),
    ((42, 46), tree39_30),
    ((42, 50), tree39_31)]

theorem chunk39_ok :
    chunk39.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, tree39_0_ok, tree39_1_ok, tree39_2_ok,
      tree39_3_ok, tree39_4_ok, tree39_5_ok, tree39_6_ok, tree39_7_ok, tree39_8_ok, tree39_9_ok,
      tree39_10_ok, tree39_11_ok, tree39_12_ok, tree39_13_ok, tree39_14_ok, tree39_15_ok,
      tree39_16_ok, tree39_17_ok, tree39_18_ok, tree39_19_ok, tree39_20_ok, tree39_21_ok,
      tree39_22_ok, tree39_23_ok, tree39_24_ok, tree39_25_ok, tree39_26_ok, tree39_27_ok,
      tree39_28_ok, tree39_29_ok, tree39_30_ok, tree39_31_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
