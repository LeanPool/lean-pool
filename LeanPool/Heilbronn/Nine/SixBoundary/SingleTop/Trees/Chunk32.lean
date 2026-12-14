/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 32

The cell trees of 28 base pairs (2456 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 640, words [24, 26]. -/
noncomputable def tree32_0 : Cover.Tree Split :=
  .cert (certificate4273)

theorem tree32_0_ok : checkTree (spec 24 26) [] tree32_0 = true := by
  tree_decide

/-- The cell tree of the base pair 641, words [24, 27]. -/
noncomputable def tree32_1 : Cover.Tree Split :=
  .cert (certificate4274)

theorem tree32_1_ok : checkTree (spec 24 27) [] tree32_1 = true := by
  tree_decide

/-- The cell tree of the base pair 642, words [24, 28]. -/
noncomputable def tree32_2 : Cover.Tree Split :=
  .cert (certificate4275)

theorem tree32_2_ok : checkTree (spec 24 28) [] tree32_2 = true := by
  tree_decide

/-- The cell tree of the base pair 643, words [24, 30]. -/
noncomputable def tree32_3 : Cover.Tree Split :=
  .cert (certificate4276)

theorem tree32_3_ok : checkTree (spec 24 30) [] tree32_3 = true := by
  tree_decide

/-- The cell tree of the base pair 644, words [24, 31]. -/
noncomputable def tree32_4 : Cover.Tree Split :=
  .cert (certificate4277)

theorem tree32_4_ok : checkTree (spec 24 31) [] tree32_4 = true := by
  tree_decide

/-- The cell tree of the base pair 645, words [24, 33]. -/
noncomputable def tree32_5 : Cover.Tree Split :=
  .cert (certificate4278)

theorem tree32_5_ok : checkTree (spec 24 33) [] tree32_5 = true := by
  tree_decide

/-- The cell tree of the base pair 646, words [24, 34]. -/
noncomputable def tree32_6 : Cover.Tree Split :=
  .cert (certificate4279)

theorem tree32_6_ok : checkTree (spec 24 34) [] tree32_6 = true := by
  tree_decide

/-- The cell tree of the base pair 647, words [24, 35]. -/
noncomputable def tree32_7 : Cover.Tree Split :=
  .cert (certificate4280)

theorem tree32_7_ok : checkTree (spec 24 35) [] tree32_7 = true := by
  tree_decide

/-- The cell tree of the base pair 648, words [24, 36]. -/
noncomputable def tree32_8 : Cover.Tree Split :=
  .cert (certificate4281)

theorem tree32_8_ok : checkTree (spec 24 36) [] tree32_8 = true := by
  tree_decide

/-- The cell tree of the base pair 649, words [24, 37]. -/
noncomputable def tree32_9 : Cover.Tree Split :=
  .cert (certificate4282)

theorem tree32_9_ok : checkTree (spec 24 37) [] tree32_9 = true := by
  tree_decide

/-- The cell tree of the base pair 650, words [24, 38]. -/
noncomputable def tree32_10 : Cover.Tree Split :=
  .cert (certificate4283)

theorem tree32_10_ok : checkTree (spec 24 38) [] tree32_10 = true := by
  tree_decide

/-- The cell tree of the base pair 651, words [24, 39]. -/
noncomputable def tree32_11 : Cover.Tree Split :=
  .cert (certificate4284)

theorem tree32_11_ok : checkTree (spec 24 39) [] tree32_11 = true := by
  tree_decide

/-- The cell tree of the base pair 652, words [24, 41]. -/
noncomputable def tree32_12 : Cover.Tree Split :=
  .cert (certificate4285)

theorem tree32_12_ok : checkTree (spec 24 41) [] tree32_12 = true := by
  tree_decide

/-- The cell tree of the base pair 653, words [24, 42]. -/
noncomputable def tree32_13 : Cover.Tree Split :=
  .cert (certificate4286)

theorem tree32_13_ok : checkTree (spec 24 42) [] tree32_13 = true := by
  tree_decide

/-- The cell tree of the base pair 654, words [24, 43]. -/
noncomputable def tree32_14 : Cover.Tree Split :=
  .cert (certificate4287)

theorem tree32_14_ok : checkTree (spec 24 43) [] tree32_14 = true := by
  tree_decide

/-- The cell tree of the base pair 655, words [24, 45]. -/
noncomputable def tree32_15 : Cover.Tree Split :=
  .cert (certificate4288)

theorem tree32_15_ok : checkTree (spec 24 45) [] tree32_15 = true := by
  tree_decide

/-- The cell tree of the base pair 656, words [24, 46]. -/
noncomputable def tree32_16 : Cover.Tree Split :=
  .cert (certificate4289)

theorem tree32_16_ok : checkTree (spec 24 46) [] tree32_16 = true := by
  tree_decide

/-- The cell tree of the base pair 657, words [24, 47]. -/
noncomputable def tree32_17 : Cover.Tree Split :=
  .cert (certificate4290)

theorem tree32_17_ok : checkTree (spec 24 47) [] tree32_17 = true := by
  tree_decide

/-- The cell tree of the base pair 658, words [24, 48]. -/
noncomputable def tree32_18 : Cover.Tree Split :=
  .cert (certificate4291)

theorem tree32_18_ok : checkTree (spec 24 48) [] tree32_18 = true := by
  tree_decide

/-- The cell tree of the base pair 659, words [24, 50]. -/
noncomputable def tree32_19 : Cover.Tree Split :=
  .cert (certificate4292)

theorem tree32_19_ok : checkTree (spec 24 50) [] tree32_19 = true := by
  tree_decide

/-- The cell tree of the base pair 660, words [24, 51]. -/
noncomputable def tree32_20 : Cover.Tree Split :=
  .cert (certificate4293)

theorem tree32_20_ok : checkTree (spec 24 51) [] tree32_20 = true := by
  tree_decide

/-- The cell tree of the base pair 661, words [25, 26]. -/
noncomputable def tree32_21 : Cover.Tree Split :=
  .cert (certificate4294)

theorem tree32_21_ok : checkTree (spec 25 26) [] tree32_21 = true := by
  tree_decide

/-- The cell tree of the base pair 662, words [25, 27]. -/
noncomputable def tree32_22 : Cover.Tree Split :=
  .cert (certificate4295)

theorem tree32_22_ok : checkTree (spec 25 27) [] tree32_22 = true := by
  tree_decide

/-- The cell tree of the base pair 663, words [25, 28]. -/
noncomputable def tree32_23 : Cover.Tree Split :=
  .cert (certificate4296)

theorem tree32_23_ok : checkTree (spec 25 28) [] tree32_23 = true := by
  tree_decide

/-- The cell tree of the base pair 664, words [25, 29]. -/
noncomputable def tree32_24 : Cover.Tree Split :=
  .cert (certificate4297)

theorem tree32_24_ok : checkTree (spec 25 29) [] tree32_24 = true := by
  tree_decide

/-- The cell tree of the base pair 665, words [25, 31]. -/
noncomputable def tree32_25 : Cover.Tree Split :=
  .cert (certificate4298)

theorem tree32_25_ok : checkTree (spec 25 31) [] tree32_25 = true := by
  tree_decide

/-- The cell tree of the base pair 666, words [25, 32]. -/
noncomputable def tree32_26 : Cover.Tree Split :=
  .cert (certificate4299)

theorem tree32_26_ok : checkTree (spec 25 32) [] tree32_26 = true := by
  tree_decide

/-- The cell tree of the base pair 667, words [25, 35]. -/
noncomputable def tree32_27 : Cover.Tree Split :=
  .cert (certificate4300)

theorem tree32_27_ok : checkTree (spec 25 35) [] tree32_27 = true := by
  tree_decide

/-- The base pairs of chunk 32 with their trees. -/
noncomputable def chunk32 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((24, 26), tree32_0),
    ((24, 27), tree32_1),
    ((24, 28), tree32_2),
    ((24, 30), tree32_3),
    ((24, 31), tree32_4),
    ((24, 33), tree32_5),
    ((24, 34), tree32_6),
    ((24, 35), tree32_7),
    ((24, 36), tree32_8),
    ((24, 37), tree32_9),
    ((24, 38), tree32_10),
    ((24, 39), tree32_11),
    ((24, 41), tree32_12),
    ((24, 42), tree32_13),
    ((24, 43), tree32_14),
    ((24, 45), tree32_15),
    ((24, 46), tree32_16),
    ((24, 47), tree32_17),
    ((24, 48), tree32_18),
    ((24, 50), tree32_19),
    ((24, 51), tree32_20),
    ((25, 26), tree32_21),
    ((25, 27), tree32_22),
    ((25, 28), tree32_23),
    ((25, 29), tree32_24),
    ((25, 31), tree32_25),
    ((25, 32), tree32_26),
    ((25, 35), tree32_27)]

theorem chunk32_ok :
    chunk32.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, tree32_0_ok, tree32_1_ok, tree32_2_ok,
      tree32_3_ok, tree32_4_ok, tree32_5_ok, tree32_6_ok, tree32_7_ok, tree32_8_ok, tree32_9_ok,
      tree32_10_ok, tree32_11_ok, tree32_12_ok, tree32_13_ok, tree32_14_ok, tree32_15_ok,
      tree32_16_ok, tree32_17_ok, tree32_18_ok, tree32_19_ok, tree32_20_ok, tree32_21_ok,
      tree32_22_ok, tree32_23_ok, tree32_24_ok, tree32_25_ok, tree32_26_ok, tree32_27_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
