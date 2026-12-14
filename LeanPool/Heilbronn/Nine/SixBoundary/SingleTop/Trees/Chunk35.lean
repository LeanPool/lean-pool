/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block26

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 35

The cell trees of 32 base pairs (2360 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 709, words [27, 48]. -/
noncomputable def tree35_0 : Cover.Tree Split :=
  .cert (certificate4342)

theorem tree35_0_ok : checkTree (spec 27 48) [] tree35_0 = true := by
  tree_decide

/-- The cell tree of the base pair 710, words [27, 49]. -/
noncomputable def tree35_1 : Cover.Tree Split :=
  .cert (certificate4343)

theorem tree35_1_ok : checkTree (spec 27 49) [] tree35_1 = true := by
  tree_decide

/-- The cell tree of the base pair 711, words [27, 50]. -/
noncomputable def tree35_2 : Cover.Tree Split :=
  .cert (certificate4344)

theorem tree35_2_ok : checkTree (spec 27 50) [] tree35_2 = true := by
  tree_decide

/-- The cell tree of the base pair 712, words [27, 51]. -/
noncomputable def tree35_3 : Cover.Tree Split :=
  .cert (certificate4345)

theorem tree35_3_ok : checkTree (spec 27 51) [] tree35_3 = true := by
  tree_decide

/-- The cell tree of the base pair 713, words [28, 29]. -/
noncomputable def tree35_4 : Cover.Tree Split :=
  .cert (certificate4346)

theorem tree35_4_ok : checkTree (spec 28 29) [] tree35_4 = true := by
  tree_decide

/-- The cell tree of the base pair 714, words [28, 30]. -/
noncomputable def tree35_5 : Cover.Tree Split :=
  .cert (certificate4347)

theorem tree35_5_ok : checkTree (spec 28 30) [] tree35_5 = true := by
  tree_decide

/-- The cell tree of the base pair 715, words [28, 33]. -/
noncomputable def tree35_6 : Cover.Tree Split :=
  .cert (certificate4348)

theorem tree35_6_ok : checkTree (spec 28 33) [] tree35_6 = true := by
  tree_decide

/-- The cell tree of the base pair 716, words [28, 34]. -/
noncomputable def tree35_7 : Cover.Tree Split :=
  .cert (certificate4349)

theorem tree35_7_ok : checkTree (spec 28 34) [] tree35_7 = true := by
  tree_decide

/-- The cell tree of the base pair 717, words [28, 37]. -/
noncomputable def tree35_8 : Cover.Tree Split :=
  .cert (certificate4350)

theorem tree35_8_ok : checkTree (spec 28 37) [] tree35_8 = true := by
  tree_decide

/-- The cell tree of the base pair 718, words [28, 40]. -/
noncomputable def tree35_9 : Cover.Tree Split :=
  .cert (certificate4351)

theorem tree35_9_ok : checkTree (spec 28 40) [] tree35_9 = true := by
  tree_decide

/-- The cell tree of the base pair 719, words [28, 41]. -/
noncomputable def tree35_10 : Cover.Tree Split :=
  .cert (certificate4352)

theorem tree35_10_ok : checkTree (spec 28 41) [] tree35_10 = true := by
  tree_decide

/-- The cell tree of the base pair 720, words [28, 45]. -/
noncomputable def tree35_11 : Cover.Tree Split :=
  .cert (certificate4353)

theorem tree35_11_ok : checkTree (spec 28 45) [] tree35_11 = true := by
  tree_decide

/-- The cell tree of the base pair 721, words [28, 46]. -/
noncomputable def tree35_12 : Cover.Tree Split :=
  .cert (certificate4354)

theorem tree35_12_ok : checkTree (spec 28 46) [] tree35_12 = true := by
  tree_decide

/-- The cell tree of the base pair 722, words [28, 50]. -/
noncomputable def tree35_13 : Cover.Tree Split :=
  .cert (certificate4355)

theorem tree35_13_ok : checkTree (spec 28 50) [] tree35_13 = true := by
  tree_decide

/-- The cell tree of the base pair 723, words [28, 51]. -/
noncomputable def tree35_14 : Cover.Tree Split :=
  .cert (certificate4356)

theorem tree35_14_ok : checkTree (spec 28 51) [] tree35_14 = true := by
  tree_decide

/-- The cell tree of the base pair 724, words [29, 30]. -/
noncomputable def tree35_15 : Cover.Tree Split :=
  .cert (certificate4357)

theorem tree35_15_ok : checkTree (spec 29 30) [] tree35_15 = true := by
  tree_decide

/-- The cell tree of the base pair 725, words [29, 31]. -/
noncomputable def tree35_16 : Cover.Tree Split :=
  .cert (certificate4358)

theorem tree35_16_ok : checkTree (spec 29 31) [] tree35_16 = true := by
  tree_decide

/-- The cell tree of the base pair 726, words [29, 33]. -/
noncomputable def tree35_17 : Cover.Tree Split :=
  .cert (certificate4359)

theorem tree35_17_ok : checkTree (spec 29 33) [] tree35_17 = true := by
  tree_decide

/-- The cell tree of the base pair 727, words [29, 34]. -/
noncomputable def tree35_18 : Cover.Tree Split :=
  .cert (certificate4360)

theorem tree35_18_ok : checkTree (spec 29 34) [] tree35_18 = true := by
  tree_decide

/-- The cell tree of the base pair 728, words [29, 35]. -/
noncomputable def tree35_19 : Cover.Tree Split :=
  .cert (certificate4361)

theorem tree35_19_ok : checkTree (spec 29 35) [] tree35_19 = true := by
  tree_decide

/-- The cell tree of the base pair 729, words [29, 36]. -/
noncomputable def tree35_20 : Cover.Tree Split :=
  .cert (certificate4362)

theorem tree35_20_ok : checkTree (spec 29 36) [] tree35_20 = true := by
  tree_decide

/-- The cell tree of the base pair 730, words [29, 37]. -/
noncomputable def tree35_21 : Cover.Tree Split :=
  .cert (certificate4363)

theorem tree35_21_ok : checkTree (spec 29 37) [] tree35_21 = true := by
  tree_decide

/-- The cell tree of the base pair 731, words [29, 38]. -/
noncomputable def tree35_22 : Cover.Tree Split :=
  .cert (certificate4364)

theorem tree35_22_ok : checkTree (spec 29 38) [] tree35_22 = true := by
  tree_decide

/-- The cell tree of the base pair 732, words [29, 39]. -/
noncomputable def tree35_23 : Cover.Tree Split :=
  .cert (certificate4365)

theorem tree35_23_ok : checkTree (spec 29 39) [] tree35_23 = true := by
  tree_decide

/-- The cell tree of the base pair 733, words [29, 41]. -/
noncomputable def tree35_24 : Cover.Tree Split :=
  .cert (certificate4366)

theorem tree35_24_ok : checkTree (spec 29 41) [] tree35_24 = true := by
  tree_decide

/-- The cell tree of the base pair 734, words [29, 42]. -/
noncomputable def tree35_25 : Cover.Tree Split :=
  .cert (certificate4367)

theorem tree35_25_ok : checkTree (spec 29 42) [] tree35_25 = true := by
  tree_decide

/-- The cell tree of the base pair 735, words [29, 43]. -/
noncomputable def tree35_26 : Cover.Tree Split :=
  .cert (certificate4368)

theorem tree35_26_ok : checkTree (spec 29 43) [] tree35_26 = true := by
  tree_decide

/-- The cell tree of the base pair 736, words [29, 45]. -/
noncomputable def tree35_27 : Cover.Tree Split :=
  .cert (certificate4369)

theorem tree35_27_ok : checkTree (spec 29 45) [] tree35_27 = true := by
  tree_decide

/-- The cell tree of the base pair 737, words [29, 46]. -/
noncomputable def tree35_28 : Cover.Tree Split :=
  .cert (certificate4370)

theorem tree35_28_ok : checkTree (spec 29 46) [] tree35_28 = true := by
  tree_decide

/-- The cell tree of the base pair 738, words [29, 47]. -/
noncomputable def tree35_29 : Cover.Tree Split :=
  .cert (certificate4371)

theorem tree35_29_ok : checkTree (spec 29 47) [] tree35_29 = true := by
  tree_decide

/-- The cell tree of the base pair 739, words [29, 48]. -/
noncomputable def tree35_30 : Cover.Tree Split :=
  .cert (certificate4372)

theorem tree35_30_ok : checkTree (spec 29 48) [] tree35_30 = true := by
  tree_decide

/-- The cell tree of the base pair 740, words [29, 50]. -/
noncomputable def tree35_31 : Cover.Tree Split :=
  .cert (certificate4373)

theorem tree35_31_ok : checkTree (spec 29 50) [] tree35_31 = true := by
  tree_decide

/-- The base pairs of chunk 35 with their trees. -/
noncomputable def chunk35 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((27, 48), tree35_0),
    ((27, 49), tree35_1),
    ((27, 50), tree35_2),
    ((27, 51), tree35_3),
    ((28, 29), tree35_4),
    ((28, 30), tree35_5),
    ((28, 33), tree35_6),
    ((28, 34), tree35_7),
    ((28, 37), tree35_8),
    ((28, 40), tree35_9),
    ((28, 41), tree35_10),
    ((28, 45), tree35_11),
    ((28, 46), tree35_12),
    ((28, 50), tree35_13),
    ((28, 51), tree35_14),
    ((29, 30), tree35_15),
    ((29, 31), tree35_16),
    ((29, 33), tree35_17),
    ((29, 34), tree35_18),
    ((29, 35), tree35_19),
    ((29, 36), tree35_20),
    ((29, 37), tree35_21),
    ((29, 38), tree35_22),
    ((29, 39), tree35_23),
    ((29, 41), tree35_24),
    ((29, 42), tree35_25),
    ((29, 43), tree35_26),
    ((29, 45), tree35_27),
    ((29, 46), tree35_28),
    ((29, 47), tree35_29),
    ((29, 48), tree35_30),
    ((29, 50), tree35_31)]

theorem chunk35_ok :
    chunk35.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, tree35_0_ok, tree35_1_ok, tree35_2_ok,
      tree35_3_ok, tree35_4_ok, tree35_5_ok, tree35_6_ok, tree35_7_ok, tree35_8_ok, tree35_9_ok,
      tree35_10_ok, tree35_11_ok, tree35_12_ok, tree35_13_ok, tree35_14_ok, tree35_15_ok,
      tree35_16_ok, tree35_17_ok, tree35_18_ok, tree35_19_ok, tree35_20_ok, tree35_21_ok,
      tree35_22_ok, tree35_23_ok, tree35_24_ok, tree35_25_ok, tree35_26_ok, tree35_27_ok,
      tree35_28_ok, tree35_29_ok, tree35_30_ok, tree35_31_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
