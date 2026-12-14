/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 4

The cell trees of 24 base pairs (2485 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 64, words [2, 6]. -/
noncomputable def tree4_0 : Cover.Tree Split :=
  .cert (certificate3688)

theorem tree4_0_ok : checkTree (spec 2 6) [] tree4_0 = true := by
  tree_decide

/-- The cell tree of the base pair 65, words [2, 7]. -/
noncomputable def tree4_1 : Cover.Tree Split :=
  .cert (certificate3689)

theorem tree4_1_ok : checkTree (spec 2 7) [] tree4_1 = true := by
  tree_decide

/-- The cell tree of the base pair 66, words [2, 9]. -/
noncomputable def tree4_2 : Cover.Tree Split :=
  .cert (certificate3690)

theorem tree4_2_ok : checkTree (spec 2 9) [] tree4_2 = true := by
  tree_decide

/-- The cell tree of the base pair 67, words [2, 10]. -/
noncomputable def tree4_3 : Cover.Tree Split :=
  .cert (certificate3691)

theorem tree4_3_ok : checkTree (spec 2 10) [] tree4_3 = true := by
  tree_decide

/-- The cell tree of the base pair 68, words [2, 11]. -/
noncomputable def tree4_4 : Cover.Tree Split :=
  .cert (certificate3692)

theorem tree4_4_ok : checkTree (spec 2 11) [] tree4_4 = true := by
  tree_decide

/-- The cell tree of the base pair 69, words [2, 13]. -/
noncomputable def tree4_5 : Cover.Tree Split :=
  .cert (certificate3693)

theorem tree4_5_ok : checkTree (spec 2 13) [] tree4_5 = true := by
  tree_decide

/-- The cell tree of the base pair 70, words [2, 14]. -/
noncomputable def tree4_6 : Cover.Tree Split :=
  .cert (certificate3694)

theorem tree4_6_ok : checkTree (spec 2 14) [] tree4_6 = true := by
  tree_decide

/-- The cell tree of the base pair 71, words [2, 16]. -/
noncomputable def tree4_7 : Cover.Tree Split :=
  .cert (certificate3695)

theorem tree4_7_ok : checkTree (spec 2 16) [] tree4_7 = true := by
  tree_decide

/-- The cell tree of the base pair 72, words [2, 19]. -/
noncomputable def tree4_8 : Cover.Tree Split :=
  .cert (certificate3696)

theorem tree4_8_ok : checkTree (spec 2 19) [] tree4_8 = true := by
  tree_decide

/-- The cell tree of the base pair 73, words [2, 20]. -/
noncomputable def tree4_9 : Cover.Tree Split :=
  .cert (certificate3697)

theorem tree4_9_ok : checkTree (spec 2 20) [] tree4_9 = true := by
  tree_decide

/-- The cell tree of the base pair 74, words [2, 21]. -/
noncomputable def tree4_10 : Cover.Tree Split :=
  .cert (certificate3698)

theorem tree4_10_ok : checkTree (spec 2 21) [] tree4_10 = true := by
  tree_decide

/-- The cell tree of the base pair 75, words [2, 22]. -/
noncomputable def tree4_11 : Cover.Tree Split :=
  .cert (certificate3699)

theorem tree4_11_ok : checkTree (spec 2 22) [] tree4_11 = true := by
  tree_decide

/-- The cell tree of the base pair 76, words [2, 23]. -/
noncomputable def tree4_12 : Cover.Tree Split :=
  .cert (certificate3700)

theorem tree4_12_ok : checkTree (spec 2 23) [] tree4_12 = true := by
  tree_decide

/-- The cell tree of the base pair 77, words [2, 24]. -/
noncomputable def tree4_13 : Cover.Tree Split :=
  .cert (certificate3701)

theorem tree4_13_ok : checkTree (spec 2 24) [] tree4_13 = true := by
  tree_decide

/-- The cell tree of the base pair 78, words [2, 26]. -/
noncomputable def tree4_14 : Cover.Tree Split :=
  .cert (certificate3702)

theorem tree4_14_ok : checkTree (spec 2 26) [] tree4_14 = true := by
  tree_decide

/-- The cell tree of the base pair 79, words [2, 27]. -/
noncomputable def tree4_15 : Cover.Tree Split :=
  .cert (certificate3703)

theorem tree4_15_ok : checkTree (spec 2 27) [] tree4_15 = true := by
  tree_decide

/-- The cell tree of the base pair 80, words [2, 28]. -/
noncomputable def tree4_16 : Cover.Tree Split :=
  .cert (certificate3704)

theorem tree4_16_ok : checkTree (spec 2 28) [] tree4_16 = true := by
  tree_decide

/-- The cell tree of the base pair 81, words [2, 29]. -/
noncomputable def tree4_17 : Cover.Tree Split :=
  .cert (certificate3705)

theorem tree4_17_ok : checkTree (spec 2 29) [] tree4_17 = true := by
  tree_decide

/-- The cell tree of the base pair 82, words [2, 31]. -/
noncomputable def tree4_18 : Cover.Tree Split :=
  .cert (certificate3706)

theorem tree4_18_ok : checkTree (spec 2 31) [] tree4_18 = true := by
  tree_decide

/-- The cell tree of the base pair 83, words [2, 32]. -/
noncomputable def tree4_19 : Cover.Tree Split :=
  .cert (certificate3707)

theorem tree4_19_ok : checkTree (spec 2 32) [] tree4_19 = true := by
  tree_decide

/-- The cell tree of the base pair 84, words [2, 35]. -/
noncomputable def tree4_20 : Cover.Tree Split :=
  .cert (certificate3708)

theorem tree4_20_ok : checkTree (spec 2 35) [] tree4_20 = true := by
  tree_decide

/-- The cell tree of the base pair 85, words [2, 36]. -/
noncomputable def tree4_21 : Cover.Tree Split :=
  .cert (certificate3709)

theorem tree4_21_ok : checkTree (spec 2 36) [] tree4_21 = true := by
  tree_decide

/-- The cell tree of the base pair 86, words [2, 37]. -/
noncomputable def tree4_22 : Cover.Tree Split :=
  .cert (certificate3710)

theorem tree4_22_ok : checkTree (spec 2 37) [] tree4_22 = true := by
  tree_decide

/-- The cell tree of the base pair 87, words [2, 38]. -/
noncomputable def tree4_23 : Cover.Tree Split :=
  .cert (certificate3711)

theorem tree4_23_ok : checkTree (spec 2 38) [] tree4_23 = true := by
  tree_decide

/-- The base pairs of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((2, 6), tree4_0),
    ((2, 7), tree4_1),
    ((2, 9), tree4_2),
    ((2, 10), tree4_3),
    ((2, 11), tree4_4),
    ((2, 13), tree4_5),
    ((2, 14), tree4_6),
    ((2, 16), tree4_7),
    ((2, 19), tree4_8),
    ((2, 20), tree4_9),
    ((2, 21), tree4_10),
    ((2, 22), tree4_11),
    ((2, 23), tree4_12),
    ((2, 24), tree4_13),
    ((2, 26), tree4_14),
    ((2, 27), tree4_15),
    ((2, 28), tree4_16),
    ((2, 29), tree4_17),
    ((2, 31), tree4_18),
    ((2, 32), tree4_19),
    ((2, 35), tree4_20),
    ((2, 36), tree4_21),
    ((2, 37), tree4_22),
    ((2, 38), tree4_23)]

theorem chunk4_ok :
    chunk4.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk4, List.all_cons, List.all_nil, tree4_0_ok, tree4_1_ok, tree4_2_ok, tree4_3_ok,
      tree4_4_ok, tree4_5_ok, tree4_6_ok, tree4_7_ok, tree4_8_ok, tree4_9_ok, tree4_10_ok,
      tree4_11_ok, tree4_12_ok, tree4_13_ok, tree4_14_ok, tree4_15_ok, tree4_16_ok, tree4_17_ok,
      tree4_18_ok, tree4_19_ok, tree4_20_ok, tree4_21_ok, tree4_22_ok, tree4_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
