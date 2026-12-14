/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 16

The cell trees of 22 base pairs (2480 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 275, words [8, 42]. -/
noncomputable def tree16_0 : Cover.Tree Split :=
  .cert (certificate3908)

theorem tree16_0_ok : checkTree (spec 8 42) [] tree16_0 = true := by
  tree_decide

/-- The cell tree of the base pair 276, words [8, 43]. -/
noncomputable def tree16_1 : Cover.Tree Split :=
  .cert (certificate3909)

theorem tree16_1_ok : checkTree (spec 8 43) [] tree16_1 = true := by
  tree_decide

/-- The cell tree of the base pair 277, words [8, 44]. -/
noncomputable def tree16_2 : Cover.Tree Split :=
  .cert (certificate3910)

theorem tree16_2_ok : checkTree (spec 8 44) [] tree16_2 = true := by
  tree_decide

/-- The cell tree of the base pair 278, words [8, 47]. -/
noncomputable def tree16_3 : Cover.Tree Split :=
  .cert (certificate3911)

theorem tree16_3_ok : checkTree (spec 8 47) [] tree16_3 = true := by
  tree_decide

/-- The cell tree of the base pair 279, words [8, 48]. -/
noncomputable def tree16_4 : Cover.Tree Split :=
  .cert (certificate3912)

theorem tree16_4_ok : checkTree (spec 8 48) [] tree16_4 = true := by
  tree_decide

/-- The cell tree of the base pair 280, words [8, 49]. -/
noncomputable def tree16_5 : Cover.Tree Split :=
  .cert (certificate3913)

theorem tree16_5_ok : checkTree (spec 8 49) [] tree16_5 = true := by
  tree_decide

/-- The cell tree of the base pair 281, words [9, 11]. -/
noncomputable def tree16_6 : Cover.Tree Split :=
  .cert (certificate3914)

theorem tree16_6_ok : checkTree (spec 9 11) [] tree16_6 = true := by
  tree_decide

/-- The cell tree of the base pair 282, words [9, 12]. -/
noncomputable def tree16_7 : Cover.Tree Split :=
  .cert (certificate3915)

theorem tree16_7_ok : checkTree (spec 9 12) [] tree16_7 = true := by
  tree_decide

/-- The cell tree of the base pair 283, words [9, 14]. -/
noncomputable def tree16_8 : Cover.Tree Split :=
  .cert (certificate3916)

theorem tree16_8_ok : checkTree (spec 9 14) [] tree16_8 = true := by
  tree_decide

/-- The cell tree of the base pair 284, words [9, 15]. -/
noncomputable def tree16_9 : Cover.Tree Split :=
  .cert (certificate3917)

theorem tree16_9_ok : checkTree (spec 9 15) [] tree16_9 = true := by
  tree_decide

/-- The cell tree of the base pair 285, words [9, 16]. -/
noncomputable def tree16_10 : Cover.Tree Split :=
  .cert (certificate3918)

theorem tree16_10_ok : checkTree (spec 9 16) [] tree16_10 = true := by
  tree_decide

/-- The cell tree of the base pair 286, words [9, 17]. -/
noncomputable def tree16_11 : Cover.Tree Split :=
  .cert (certificate3919)

theorem tree16_11_ok : checkTree (spec 9 17) [] tree16_11 = true := by
  tree_decide

/-- The cell tree of the base pair 287, words [9, 18]. -/
noncomputable def tree16_12 : Cover.Tree Split :=
  .cert (certificate3920)

theorem tree16_12_ok : checkTree (spec 9 18) [] tree16_12 = true := by
  tree_decide

/-- The cell tree of the base pair 288, words [9, 23]. -/
noncomputable def tree16_13 : Cover.Tree Split :=
  .cert (certificate3921)

theorem tree16_13_ok : checkTree (spec 9 23) [] tree16_13 = true := by
  tree_decide

/-- The cell tree of the base pair 289, words [9, 24]. -/
noncomputable def tree16_14 : Cover.Tree Split :=
  .cert (certificate3922)

theorem tree16_14_ok : checkTree (spec 9 24) [] tree16_14 = true := by
  tree_decide

/-- The cell tree of the base pair 290, words [9, 25]. -/
noncomputable def tree16_15 : Cover.Tree Split :=
  .cert (certificate3923)

theorem tree16_15_ok : checkTree (spec 9 25) [] tree16_15 = true := by
  tree_decide

/-- The cell tree of the base pair 291, words [9, 28]. -/
noncomputable def tree16_16 : Cover.Tree Split :=
  .cert (certificate3924)

theorem tree16_16_ok : checkTree (spec 9 28) [] tree16_16 = true := by
  tree_decide

/-- The cell tree of the base pair 292, words [9, 29]. -/
noncomputable def tree16_17 : Cover.Tree Split :=
  .cert (certificate3925)

theorem tree16_17_ok : checkTree (spec 9 29) [] tree16_17 = true := by
  tree_decide

/-- The cell tree of the base pair 293, words [9, 30]. -/
noncomputable def tree16_18 : Cover.Tree Split :=
  .cert (certificate3926)

theorem tree16_18_ok : checkTree (spec 9 30) [] tree16_18 = true := by
  tree_decide

/-- The cell tree of the base pair 294, words [9, 31]. -/
noncomputable def tree16_19 : Cover.Tree Split :=
  .cert (certificate3927)

theorem tree16_19_ok : checkTree (spec 9 31) [] tree16_19 = true := by
  tree_decide

/-- The cell tree of the base pair 295, words [9, 32]. -/
noncomputable def tree16_20 : Cover.Tree Split :=
  .cert (certificate3928)

theorem tree16_20_ok : checkTree (spec 9 32) [] tree16_20 = true := by
  tree_decide

/-- The cell tree of the base pair 296, words [9, 33]. -/
noncomputable def tree16_21 : Cover.Tree Split :=
  .cert (certificate3929)

theorem tree16_21_ok : checkTree (spec 9 33) [] tree16_21 = true := by
  tree_decide

/-- The base pairs of chunk 16 with their trees. -/
noncomputable def chunk16 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((8, 42), tree16_0),
    ((8, 43), tree16_1),
    ((8, 44), tree16_2),
    ((8, 47), tree16_3),
    ((8, 48), tree16_4),
    ((8, 49), tree16_5),
    ((9, 11), tree16_6),
    ((9, 12), tree16_7),
    ((9, 14), tree16_8),
    ((9, 15), tree16_9),
    ((9, 16), tree16_10),
    ((9, 17), tree16_11),
    ((9, 18), tree16_12),
    ((9, 23), tree16_13),
    ((9, 24), tree16_14),
    ((9, 25), tree16_15),
    ((9, 28), tree16_16),
    ((9, 29), tree16_17),
    ((9, 30), tree16_18),
    ((9, 31), tree16_19),
    ((9, 32), tree16_20),
    ((9, 33), tree16_21)]

theorem chunk16_ok :
    chunk16.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, tree16_0_ok, tree16_1_ok, tree16_2_ok,
      tree16_3_ok, tree16_4_ok, tree16_5_ok, tree16_6_ok, tree16_7_ok, tree16_8_ok, tree16_9_ok,
      tree16_10_ok, tree16_11_ok, tree16_12_ok, tree16_13_ok, tree16_14_ok, tree16_15_ok,
      tree16_16_ok, tree16_17_ok, tree16_18_ok, tree16_19_ok, tree16_20_ok, tree16_21_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
