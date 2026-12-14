/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 5

The cell trees of 18 base pairs (2336 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 88, words [2, 39]. -/
noncomputable def tree5_0 : Cover.Tree Split :=
  .cert (certificate3712)

theorem tree5_0_ok : checkTree (spec 2 39) [] tree5_0 = true := by
  tree_decide

/-- The cell tree of the base pair 89, words [2, 40]. -/
noncomputable def tree5_1 : Cover.Tree Split :=
  .cert (certificate3713)

theorem tree5_1_ok : checkTree (spec 2 40) [] tree5_1 = true := by
  tree_decide

/-- The cell tree of the base pair 90, words [2, 42]. -/
noncomputable def tree5_2 : Cover.Tree Split :=
  .cert (certificate3714)

theorem tree5_2_ok : checkTree (spec 2 42) [] tree5_2 = true := by
  tree_decide

/-- The cell tree of the base pair 91, words [2, 43]. -/
noncomputable def tree5_3 : Cover.Tree Split :=
  .cert (certificate3715)

theorem tree5_3_ok : checkTree (spec 2 43) [] tree5_3 = true := by
  tree_decide

/-- The cell tree of the base pair 92, words [2, 44]. -/
noncomputable def tree5_4 : Cover.Tree Split :=
  .cert (certificate3716)

theorem tree5_4_ok : checkTree (spec 2 44) [] tree5_4 = true := by
  tree_decide

/-- The cell tree of the base pair 93, words [2, 47]. -/
noncomputable def tree5_5 : Cover.Tree Split :=
  .cert (certificate3717)

theorem tree5_5_ok : checkTree (spec 2 47) [] tree5_5 = true := by
  tree_decide

/-- The cell tree of the base pair 94, words [2, 48]. -/
noncomputable def tree5_6 : Cover.Tree Split :=
  .cert (certificate3718)

theorem tree5_6_ok : checkTree (spec 2 48) [] tree5_6 = true := by
  tree_decide

/-- The cell tree of the base pair 95, words [2, 49]. -/
noncomputable def tree5_7 : Cover.Tree Split :=
  .cert (certificate3719)

theorem tree5_7_ok : checkTree (spec 2 49) [] tree5_7 = true := by
  tree_decide

/-- The cell tree of the base pair 96, words [3, 5]. -/
noncomputable def tree5_8 : Cover.Tree Split :=
  .cert (certificate3720)

theorem tree5_8_ok : checkTree (spec 3 5) [] tree5_8 = true := by
  tree_decide

/-- The cell tree of the base pair 97, words [3, 6]. -/
noncomputable def tree5_9 : Cover.Tree Split :=
  .cert (certificate3721)

theorem tree5_9_ok : checkTree (spec 3 6) [] tree5_9 = true := by
  tree_decide

/-- The cell tree of the base pair 98, words [3, 7]. -/
noncomputable def tree5_10 : Cover.Tree Split :=
  .cert (certificate3722)

theorem tree5_10_ok : checkTree (spec 3 7) [] tree5_10 = true := by
  tree_decide

/-- The cell tree of the base pair 99, words [3, 9]. -/
noncomputable def tree5_11 : Cover.Tree Split :=
  .cert (certificate3723)

theorem tree5_11_ok : checkTree (spec 3 9) [] tree5_11 = true := by
  tree_decide

/-- The cell tree of the base pair 100, words [3, 10]. -/
noncomputable def tree5_12 : Cover.Tree Split :=
  .cert (certificate3724)

theorem tree5_12_ok : checkTree (spec 3 10) [] tree5_12 = true := by
  tree_decide

/-- The cell tree of the base pair 101, words [3, 11]. -/
noncomputable def tree5_13 : Cover.Tree Split :=
  .cert (certificate3725)

theorem tree5_13_ok : checkTree (spec 3 11) [] tree5_13 = true := by
  tree_decide

/-- The cell tree of the base pair 102, words [3, 13]. -/
noncomputable def tree5_14 : Cover.Tree Split :=
  .cert (certificate3726)

theorem tree5_14_ok : checkTree (spec 3 13) [] tree5_14 = true := by
  tree_decide

/-- The cell tree of the base pair 103, words [3, 14]. -/
noncomputable def tree5_15 : Cover.Tree Split :=
  .cert (certificate3727)

theorem tree5_15_ok : checkTree (spec 3 14) [] tree5_15 = true := by
  tree_decide

/-- The cell tree of the base pair 104, words [3, 16]. -/
noncomputable def tree5_16 : Cover.Tree Split :=
  .cert (certificate3728)

theorem tree5_16_ok : checkTree (spec 3 16) [] tree5_16 = true := by
  tree_decide

/-- The cell tree of the base pair 105, words [3, 19]. -/
noncomputable def tree5_17 : Cover.Tree Split :=
  .cert (certificate3729)

theorem tree5_17_ok : checkTree (spec 3 19) [] tree5_17 = true := by
  tree_decide

/-- The base pairs of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((2, 39), tree5_0),
    ((2, 40), tree5_1),
    ((2, 42), tree5_2),
    ((2, 43), tree5_3),
    ((2, 44), tree5_4),
    ((2, 47), tree5_5),
    ((2, 48), tree5_6),
    ((2, 49), tree5_7),
    ((3, 5), tree5_8),
    ((3, 6), tree5_9),
    ((3, 7), tree5_10),
    ((3, 9), tree5_11),
    ((3, 10), tree5_12),
    ((3, 11), tree5_13),
    ((3, 13), tree5_14),
    ((3, 14), tree5_15),
    ((3, 16), tree5_16),
    ((3, 19), tree5_17)]

theorem chunk5_ok :
    chunk5.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk5, List.all_cons, List.all_nil, tree5_0_ok, tree5_1_ok, tree5_2_ok, tree5_3_ok,
      tree5_4_ok, tree5_5_ok, tree5_6_ok, tree5_7_ok, tree5_8_ok, tree5_9_ok, tree5_10_ok,
      tree5_11_ok, tree5_12_ok, tree5_13_ok, tree5_14_ok, tree5_15_ok, tree5_16_ok, tree5_17_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
