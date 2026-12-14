/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block20
public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 2

The cell trees of 19 base pairs (2446 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 30, words [1, 5]. -/
noncomputable def tree2_0 : Cover.Tree Split :=
  .cert (certificate3654)

theorem tree2_0_ok : checkTree (spec 1 5) [] tree2_0 = true := by
  tree_decide

/-- The cell tree of the base pair 31, words [1, 6]. -/
noncomputable def tree2_1 : Cover.Tree Split :=
  .cert (certificate3655)

theorem tree2_1_ok : checkTree (spec 1 6) [] tree2_1 = true := by
  tree_decide

/-- The cell tree of the base pair 32, words [1, 7]. -/
noncomputable def tree2_2 : Cover.Tree Split :=
  .cert (certificate3656)

theorem tree2_2_ok : checkTree (spec 1 7) [] tree2_2 = true := by
  tree_decide

/-- The cell tree of the base pair 33, words [1, 9]. -/
noncomputable def tree2_3 : Cover.Tree Split :=
  .cert (certificate3657)

theorem tree2_3_ok : checkTree (spec 1 9) [] tree2_3 = true := by
  tree_decide

/-- The cell tree of the base pair 34, words [1, 10]. -/
noncomputable def tree2_4 : Cover.Tree Split :=
  .cert (certificate3658)

theorem tree2_4_ok : checkTree (spec 1 10) [] tree2_4 = true := by
  tree_decide

/-- The cell tree of the base pair 35, words [1, 11]. -/
noncomputable def tree2_5 : Cover.Tree Split :=
  .cert (certificate3659)

theorem tree2_5_ok : checkTree (spec 1 11) [] tree2_5 = true := by
  tree_decide

/-- The cell tree of the base pair 36, words [1, 13]. -/
noncomputable def tree2_6 : Cover.Tree Split :=
  .cert (certificate3660)

theorem tree2_6_ok : checkTree (spec 1 13) [] tree2_6 = true := by
  tree_decide

/-- The cell tree of the base pair 37, words [1, 14]. -/
noncomputable def tree2_7 : Cover.Tree Split :=
  .cert (certificate3661)

theorem tree2_7_ok : checkTree (spec 1 14) [] tree2_7 = true := by
  tree_decide

/-- The cell tree of the base pair 38, words [1, 16]. -/
noncomputable def tree2_8 : Cover.Tree Split :=
  .cert (certificate3662)

theorem tree2_8_ok : checkTree (spec 1 16) [] tree2_8 = true := by
  tree_decide

/-- The cell tree of the base pair 39, words [1, 19]. -/
noncomputable def tree2_9 : Cover.Tree Split :=
  .cert (certificate3663)

theorem tree2_9_ok : checkTree (spec 1 19) [] tree2_9 = true := by
  tree_decide

/-- The cell tree of the base pair 40, words [1, 20]. -/
noncomputable def tree2_10 : Cover.Tree Split :=
  .cert (certificate3664)

theorem tree2_10_ok : checkTree (spec 1 20) [] tree2_10 = true := by
  tree_decide

/-- The cell tree of the base pair 41, words [1, 21]. -/
noncomputable def tree2_11 : Cover.Tree Split :=
  .cert (certificate3665)

theorem tree2_11_ok : checkTree (spec 1 21) [] tree2_11 = true := by
  tree_decide

/-- The cell tree of the base pair 42, words [1, 22]. -/
noncomputable def tree2_12 : Cover.Tree Split :=
  .cert (certificate3666)

theorem tree2_12_ok : checkTree (spec 1 22) [] tree2_12 = true := by
  tree_decide

/-- The cell tree of the base pair 43, words [1, 23]. -/
noncomputable def tree2_13 : Cover.Tree Split :=
  .cert (certificate3667)

theorem tree2_13_ok : checkTree (spec 1 23) [] tree2_13 = true := by
  tree_decide

/-- The cell tree of the base pair 44, words [1, 24]. -/
noncomputable def tree2_14 : Cover.Tree Split :=
  .cert (certificate3668)

theorem tree2_14_ok : checkTree (spec 1 24) [] tree2_14 = true := by
  tree_decide

/-- The cell tree of the base pair 45, words [1, 26]. -/
noncomputable def tree2_15 : Cover.Tree Split :=
  .cert (certificate3669)

theorem tree2_15_ok : checkTree (spec 1 26) [] tree2_15 = true := by
  tree_decide

/-- The cell tree of the base pair 46, words [1, 27]. -/
noncomputable def tree2_16 : Cover.Tree Split :=
  .cert (certificate3670)

theorem tree2_16_ok : checkTree (spec 1 27) [] tree2_16 = true := by
  tree_decide

/-- The cell tree of the base pair 47, words [1, 28]. -/
noncomputable def tree2_17 : Cover.Tree Split :=
  .cert (certificate3671)

theorem tree2_17_ok : checkTree (spec 1 28) [] tree2_17 = true := by
  tree_decide

/-- The cell tree of the base pair 48, words [1, 29]. -/
noncomputable def tree2_18 : Cover.Tree Split :=
  .cert (certificate3672)

theorem tree2_18_ok : checkTree (spec 1 29) [] tree2_18 = true := by
  tree_decide

/-- The base pairs of chunk 2 with their trees. -/
noncomputable def chunk2 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((1, 5), tree2_0),
    ((1, 6), tree2_1),
    ((1, 7), tree2_2),
    ((1, 9), tree2_3),
    ((1, 10), tree2_4),
    ((1, 11), tree2_5),
    ((1, 13), tree2_6),
    ((1, 14), tree2_7),
    ((1, 16), tree2_8),
    ((1, 19), tree2_9),
    ((1, 20), tree2_10),
    ((1, 21), tree2_11),
    ((1, 22), tree2_12),
    ((1, 23), tree2_13),
    ((1, 24), tree2_14),
    ((1, 26), tree2_15),
    ((1, 27), tree2_16),
    ((1, 28), tree2_17),
    ((1, 29), tree2_18)]

theorem chunk2_ok :
    chunk2.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk2, List.all_cons, List.all_nil, tree2_0_ok, tree2_1_ok, tree2_2_ok, tree2_3_ok,
      tree2_4_ok, tree2_5_ok, tree2_6_ok, tree2_7_ok, tree2_8_ok, tree2_9_ok, tree2_10_ok,
      tree2_11_ok, tree2_12_ok, tree2_13_ok, tree2_14_ok, tree2_15_ok, tree2_16_ok, tree2_17_ok,
      tree2_18_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
