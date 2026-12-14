/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block21

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 7

The cell trees of 31 base pairs (2473 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 133, words [4, 10]. -/
noncomputable def tree7_0 : Cover.Tree Split :=
  .cert (certificate3757)

theorem tree7_0_ok : checkTree (spec 4 10) [] tree7_0 = true := by
  tree_decide

/-- The cell tree of the base pair 134, words [4, 11]. -/
noncomputable def tree7_1 : Cover.Tree Split :=
  .cert (certificate3758)

theorem tree7_1_ok : checkTree (spec 4 11) [] tree7_1 = true := by
  tree_decide

/-- The cell tree of the base pair 135, words [4, 13]. -/
noncomputable def tree7_2 : Cover.Tree Split :=
  .cert (certificate3759)

theorem tree7_2_ok : checkTree (spec 4 13) [] tree7_2 = true := by
  tree_decide

/-- The cell tree of the base pair 136, words [4, 14]. -/
noncomputable def tree7_3 : Cover.Tree Split :=
  .cert (certificate3760)

theorem tree7_3_ok : checkTree (spec 4 14) [] tree7_3 = true := by
  tree_decide

/-- The cell tree of the base pair 137, words [4, 16]. -/
noncomputable def tree7_4 : Cover.Tree Split :=
  .cert (certificate3761)

theorem tree7_4_ok : checkTree (spec 4 16) [] tree7_4 = true := by
  tree_decide

/-- The cell tree of the base pair 138, words [4, 19]. -/
noncomputable def tree7_5 : Cover.Tree Split :=
  .cert (certificate3762)

theorem tree7_5_ok : checkTree (spec 4 19) [] tree7_5 = true := by
  tree_decide

/-- The cell tree of the base pair 139, words [4, 20]. -/
noncomputable def tree7_6 : Cover.Tree Split :=
  .cert (certificate3763)

theorem tree7_6_ok : checkTree (spec 4 20) [] tree7_6 = true := by
  tree_decide

/-- The cell tree of the base pair 140, words [4, 21]. -/
noncomputable def tree7_7 : Cover.Tree Split :=
  .cert (certificate3764)

theorem tree7_7_ok : checkTree (spec 4 21) [] tree7_7 = true := by
  tree_decide

/-- The cell tree of the base pair 141, words [4, 22]. -/
noncomputable def tree7_8 : Cover.Tree Split :=
  .cert (certificate3765)

theorem tree7_8_ok : checkTree (spec 4 22) [] tree7_8 = true := by
  tree_decide

/-- The cell tree of the base pair 142, words [4, 23]. -/
noncomputable def tree7_9 : Cover.Tree Split :=
  .cert (certificate3766)

theorem tree7_9_ok : checkTree (spec 4 23) [] tree7_9 = true := by
  tree_decide

/-- The cell tree of the base pair 143, words [4, 24]. -/
noncomputable def tree7_10 : Cover.Tree Split :=
  .cert (certificate3767)

theorem tree7_10_ok : checkTree (spec 4 24) [] tree7_10 = true := by
  tree_decide

/-- The cell tree of the base pair 144, words [4, 26]. -/
noncomputable def tree7_11 : Cover.Tree Split :=
  .cert (certificate3768)

theorem tree7_11_ok : checkTree (spec 4 26) [] tree7_11 = true := by
  tree_decide

/-- The cell tree of the base pair 145, words [4, 27]. -/
noncomputable def tree7_12 : Cover.Tree Split :=
  .cert (certificate3769)

theorem tree7_12_ok : checkTree (spec 4 27) [] tree7_12 = true := by
  tree_decide

/-- The cell tree of the base pair 146, words [4, 28]. -/
noncomputable def tree7_13 : Cover.Tree Split :=
  .cert (certificate3770)

theorem tree7_13_ok : checkTree (spec 4 28) [] tree7_13 = true := by
  tree_decide

/-- The cell tree of the base pair 147, words [4, 29]. -/
noncomputable def tree7_14 : Cover.Tree Split :=
  .cert (certificate3771)

theorem tree7_14_ok : checkTree (spec 4 29) [] tree7_14 = true := by
  tree_decide

/-- The cell tree of the base pair 148, words [4, 31]. -/
noncomputable def tree7_15 : Cover.Tree Split :=
  .cert (certificate3772)

theorem tree7_15_ok : checkTree (spec 4 31) [] tree7_15 = true := by
  tree_decide

/-- The cell tree of the base pair 149, words [4, 32]. -/
noncomputable def tree7_16 : Cover.Tree Split :=
  .cert (certificate3773)

theorem tree7_16_ok : checkTree (spec 4 32) [] tree7_16 = true := by
  tree_decide

/-- The cell tree of the base pair 150, words [4, 35]. -/
noncomputable def tree7_17 : Cover.Tree Split :=
  .cert (certificate3774)

theorem tree7_17_ok : checkTree (spec 4 35) [] tree7_17 = true := by
  tree_decide

/-- The cell tree of the base pair 151, words [4, 36]. -/
noncomputable def tree7_18 : Cover.Tree Split :=
  .cert (certificate3775)

theorem tree7_18_ok : checkTree (spec 4 36) [] tree7_18 = true := by
  tree_decide

/-- The cell tree of the base pair 152, words [4, 37]. -/
noncomputable def tree7_19 : Cover.Tree Split :=
  .cert (certificate3776)

theorem tree7_19_ok : checkTree (spec 4 37) [] tree7_19 = true := by
  tree_decide

/-- The cell tree of the base pair 153, words [4, 38]. -/
noncomputable def tree7_20 : Cover.Tree Split :=
  .cert (certificate3777)

theorem tree7_20_ok : checkTree (spec 4 38) [] tree7_20 = true := by
  tree_decide

/-- The cell tree of the base pair 154, words [4, 39]. -/
noncomputable def tree7_21 : Cover.Tree Split :=
  .cert (certificate3778)

theorem tree7_21_ok : checkTree (spec 4 39) [] tree7_21 = true := by
  tree_decide

/-- The cell tree of the base pair 155, words [4, 40]. -/
noncomputable def tree7_22 : Cover.Tree Split :=
  .cert (certificate3779)

theorem tree7_22_ok : checkTree (spec 4 40) [] tree7_22 = true := by
  tree_decide

/-- The cell tree of the base pair 156, words [4, 42]. -/
noncomputable def tree7_23 : Cover.Tree Split :=
  .cert (certificate3780)

theorem tree7_23_ok : checkTree (spec 4 42) [] tree7_23 = true := by
  tree_decide

/-- The cell tree of the base pair 157, words [4, 43]. -/
noncomputable def tree7_24 : Cover.Tree Split :=
  .cert (certificate3781)

theorem tree7_24_ok : checkTree (spec 4 43) [] tree7_24 = true := by
  tree_decide

/-- The cell tree of the base pair 158, words [4, 44]. -/
noncomputable def tree7_25 : Cover.Tree Split :=
  .cert (certificate3782)

theorem tree7_25_ok : checkTree (spec 4 44) [] tree7_25 = true := by
  tree_decide

/-- The cell tree of the base pair 159, words [4, 47]. -/
noncomputable def tree7_26 : Cover.Tree Split :=
  .cert (certificate3783)

theorem tree7_26_ok : checkTree (spec 4 47) [] tree7_26 = true := by
  tree_decide

/-- The cell tree of the base pair 160, words [4, 48]. -/
noncomputable def tree7_27 : Cover.Tree Split :=
  .cert (certificate3784)

theorem tree7_27_ok : checkTree (spec 4 48) [] tree7_27 = true := by
  tree_decide

/-- The cell tree of the base pair 161, words [4, 49]. -/
noncomputable def tree7_28 : Cover.Tree Split :=
  .cert (certificate3785)

theorem tree7_28_ok : checkTree (spec 4 49) [] tree7_28 = true := by
  tree_decide

/-- The cell tree of the base pair 162, words [5, 11]. -/
noncomputable def tree7_29 : Cover.Tree Split :=
  .cert (certificate3786)

theorem tree7_29_ok : checkTree (spec 5 11) [] tree7_29 = true := by
  tree_decide

/-- The cell tree of the base pair 163, words [5, 12]. -/
noncomputable def tree7_30 : Cover.Tree Split :=
  .cert (certificate3787)

theorem tree7_30_ok : checkTree (spec 5 12) [] tree7_30 = true := by
  tree_decide

/-- The base pairs of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((4, 10), tree7_0),
    ((4, 11), tree7_1),
    ((4, 13), tree7_2),
    ((4, 14), tree7_3),
    ((4, 16), tree7_4),
    ((4, 19), tree7_5),
    ((4, 20), tree7_6),
    ((4, 21), tree7_7),
    ((4, 22), tree7_8),
    ((4, 23), tree7_9),
    ((4, 24), tree7_10),
    ((4, 26), tree7_11),
    ((4, 27), tree7_12),
    ((4, 28), tree7_13),
    ((4, 29), tree7_14),
    ((4, 31), tree7_15),
    ((4, 32), tree7_16),
    ((4, 35), tree7_17),
    ((4, 36), tree7_18),
    ((4, 37), tree7_19),
    ((4, 38), tree7_20),
    ((4, 39), tree7_21),
    ((4, 40), tree7_22),
    ((4, 42), tree7_23),
    ((4, 43), tree7_24),
    ((4, 44), tree7_25),
    ((4, 47), tree7_26),
    ((4, 48), tree7_27),
    ((4, 49), tree7_28),
    ((5, 11), tree7_29),
    ((5, 12), tree7_30)]

theorem chunk7_ok :
    chunk7.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk7, List.all_cons, List.all_nil, tree7_0_ok, tree7_1_ok, tree7_2_ok, tree7_3_ok,
      tree7_4_ok, tree7_5_ok, tree7_6_ok, tree7_7_ok, tree7_8_ok, tree7_9_ok, tree7_10_ok,
      tree7_11_ok, tree7_12_ok, tree7_13_ok, tree7_14_ok, tree7_15_ok, tree7_16_ok, tree7_17_ok,
      tree7_18_ok, tree7_19_ok, tree7_20_ok, tree7_21_ok, tree7_22_ok, tree7_23_ok, tree7_24_ok,
      tree7_25_ok, tree7_26_ok, tree7_27_ok, tree7_28_ok, tree7_29_ok, tree7_30_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
