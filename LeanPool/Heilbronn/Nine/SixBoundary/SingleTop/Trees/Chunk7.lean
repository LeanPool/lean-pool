/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree244 : Cover.Tree Split :=
  .cert (certificate3757)

theorem tree7_0_ok : checkTree (spec 4 10) [] coverTree244 = true := by
  tree_decide

/-- The cell tree of the base pair 134, words [4, 11]. -/
noncomputable def coverTree245 : Cover.Tree Split :=
  .cert (certificate3758)

theorem tree7_1_ok : checkTree (spec 4 11) [] coverTree245 = true := by
  tree_decide

/-- The cell tree of the base pair 135, words [4, 13]. -/
noncomputable def coverTree246 : Cover.Tree Split :=
  .cert (certificate3759)

theorem tree7_2_ok : checkTree (spec 4 13) [] coverTree246 = true := by
  tree_decide

/-- The cell tree of the base pair 136, words [4, 14]. -/
noncomputable def coverTree247 : Cover.Tree Split :=
  .cert (certificate3760)

theorem tree7_3_ok : checkTree (spec 4 14) [] coverTree247 = true := by
  tree_decide

/-- The cell tree of the base pair 137, words [4, 16]. -/
noncomputable def coverTree248 : Cover.Tree Split :=
  .cert (certificate3761)

theorem tree7_4_ok : checkTree (spec 4 16) [] coverTree248 = true := by
  tree_decide

/-- The cell tree of the base pair 138, words [4, 19]. -/
noncomputable def coverTree249 : Cover.Tree Split :=
  .cert (certificate3762)

theorem tree7_5_ok : checkTree (spec 4 19) [] coverTree249 = true := by
  tree_decide

/-- The cell tree of the base pair 139, words [4, 20]. -/
noncomputable def coverTree250 : Cover.Tree Split :=
  .cert (certificate3763)

theorem tree7_6_ok : checkTree (spec 4 20) [] coverTree250 = true := by
  tree_decide

/-- The cell tree of the base pair 140, words [4, 21]. -/
noncomputable def coverTree251 : Cover.Tree Split :=
  .cert (certificate3764)

theorem tree7_7_ok : checkTree (spec 4 21) [] coverTree251 = true := by
  tree_decide

/-- The cell tree of the base pair 141, words [4, 22]. -/
noncomputable def coverTree252 : Cover.Tree Split :=
  .cert (certificate3765)

theorem tree7_8_ok : checkTree (spec 4 22) [] coverTree252 = true := by
  tree_decide

/-- The cell tree of the base pair 142, words [4, 23]. -/
noncomputable def coverTree253 : Cover.Tree Split :=
  .cert (certificate3766)

theorem tree7_9_ok : checkTree (spec 4 23) [] coverTree253 = true := by
  tree_decide

/-- The cell tree of the base pair 143, words [4, 24]. -/
noncomputable def coverTree254 : Cover.Tree Split :=
  .cert (certificate3767)

theorem tree7_10_ok : checkTree (spec 4 24) [] coverTree254 = true := by
  tree_decide

/-- The cell tree of the base pair 144, words [4, 26]. -/
noncomputable def coverTree255 : Cover.Tree Split :=
  .cert (certificate3768)

theorem tree7_11_ok : checkTree (spec 4 26) [] coverTree255 = true := by
  tree_decide

/-- The cell tree of the base pair 145, words [4, 27]. -/
noncomputable def coverTree256 : Cover.Tree Split :=
  .cert (certificate3769)

theorem tree7_12_ok : checkTree (spec 4 27) [] coverTree256 = true := by
  tree_decide

/-- The cell tree of the base pair 146, words [4, 28]. -/
noncomputable def coverTree257 : Cover.Tree Split :=
  .cert (certificate3770)

theorem tree7_13_ok : checkTree (spec 4 28) [] coverTree257 = true := by
  tree_decide

/-- The cell tree of the base pair 147, words [4, 29]. -/
noncomputable def coverTree258 : Cover.Tree Split :=
  .cert (certificate3771)

theorem tree7_14_ok : checkTree (spec 4 29) [] coverTree258 = true := by
  tree_decide

/-- The cell tree of the base pair 148, words [4, 31]. -/
noncomputable def coverTree259 : Cover.Tree Split :=
  .cert (certificate3772)

theorem tree7_15_ok : checkTree (spec 4 31) [] coverTree259 = true := by
  tree_decide

/-- The cell tree of the base pair 149, words [4, 32]. -/
noncomputable def coverTree260 : Cover.Tree Split :=
  .cert (certificate3773)

theorem tree7_16_ok : checkTree (spec 4 32) [] coverTree260 = true := by
  tree_decide

/-- The cell tree of the base pair 150, words [4, 35]. -/
noncomputable def coverTree261 : Cover.Tree Split :=
  .cert (certificate3774)

theorem tree7_17_ok : checkTree (spec 4 35) [] coverTree261 = true := by
  tree_decide

/-- The cell tree of the base pair 151, words [4, 36]. -/
noncomputable def coverTree262 : Cover.Tree Split :=
  .cert (certificate3775)

theorem tree7_18_ok : checkTree (spec 4 36) [] coverTree262 = true := by
  tree_decide

/-- The cell tree of the base pair 152, words [4, 37]. -/
noncomputable def coverTree263 : Cover.Tree Split :=
  .cert (certificate3776)

theorem tree7_19_ok : checkTree (spec 4 37) [] coverTree263 = true := by
  tree_decide

/-- The cell tree of the base pair 153, words [4, 38]. -/
noncomputable def coverTree264 : Cover.Tree Split :=
  .cert (certificate3777)

theorem tree7_20_ok : checkTree (spec 4 38) [] coverTree264 = true := by
  tree_decide

/-- The cell tree of the base pair 154, words [4, 39]. -/
noncomputable def coverTree265 : Cover.Tree Split :=
  .cert (certificate3778)

theorem tree7_21_ok : checkTree (spec 4 39) [] coverTree265 = true := by
  tree_decide

/-- The cell tree of the base pair 155, words [4, 40]. -/
noncomputable def coverTree266 : Cover.Tree Split :=
  .cert (certificate3779)

theorem tree7_22_ok : checkTree (spec 4 40) [] coverTree266 = true := by
  tree_decide

/-- The cell tree of the base pair 156, words [4, 42]. -/
noncomputable def coverTree267 : Cover.Tree Split :=
  .cert (certificate3780)

theorem tree7_23_ok : checkTree (spec 4 42) [] coverTree267 = true := by
  tree_decide

/-- The cell tree of the base pair 157, words [4, 43]. -/
noncomputable def coverTree268 : Cover.Tree Split :=
  .cert (certificate3781)

theorem tree7_24_ok : checkTree (spec 4 43) [] coverTree268 = true := by
  tree_decide

/-- The cell tree of the base pair 158, words [4, 44]. -/
noncomputable def coverTree269 : Cover.Tree Split :=
  .cert (certificate3782)

theorem tree7_25_ok : checkTree (spec 4 44) [] coverTree269 = true := by
  tree_decide

/-- The cell tree of the base pair 159, words [4, 47]. -/
noncomputable def coverTree270 : Cover.Tree Split :=
  .cert (certificate3783)

theorem tree7_26_ok : checkTree (spec 4 47) [] coverTree270 = true := by
  tree_decide

/-- The cell tree of the base pair 160, words [4, 48]. -/
noncomputable def coverTree271 : Cover.Tree Split :=
  .cert (certificate3784)

theorem tree7_27_ok : checkTree (spec 4 48) [] coverTree271 = true := by
  tree_decide

/-- The cell tree of the base pair 161, words [4, 49]. -/
noncomputable def coverTree272 : Cover.Tree Split :=
  .cert (certificate3785)

theorem tree7_28_ok : checkTree (spec 4 49) [] coverTree272 = true := by
  tree_decide

/-- The cell tree of the base pair 162, words [5, 11]. -/
noncomputable def coverTree273 : Cover.Tree Split :=
  .cert (certificate3786)

theorem tree7_29_ok : checkTree (spec 5 11) [] coverTree273 = true := by
  tree_decide

/-- The cell tree of the base pair 163, words [5, 12]. -/
noncomputable def coverTree274 : Cover.Tree Split :=
  .cert (certificate3787)

theorem tree7_30_ok : checkTree (spec 5 12) [] coverTree274 = true := by
  tree_decide

/-- The base pairs of chunk 7 with their trees. -/
noncomputable def chunk7 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((4, 10), coverTree244),
    ((4, 11), coverTree245),
    ((4, 13), coverTree246),
    ((4, 14), coverTree247),
    ((4, 16), coverTree248),
    ((4, 19), coverTree249),
    ((4, 20), coverTree250),
    ((4, 21), coverTree251),
    ((4, 22), coverTree252),
    ((4, 23), coverTree253),
    ((4, 24), coverTree254),
    ((4, 26), coverTree255),
    ((4, 27), coverTree256),
    ((4, 28), coverTree257),
    ((4, 29), coverTree258),
    ((4, 31), coverTree259),
    ((4, 32), coverTree260),
    ((4, 35), coverTree261),
    ((4, 36), coverTree262),
    ((4, 37), coverTree263),
    ((4, 38), coverTree264),
    ((4, 39), coverTree265),
    ((4, 40), coverTree266),
    ((4, 42), coverTree267),
    ((4, 43), coverTree268),
    ((4, 44), coverTree269),
    ((4, 47), coverTree270),
    ((4, 48), coverTree271),
    ((4, 49), coverTree272),
    ((5, 11), coverTree273),
    ((5, 12), coverTree274)]

theorem chunk7_ok :
    chunk7.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk7, List.all_cons, List.all_nil, tree7_0_ok, tree7_1_ok, tree7_2_ok, tree7_3_ok,
      tree7_4_ok, tree7_5_ok, tree7_6_ok, tree7_7_ok, tree7_8_ok, tree7_9_ok, tree7_10_ok,
      tree7_11_ok, tree7_12_ok, tree7_13_ok, tree7_14_ok, tree7_15_ok, tree7_16_ok, tree7_17_ok,
      tree7_18_ok, tree7_19_ok, tree7_20_ok, tree7_21_ok, tree7_22_ok, tree7_23_ok, tree7_24_ok,
      tree7_25_ok, tree7_26_ok, tree7_27_ok, tree7_28_ok, tree7_29_ok, tree7_30_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
