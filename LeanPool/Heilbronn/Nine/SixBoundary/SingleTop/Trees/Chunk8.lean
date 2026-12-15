/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block21
public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 8

The cell trees of 18 base pairs (2390 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 164, words [5, 14]. -/
noncomputable def coverTree275 : Cover.Tree Split :=
  .cert (certificate3788)

theorem tree8_0_ok : checkTree (spec 5 14) [] coverTree275 = true := by
  tree_decide

/-- The cell tree of the base pair 165, words [5, 15]. -/
noncomputable def coverTree276 : Cover.Tree Split :=
  .cert (certificate3789)

theorem tree8_1_ok : checkTree (spec 5 15) [] coverTree276 = true := by
  tree_decide

/-- The cell tree of the base pair 166, words [5, 16]. -/
noncomputable def coverTree277 : Cover.Tree Split :=
  .cert (certificate3790)

theorem tree8_2_ok : checkTree (spec 5 16) [] coverTree277 = true := by
  tree_decide

/-- The cell tree of the base pair 167, words [5, 17]. -/
noncomputable def coverTree278 : Cover.Tree Split :=
  .cert (certificate3791)

theorem tree8_3_ok : checkTree (spec 5 17) [] coverTree278 = true := by
  tree_decide

/-- The cell tree of the base pair 168, words [5, 18]. -/
noncomputable def coverTree279 : Cover.Tree Split :=
  .cert (certificate3792)

theorem tree8_4_ok : checkTree (spec 5 18) [] coverTree279 = true := by
  tree_decide

/-- The cell tree of the base pair 169, words [5, 23]. -/
noncomputable def coverTree280 : Cover.Tree Split :=
  .cert (certificate3793)

theorem tree8_5_ok : checkTree (spec 5 23) [] coverTree280 = true := by
  tree_decide

/-- The cell tree of the base pair 170, words [5, 24]. -/
noncomputable def coverTree281 : Cover.Tree Split :=
  .cert (certificate3794)

theorem tree8_6_ok : checkTree (spec 5 24) [] coverTree281 = true := by
  tree_decide

/-- The cell tree of the base pair 171, words [5, 25]. -/
noncomputable def coverTree282 : Cover.Tree Split :=
  .cert (certificate3795)

theorem tree8_7_ok : checkTree (spec 5 25) [] coverTree282 = true := by
  tree_decide

/-- The cell tree of the base pair 172, words [5, 28]. -/
noncomputable def coverTree283 : Cover.Tree Split :=
  .cert (certificate3796)

theorem tree8_8_ok : checkTree (spec 5 28) [] coverTree283 = true := by
  tree_decide

/-- The cell tree of the base pair 173, words [5, 29]. -/
noncomputable def coverTree284 : Cover.Tree Split :=
  .cert (certificate3797)

theorem tree8_9_ok : checkTree (spec 5 29) [] coverTree284 = true := by
  tree_decide

/-- The cell tree of the base pair 174, words [5, 30]. -/
noncomputable def coverTree285 : Cover.Tree Split :=
  .cert (certificate3798)

theorem tree8_10_ok : checkTree (spec 5 30) [] coverTree285 = true := by
  tree_decide

/-- The cell tree of the base pair 175, words [5, 31]. -/
noncomputable def coverTree286 : Cover.Tree Split :=
  .cert (certificate3799)

theorem tree8_11_ok : checkTree (spec 5 31) [] coverTree286 = true := by
  tree_decide

/-- The cell tree of the base pair 176, words [5, 32]. -/
noncomputable def coverTree287 : Cover.Tree Split :=
  .cert (certificate3800)

theorem tree8_12_ok : checkTree (spec 5 32) [] coverTree287 = true := by
  tree_decide

/-- The cell tree of the base pair 177, words [5, 33]. -/
noncomputable def coverTree288 : Cover.Tree Split :=
  .cert (certificate3801)

theorem tree8_13_ok : checkTree (spec 5 33) [] coverTree288 = true := by
  tree_decide

/-- The cell tree of the base pair 178, words [5, 34]. -/
noncomputable def coverTree289 : Cover.Tree Split :=
  .cert (certificate3802)

theorem tree8_14_ok : checkTree (spec 5 34) [] coverTree289 = true := by
  tree_decide

/-- The cell tree of the base pair 179, words [5, 38]. -/
noncomputable def coverTree290 : Cover.Tree Split :=
  .cert (certificate3803)

theorem tree8_15_ok : checkTree (spec 5 38) [] coverTree290 = true := by
  tree_decide

/-- The cell tree of the base pair 180, words [5, 39]. -/
noncomputable def coverTree291 : Cover.Tree Split :=
  .cert (certificate3804)

theorem tree8_16_ok : checkTree (spec 5 39) [] coverTree291 = true := by
  tree_decide

/-- The cell tree of the base pair 181, words [5, 40]. -/
noncomputable def coverTree292 : Cover.Tree Split :=
  .cert (certificate3805)

theorem tree8_17_ok : checkTree (spec 5 40) [] coverTree292 = true := by
  tree_decide

/-- The base pairs of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((5, 14), coverTree275),
    ((5, 15), coverTree276),
    ((5, 16), coverTree277),
    ((5, 17), coverTree278),
    ((5, 18), coverTree279),
    ((5, 23), coverTree280),
    ((5, 24), coverTree281),
    ((5, 25), coverTree282),
    ((5, 28), coverTree283),
    ((5, 29), coverTree284),
    ((5, 30), coverTree285),
    ((5, 31), coverTree286),
    ((5, 32), coverTree287),
    ((5, 33), coverTree288),
    ((5, 34), coverTree289),
    ((5, 38), coverTree290),
    ((5, 39), coverTree291),
    ((5, 40), coverTree292)]

theorem chunk8_ok :
    chunk8.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk8, List.all_cons, List.all_nil, tree8_0_ok, tree8_1_ok, tree8_2_ok, tree8_3_ok,
      tree8_4_ok, tree8_5_ok, tree8_6_ok, tree8_7_ok, tree8_8_ok, tree8_9_ok, tree8_10_ok,
      tree8_11_ok, tree8_12_ok, tree8_13_ok, tree8_14_ok, tree8_15_ok, tree8_16_ok, tree8_17_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
