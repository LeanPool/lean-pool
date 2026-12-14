/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block23
public import LeanPool.Heilbronn.Nine.CertificateData.Block24

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 21

The cell trees of 17 base pairs (2404 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 383, words [12, 29]. -/
noncomputable def coverTree595 : Cover.Tree Split :=
  .cert (certificate4016)

theorem tree21_0_ok : checkTree (spec 12 29) [] coverTree595 = true := by
  tree_decide

/-- The cell tree of the base pair 384, words [12, 31]. -/
noncomputable def coverTree596 : Cover.Tree Split :=
  .cert (certificate4017)

theorem tree21_1_ok : checkTree (spec 12 31) [] coverTree596 = true := by
  tree_decide

/-- The cell tree of the base pair 385, words [12, 32]. -/
noncomputable def coverTree597 : Cover.Tree Split :=
  .cert (certificate4018)

theorem tree21_2_ok : checkTree (spec 12 32) [] coverTree597 = true := by
  tree_decide

/-- The cell tree of the base pair 386, words [12, 35]. -/
noncomputable def coverTree598 : Cover.Tree Split :=
  .cert (certificate4019)

theorem tree21_3_ok : checkTree (spec 12 35) [] coverTree598 = true := by
  tree_decide

/-- The cell tree of the base pair 387, words [12, 36]. -/
noncomputable def coverTree599 : Cover.Tree Split :=
  .cert (certificate4020)

theorem tree21_4_ok : checkTree (spec 12 36) [] coverTree599 = true := by
  tree_decide

/-- The cell tree of the base pair 388, words [12, 37]. -/
noncomputable def coverTree600 : Cover.Tree Split :=
  .cert (certificate4021)

theorem tree21_5_ok : checkTree (spec 12 37) [] coverTree600 = true := by
  tree_decide

/-- The cell tree of the base pair 389, words [12, 38]. -/
noncomputable def coverTree601 : Cover.Tree Split :=
  .cert (certificate4022)

theorem tree21_6_ok : checkTree (spec 12 38) [] coverTree601 = true := by
  tree_decide

/-- The cell tree of the base pair 390, words [12, 39]. -/
noncomputable def coverTree602 : Cover.Tree Split :=
  .cert (certificate4023)

theorem tree21_7_ok : checkTree (spec 12 39) [] coverTree602 = true := by
  tree_decide

/-- The cell tree of the base pair 391, words [12, 40]. -/
noncomputable def coverTree603 : Cover.Tree Split :=
  .cert (certificate4024)

theorem tree21_8_ok : checkTree (spec 12 40) [] coverTree603 = true := by
  tree_decide

/-- The cell tree of the base pair 392, words [12, 42]. -/
noncomputable def coverTree604 : Cover.Tree Split :=
  .cert (certificate4025)

theorem tree21_9_ok : checkTree (spec 12 42) [] coverTree604 = true := by
  tree_decide

/-- The cell tree of the base pair 393, words [12, 43]. -/
noncomputable def coverTree605 : Cover.Tree Split :=
  .cert (certificate4026)

theorem tree21_10_ok : checkTree (spec 12 43) [] coverTree605 = true := by
  tree_decide

/-- The cell tree of the base pair 394, words [12, 44]. -/
noncomputable def coverTree606 : Cover.Tree Split :=
  .cert (certificate4027)

theorem tree21_11_ok : checkTree (spec 12 44) [] coverTree606 = true := by
  tree_decide

/-- The cell tree of the base pair 395, words [12, 47]. -/
noncomputable def coverTree607 : Cover.Tree Split :=
  .cert (certificate4028)

theorem tree21_12_ok : checkTree (spec 12 47) [] coverTree607 = true := by
  tree_decide

/-- The cell tree of the base pair 396, words [12, 48]. -/
noncomputable def coverTree608 : Cover.Tree Split :=
  .cert (certificate4029)

theorem tree21_13_ok : checkTree (spec 12 48) [] coverTree608 = true := by
  tree_decide

/-- The cell tree of the base pair 397, words [12, 49]. -/
noncomputable def coverTree609 : Cover.Tree Split :=
  .cert (certificate4030)

theorem tree21_14_ok : checkTree (spec 12 49) [] coverTree609 = true := by
  tree_decide

/-- The cell tree of the base pair 398, words [13, 14]. -/
noncomputable def coverTree610 : Cover.Tree Split :=
  .cert (certificate4031)

theorem tree21_15_ok : checkTree (spec 13 14) [] coverTree610 = true := by
  tree_decide

/-- The cell tree of the base pair 399, words [13, 15]. -/
noncomputable def coverTree611 : Cover.Tree Split :=
  .cert (certificate4032)

theorem tree21_16_ok : checkTree (spec 13 15) [] coverTree611 = true := by
  tree_decide

/-- The base pairs of chunk 21 with their trees. -/
noncomputable def chunk21 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((12, 29), coverTree595),
    ((12, 31), coverTree596),
    ((12, 32), coverTree597),
    ((12, 35), coverTree598),
    ((12, 36), coverTree599),
    ((12, 37), coverTree600),
    ((12, 38), coverTree601),
    ((12, 39), coverTree602),
    ((12, 40), coverTree603),
    ((12, 42), coverTree604),
    ((12, 43), coverTree605),
    ((12, 44), coverTree606),
    ((12, 47), coverTree607),
    ((12, 48), coverTree608),
    ((12, 49), coverTree609),
    ((13, 14), coverTree610),
    ((13, 15), coverTree611)]

theorem chunk21_ok :
    chunk21.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk21, List.all_cons, List.all_nil, tree21_0_ok, tree21_1_ok, tree21_2_ok,
      tree21_3_ok, tree21_4_ok, tree21_5_ok, tree21_6_ok, tree21_7_ok, tree21_8_ok, tree21_9_ok,
      tree21_10_ok, tree21_11_ok, tree21_12_ok, tree21_13_ok, tree21_14_ok, tree21_15_ok,
      tree21_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
