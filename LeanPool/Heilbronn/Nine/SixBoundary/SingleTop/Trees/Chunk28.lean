/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block25

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 28

The cell trees of 20 base pairs (2496 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 555, words [19, 41]. -/
noncomputable def coverTree767 : Cover.Tree Split :=
  .cert (certificate4188)

theorem tree28_0_ok : checkTree (spec 19 41) [] coverTree767 = true := by
  tree_decide

/-- The cell tree of the base pair 556, words [19, 44]. -/
noncomputable def coverTree768 : Cover.Tree Split :=
  .cert (certificate4189)

theorem tree28_1_ok : checkTree (spec 19 44) [] coverTree768 = true := by
  tree_decide

/-- The cell tree of the base pair 557, words [19, 45]. -/
noncomputable def coverTree769 : Cover.Tree Split :=
  .cert (certificate4190)

theorem tree28_2_ok : checkTree (spec 19 45) [] coverTree769 = true := by
  tree_decide

/-- The cell tree of the base pair 558, words [19, 46]. -/
noncomputable def coverTree770 : Cover.Tree Split :=
  .cert (certificate4191)

theorem tree28_3_ok : checkTree (spec 19 46) [] coverTree770 = true := by
  tree_decide

/-- The cell tree of the base pair 559, words [19, 49]. -/
noncomputable def coverTree771 : Cover.Tree Split :=
  .cert (certificate4192)

theorem tree28_4_ok : checkTree (spec 19 49) [] coverTree771 = true := by
  tree_decide

/-- The cell tree of the base pair 560, words [19, 50]. -/
noncomputable def coverTree772 : Cover.Tree Split :=
  .cert (certificate4193)

theorem tree28_5_ok : checkTree (spec 19 50) [] coverTree772 = true := by
  tree_decide

/-- The cell tree of the base pair 561, words [19, 51]. -/
noncomputable def coverTree773 : Cover.Tree Split :=
  .cert (certificate4194)

theorem tree28_6_ok : checkTree (spec 19 51) [] coverTree773 = true := by
  tree_decide

/-- The cell tree of the base pair 562, words [20, 23]. -/
noncomputable def coverTree774 : Cover.Tree Split :=
  .cert (certificate4195)

theorem tree28_7_ok : checkTree (spec 20 23) [] coverTree774 = true := by
  tree_decide

/-- The cell tree of the base pair 563, words [20, 24]. -/
noncomputable def coverTree775 : Cover.Tree Split :=
  .cert (certificate4196)

theorem tree28_8_ok : checkTree (spec 20 24) [] coverTree775 = true := by
  tree_decide

/-- The cell tree of the base pair 564, words [20, 25]. -/
noncomputable def coverTree776 : Cover.Tree Split :=
  .cert (certificate4197)

theorem tree28_9_ok : checkTree (spec 20 25) [] coverTree776 = true := by
  tree_decide

/-- The cell tree of the base pair 565, words [20, 28]. -/
noncomputable def coverTree777 : Cover.Tree Split :=
  .cert (certificate4198)

theorem tree28_10_ok : checkTree (spec 20 28) [] coverTree777 = true := by
  tree_decide

/-- The cell tree of the base pair 566, words [20, 29]. -/
noncomputable def coverTree778 : Cover.Tree Split :=
  .cert (certificate4199)

theorem tree28_11_ok : checkTree (spec 20 29) [] coverTree778 = true := by
  tree_decide

/-- The cell tree of the base pair 567, words [20, 30]. -/
noncomputable def coverTree779 : Cover.Tree Split :=
  .cert (certificate4200)

theorem tree28_12_ok : checkTree (spec 20 30) [] coverTree779 = true := by
  tree_decide

/-- The cell tree of the base pair 568, words [20, 31]. -/
noncomputable def coverTree780 : Cover.Tree Split :=
  .cert (certificate4201)

theorem tree28_13_ok : checkTree (spec 20 31) [] coverTree780 = true := by
  tree_decide

/-- The cell tree of the base pair 569, words [20, 32]. -/
noncomputable def coverTree781 : Cover.Tree Split :=
  .cert (certificate4202)

theorem tree28_14_ok : checkTree (spec 20 32) [] coverTree781 = true := by
  tree_decide

/-- The cell tree of the base pair 570, words [20, 33]. -/
noncomputable def coverTree782 : Cover.Tree Split :=
  .cert (certificate4203)

theorem tree28_15_ok : checkTree (spec 20 33) [] coverTree782 = true := by
  tree_decide

/-- The cell tree of the base pair 571, words [20, 34]. -/
noncomputable def coverTree783 : Cover.Tree Split :=
  .cert (certificate4204)

theorem tree28_16_ok : checkTree (spec 20 34) [] coverTree783 = true := by
  tree_decide

/-- The cell tree of the base pair 572, words [20, 38]. -/
noncomputable def coverTree784 : Cover.Tree Split :=
  .cert (certificate4205)

theorem tree28_17_ok : checkTree (spec 20 38) [] coverTree784 = true := by
  tree_decide

/-- The cell tree of the base pair 573, words [20, 39]. -/
noncomputable def coverTree785 : Cover.Tree Split :=
  .cert (certificate4206)

theorem tree28_18_ok : checkTree (spec 20 39) [] coverTree785 = true := by
  tree_decide

/-- The cell tree of the base pair 574, words [20, 40]. -/
noncomputable def coverTree786 : Cover.Tree Split :=
  .cert (certificate4207)

theorem tree28_19_ok : checkTree (spec 20 40) [] coverTree786 = true := by
  tree_decide

/-- The base pairs of chunk 28 with their trees. -/
noncomputable def chunk28 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((19, 41), coverTree767),
    ((19, 44), coverTree768),
    ((19, 45), coverTree769),
    ((19, 46), coverTree770),
    ((19, 49), coverTree771),
    ((19, 50), coverTree772),
    ((19, 51), coverTree773),
    ((20, 23), coverTree774),
    ((20, 24), coverTree775),
    ((20, 25), coverTree776),
    ((20, 28), coverTree777),
    ((20, 29), coverTree778),
    ((20, 30), coverTree779),
    ((20, 31), coverTree780),
    ((20, 32), coverTree781),
    ((20, 33), coverTree782),
    ((20, 34), coverTree783),
    ((20, 38), coverTree784),
    ((20, 39), coverTree785),
    ((20, 40), coverTree786)]

theorem chunk28_ok :
    chunk28.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk28, List.all_cons, List.all_nil, tree28_0_ok, tree28_1_ok, tree28_2_ok,
      tree28_3_ok, tree28_4_ok, tree28_5_ok, tree28_6_ok, tree28_7_ok, tree28_8_ok, tree28_9_ok,
      tree28_10_ok, tree28_11_ok, tree28_12_ok, tree28_13_ok, tree28_14_ok, tree28_15_ok,
      tree28_16_ok, tree28_17_ok, tree28_18_ok, tree28_19_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
