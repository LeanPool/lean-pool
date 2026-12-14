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

/-! # Single-top cover, chunk 31

The cell trees of 20 base pairs (2442 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 620, words [22, 47]. -/
noncomputable def coverTree832 : Cover.Tree Split :=
  .cert (certificate4253)

theorem tree31_0_ok : checkTree (spec 22 47) [] coverTree832 = true := by
  tree_decide

/-- The cell tree of the base pair 621, words [22, 48]. -/
noncomputable def coverTree833 : Cover.Tree Split :=
  .cert (certificate4254)

theorem tree31_1_ok : checkTree (spec 22 48) [] coverTree833 = true := by
  tree_decide

/-- The cell tree of the base pair 622, words [22, 49]. -/
noncomputable def coverTree834 : Cover.Tree Split :=
  .cert (certificate4255)

theorem tree31_2_ok : checkTree (spec 22 49) [] coverTree834 = true := by
  tree_decide

/-- The cell tree of the base pair 623, words [22, 50]. -/
noncomputable def coverTree835 : Cover.Tree Split :=
  .cert (certificate4256)

theorem tree31_3_ok : checkTree (spec 22 50) [] coverTree835 = true := by
  tree_decide

/-- The cell tree of the base pair 624, words [22, 51]. -/
noncomputable def coverTree836 : Cover.Tree Split :=
  .cert (certificate4257)

theorem tree31_4_ok : checkTree (spec 22 51) [] coverTree836 = true := by
  tree_decide

/-- The cell tree of the base pair 625, words [23, 24]. -/
noncomputable def coverTree837 : Cover.Tree Split :=
  .cert (certificate4258)

theorem tree31_5_ok : checkTree (spec 23 24) [] coverTree837 = true := by
  tree_decide

/-- The cell tree of the base pair 626, words [23, 25]. -/
noncomputable def coverTree838 : Cover.Tree Split :=
  .cert (certificate4259)

theorem tree31_6_ok : checkTree (spec 23 25) [] coverTree838 = true := by
  tree_decide

/-- The cell tree of the base pair 627, words [23, 27]. -/
noncomputable def coverTree839 : Cover.Tree Split :=
  .cert (certificate4260)

theorem tree31_7_ok : checkTree (spec 23 27) [] coverTree839 = true := by
  tree_decide

/-- The cell tree of the base pair 628, words [23, 29]. -/
noncomputable def coverTree840 : Cover.Tree Split :=
  .cert (certificate4261)

theorem tree31_8_ok : checkTree (spec 23 29) [] coverTree840 = true := by
  tree_decide

/-- The cell tree of the base pair 629, words [23, 30]. -/
noncomputable def coverTree841 : Cover.Tree Split :=
  .cert (certificate4262)

theorem tree31_9_ok : checkTree (spec 23 30) [] coverTree841 = true := by
  tree_decide

/-- The cell tree of the base pair 630, words [23, 33]. -/
noncomputable def coverTree842 : Cover.Tree Split :=
  .cert (certificate4263)

theorem tree31_10_ok : checkTree (spec 23 33) [] coverTree842 = true := by
  tree_decide

/-- The cell tree of the base pair 631, words [23, 34]. -/
noncomputable def coverTree843 : Cover.Tree Split :=
  .cert (certificate4264)

theorem tree31_11_ok : checkTree (spec 23 34) [] coverTree843 = true := by
  tree_decide

/-- The cell tree of the base pair 632, words [23, 37]. -/
noncomputable def coverTree844 : Cover.Tree Split :=
  .cert (certificate4265)

theorem tree31_12_ok : checkTree (spec 23 37) [] coverTree844 = true := by
  tree_decide

/-- The cell tree of the base pair 633, words [23, 40]. -/
noncomputable def coverTree845 : Cover.Tree Split :=
  .cert (certificate4266)

theorem tree31_13_ok : checkTree (spec 23 40) [] coverTree845 = true := by
  tree_decide

/-- The cell tree of the base pair 634, words [23, 41]. -/
noncomputable def coverTree846 : Cover.Tree Split :=
  .cert (certificate4267)

theorem tree31_14_ok : checkTree (spec 23 41) [] coverTree846 = true := by
  tree_decide

/-- The cell tree of the base pair 635, words [23, 45]. -/
noncomputable def coverTree847 : Cover.Tree Split :=
  .cert (certificate4268)

theorem tree31_15_ok : checkTree (spec 23 45) [] coverTree847 = true := by
  tree_decide

/-- The cell tree of the base pair 636, words [23, 46]. -/
noncomputable def coverTree848 : Cover.Tree Split :=
  .cert (certificate4269)

theorem tree31_16_ok : checkTree (spec 23 46) [] coverTree848 = true := by
  tree_decide

/-- The cell tree of the base pair 637, words [23, 50]. -/
noncomputable def coverTree849 : Cover.Tree Split :=
  .cert (certificate4270)

theorem tree31_17_ok : checkTree (spec 23 50) [] coverTree849 = true := by
  tree_decide

/-- The cell tree of the base pair 638, words [23, 51]. -/
noncomputable def coverTree850 : Cover.Tree Split :=
  .cert (certificate4271)

theorem tree31_18_ok : checkTree (spec 23 51) [] coverTree850 = true := by
  tree_decide

/-- The cell tree of the base pair 639, words [24, 25]. -/
noncomputable def coverTree851 : Cover.Tree Split :=
  .cert (certificate4272)

theorem tree31_19_ok : checkTree (spec 24 25) [] coverTree851 = true := by
  tree_decide

/-- The base pairs of chunk 31 with their trees. -/
noncomputable def chunk31 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((22, 47), coverTree832),
    ((22, 48), coverTree833),
    ((22, 49), coverTree834),
    ((22, 50), coverTree835),
    ((22, 51), coverTree836),
    ((23, 24), coverTree837),
    ((23, 25), coverTree838),
    ((23, 27), coverTree839),
    ((23, 29), coverTree840),
    ((23, 30), coverTree841),
    ((23, 33), coverTree842),
    ((23, 34), coverTree843),
    ((23, 37), coverTree844),
    ((23, 40), coverTree845),
    ((23, 41), coverTree846),
    ((23, 45), coverTree847),
    ((23, 46), coverTree848),
    ((23, 50), coverTree849),
    ((23, 51), coverTree850),
    ((24, 25), coverTree851)]

theorem chunk31_ok :
    chunk31.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, tree31_0_ok, tree31_1_ok, tree31_2_ok,
      tree31_3_ok, tree31_4_ok, tree31_5_ok, tree31_6_ok, tree31_7_ok, tree31_8_ok, tree31_9_ok,
      tree31_10_ok, tree31_11_ok, tree31_12_ok, tree31_13_ok, tree31_14_ok, tree31_15_ok,
      tree31_16_ok, tree31_17_ok, tree31_18_ok, tree31_19_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
