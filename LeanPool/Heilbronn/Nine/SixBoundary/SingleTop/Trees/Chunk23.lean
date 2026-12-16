/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block24

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 23

The cell trees of 30 base pairs (2382 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 421, words [13, 46]. -/
noncomputable def coverTree633 : Cover.Tree Split :=
  .cert (certificate4054)

theorem tree23_0_ok : checkTree (spec 13 46) [] coverTree633 = true := by
  tree_decide

/-- The cell tree of the base pair 422, words [13, 47]. -/
noncomputable def coverTree634 : Cover.Tree Split :=
  .cert (certificate4055)

theorem tree23_1_ok : checkTree (spec 13 47) [] coverTree634 = true := by
  tree_decide

/-- The cell tree of the base pair 423, words [13, 48]. -/
noncomputable def coverTree635 : Cover.Tree Split :=
  .cert (certificate4056)

theorem tree23_2_ok : checkTree (spec 13 48) [] coverTree635 = true := by
  tree_decide

/-- The cell tree of the base pair 424, words [13, 49]. -/
noncomputable def coverTree636 : Cover.Tree Split :=
  .cert (certificate4057)

theorem tree23_3_ok : checkTree (spec 13 49) [] coverTree636 = true := by
  tree_decide

/-- The cell tree of the base pair 425, words [13, 50]. -/
noncomputable def coverTree637 : Cover.Tree Split :=
  .cert (certificate4058)

theorem tree23_4_ok : checkTree (spec 13 50) [] coverTree637 = true := by
  tree_decide

/-- The cell tree of the base pair 426, words [13, 51]. -/
noncomputable def coverTree638 : Cover.Tree Split :=
  .cert (certificate4059)

theorem tree23_5_ok : checkTree (spec 13 51) [] coverTree638 = true := by
  tree_decide

/-- The cell tree of the base pair 427, words [14, 15]. -/
noncomputable def coverTree639 : Cover.Tree Split :=
  .cert (certificate4060)

theorem tree23_6_ok : checkTree (spec 14 15) [] coverTree639 = true := by
  tree_decide

/-- The cell tree of the base pair 428, words [14, 17]. -/
noncomputable def coverTree640 : Cover.Tree Split :=
  .cert (certificate4061)

theorem tree23_7_ok : checkTree (spec 14 17) [] coverTree640 = true := by
  tree_decide

/-- The cell tree of the base pair 429, words [14, 18]. -/
noncomputable def coverTree641 : Cover.Tree Split :=
  .cert (certificate4062)

theorem tree23_8_ok : checkTree (spec 14 18) [] coverTree641 = true := by
  tree_decide

/-- The cell tree of the base pair 430, words [14, 19]. -/
noncomputable def coverTree642 : Cover.Tree Split :=
  .cert (certificate4063)

theorem tree23_9_ok : checkTree (spec 14 19) [] coverTree642 = true := by
  tree_decide

/-- The cell tree of the base pair 431, words [14, 21]. -/
noncomputable def coverTree643 : Cover.Tree Split :=
  .cert (certificate4064)

theorem tree23_10_ok : checkTree (spec 14 21) [] coverTree643 = true := by
  tree_decide

/-- The cell tree of the base pair 432, words [14, 23]. -/
noncomputable def coverTree644 : Cover.Tree Split :=
  .cert (certificate4065)

theorem tree23_11_ok : checkTree (spec 14 23) [] coverTree644 = true := by
  tree_decide

/-- The cell tree of the base pair 433, words [14, 25]. -/
noncomputable def coverTree645 : Cover.Tree Split :=
  .cert (certificate4066)

theorem tree23_12_ok : checkTree (spec 14 25) [] coverTree645 = true := by
  tree_decide

/-- The cell tree of the base pair 434, words [14, 26]. -/
noncomputable def coverTree646 : Cover.Tree Split :=
  .cert (certificate4067)

theorem tree23_13_ok : checkTree (spec 14 26) [] coverTree646 = true := by
  tree_decide

/-- The cell tree of the base pair 435, words [14, 28]. -/
noncomputable def coverTree647 : Cover.Tree Split :=
  .cert (certificate4068)

theorem tree23_14_ok : checkTree (spec 14 28) [] coverTree647 = true := by
  tree_decide

/-- The cell tree of the base pair 436, words [14, 30]. -/
noncomputable def coverTree648 : Cover.Tree Split :=
  .cert (certificate4069)

theorem tree23_15_ok : checkTree (spec 14 30) [] coverTree648 = true := by
  tree_decide

/-- The cell tree of the base pair 437, words [14, 31]. -/
noncomputable def coverTree649 : Cover.Tree Split :=
  .cert (certificate4070)

theorem tree23_16_ok : checkTree (spec 14 31) [] coverTree649 = true := by
  tree_decide

/-- The cell tree of the base pair 438, words [14, 33]. -/
noncomputable def coverTree650 : Cover.Tree Split :=
  .cert (certificate4071)

theorem tree23_17_ok : checkTree (spec 14 33) [] coverTree650 = true := by
  tree_decide

/-- The cell tree of the base pair 439, words [14, 34]. -/
noncomputable def coverTree651 : Cover.Tree Split :=
  .cert (certificate4072)

theorem tree23_18_ok : checkTree (spec 14 34) [] coverTree651 = true := by
  tree_decide

/-- The cell tree of the base pair 440, words [14, 35]. -/
noncomputable def coverTree652 : Cover.Tree Split :=
  .cert (certificate4073)

theorem tree23_19_ok : checkTree (spec 14 35) [] coverTree652 = true := by
  tree_decide

/-- The cell tree of the base pair 441, words [14, 36]. -/
noncomputable def coverTree653 : Cover.Tree Split :=
  .cert (certificate4074)

theorem tree23_20_ok : checkTree (spec 14 36) [] coverTree653 = true := by
  tree_decide

/-- The cell tree of the base pair 442, words [14, 38]. -/
noncomputable def coverTree654 : Cover.Tree Split :=
  .cert (certificate4075)

theorem tree23_21_ok : checkTree (spec 14 38) [] coverTree654 = true := by
  tree_decide

/-- The cell tree of the base pair 443, words [14, 39]. -/
noncomputable def coverTree655 : Cover.Tree Split :=
  .cert (certificate4076)

theorem tree23_22_ok : checkTree (spec 14 39) [] coverTree655 = true := by
  tree_decide

/-- The cell tree of the base pair 444, words [14, 41]. -/
noncomputable def coverTree656 : Cover.Tree Split :=
  .cert (certificate4077)

theorem tree23_23_ok : checkTree (spec 14 41) [] coverTree656 = true := by
  tree_decide

/-- The cell tree of the base pair 445, words [14, 42]. -/
noncomputable def coverTree657 : Cover.Tree Split :=
  .cert (certificate4078)

theorem tree23_24_ok : checkTree (spec 14 42) [] coverTree657 = true := by
  tree_decide

/-- The cell tree of the base pair 446, words [14, 43]. -/
noncomputable def coverTree658 : Cover.Tree Split :=
  .cert (certificate4079)

theorem tree23_25_ok : checkTree (spec 14 43) [] coverTree658 = true := by
  tree_decide

/-- The cell tree of the base pair 447, words [14, 45]. -/
noncomputable def coverTree659 : Cover.Tree Split :=
  .cert (certificate4080)

theorem tree23_26_ok : checkTree (spec 14 45) [] coverTree659 = true := by
  tree_decide

/-- The cell tree of the base pair 448, words [14, 46]. -/
noncomputable def coverTree660 : Cover.Tree Split :=
  .cert (certificate4081)

theorem tree23_27_ok : checkTree (spec 14 46) [] coverTree660 = true := by
  tree_decide

/-- The cell tree of the base pair 449, words [14, 47]. -/
noncomputable def coverTree661 : Cover.Tree Split :=
  .cert (certificate4082)

theorem tree23_28_ok : checkTree (spec 14 47) [] coverTree661 = true := by
  tree_decide

/-- The cell tree of the base pair 450, words [14, 48]. -/
noncomputable def coverTree662 : Cover.Tree Split :=
  .cert (certificate4083)

theorem tree23_29_ok : checkTree (spec 14 48) [] coverTree662 = true := by
  tree_decide

/-- The base pairs of chunk 23 with their trees. -/
noncomputable def chunk23 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((13, 46), coverTree633),
    ((13, 47), coverTree634),
    ((13, 48), coverTree635),
    ((13, 49), coverTree636),
    ((13, 50), coverTree637),
    ((13, 51), coverTree638),
    ((14, 15), coverTree639),
    ((14, 17), coverTree640),
    ((14, 18), coverTree641),
    ((14, 19), coverTree642),
    ((14, 21), coverTree643),
    ((14, 23), coverTree644),
    ((14, 25), coverTree645),
    ((14, 26), coverTree646),
    ((14, 28), coverTree647),
    ((14, 30), coverTree648),
    ((14, 31), coverTree649),
    ((14, 33), coverTree650),
    ((14, 34), coverTree651),
    ((14, 35), coverTree652),
    ((14, 36), coverTree653),
    ((14, 38), coverTree654),
    ((14, 39), coverTree655),
    ((14, 41), coverTree656),
    ((14, 42), coverTree657),
    ((14, 43), coverTree658),
    ((14, 45), coverTree659),
    ((14, 46), coverTree660),
    ((14, 47), coverTree661),
    ((14, 48), coverTree662)]

theorem chunk23_ok :
    chunk23.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, tree23_0_ok, tree23_1_ok, tree23_2_ok,
      tree23_3_ok, tree23_4_ok, tree23_5_ok, tree23_6_ok, tree23_7_ok, tree23_8_ok, tree23_9_ok,
      tree23_10_ok, tree23_11_ok, tree23_12_ok, tree23_13_ok, tree23_14_ok, tree23_15_ok,
      tree23_16_ok, tree23_17_ok, tree23_18_ok, tree23_19_ok, tree23_20_ok, tree23_21_ok,
      tree23_22_ok, tree23_23_ok, tree23_24_ok, tree23_25_ok, tree23_26_ok, tree23_27_ok,
      tree23_28_ok, tree23_29_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
