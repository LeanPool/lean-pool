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

/-! # Single-top cover, chunk 25

The cell trees of 32 base pairs (2500 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 480, words [16, 19]. -/
noncomputable def coverTree692 : Cover.Tree Split :=
  .cert (certificate4113)

theorem tree25_0_ok : checkTree (spec 16 19) [] coverTree692 = true := by
  tree_decide

/-- The cell tree of the base pair 481, words [16, 21]. -/
noncomputable def coverTree693 : Cover.Tree Split :=
  .cert (certificate4114)

theorem tree25_1_ok : checkTree (spec 16 21) [] coverTree693 = true := by
  tree_decide

/-- The cell tree of the base pair 482, words [16, 25]. -/
noncomputable def coverTree694 : Cover.Tree Split :=
  .cert (certificate4115)

theorem tree25_2_ok : checkTree (spec 16 25) [] coverTree694 = true := by
  tree_decide

/-- The cell tree of the base pair 483, words [16, 26]. -/
noncomputable def coverTree695 : Cover.Tree Split :=
  .cert (certificate4116)

theorem tree25_3_ok : checkTree (spec 16 26) [] coverTree695 = true := by
  tree_decide

/-- The cell tree of the base pair 484, words [16, 30]. -/
noncomputable def coverTree696 : Cover.Tree Split :=
  .cert (certificate4117)

theorem tree25_4_ok : checkTree (spec 16 30) [] coverTree696 = true := by
  tree_decide

/-- The cell tree of the base pair 485, words [16, 31]. -/
noncomputable def coverTree697 : Cover.Tree Split :=
  .cert (certificate4118)

theorem tree25_5_ok : checkTree (spec 16 31) [] coverTree697 = true := by
  tree_decide

/-- The cell tree of the base pair 486, words [16, 33]. -/
noncomputable def coverTree698 : Cover.Tree Split :=
  .cert (certificate4119)

theorem tree25_6_ok : checkTree (spec 16 33) [] coverTree698 = true := by
  tree_decide

/-- The cell tree of the base pair 487, words [16, 34]. -/
noncomputable def coverTree699 : Cover.Tree Split :=
  .cert (certificate4120)

theorem tree25_7_ok : checkTree (spec 16 34) [] coverTree699 = true := by
  tree_decide

/-- The cell tree of the base pair 488, words [16, 35]. -/
noncomputable def coverTree700 : Cover.Tree Split :=
  .cert (certificate4121)

theorem tree25_8_ok : checkTree (spec 16 35) [] coverTree700 = true := by
  tree_decide

/-- The cell tree of the base pair 489, words [16, 36]. -/
noncomputable def coverTree701 : Cover.Tree Split :=
  .cert (certificate4122)

theorem tree25_9_ok : checkTree (spec 16 36) [] coverTree701 = true := by
  tree_decide

/-- The cell tree of the base pair 490, words [16, 41]. -/
noncomputable def coverTree702 : Cover.Tree Split :=
  .cert (certificate4123)

theorem tree25_10_ok : checkTree (spec 16 41) [] coverTree702 = true := by
  tree_decide

/-- The cell tree of the base pair 491, words [16, 42]. -/
noncomputable def coverTree703 : Cover.Tree Split :=
  .cert (certificate4124)

theorem tree25_11_ok : checkTree (spec 16 42) [] coverTree703 = true := by
  tree_decide

/-- The cell tree of the base pair 492, words [16, 43]. -/
noncomputable def coverTree704 : Cover.Tree Split :=
  .cert (certificate4125)

theorem tree25_12_ok : checkTree (spec 16 43) [] coverTree704 = true := by
  tree_decide

/-- The cell tree of the base pair 493, words [16, 45]. -/
noncomputable def coverTree705 : Cover.Tree Split :=
  .cert (certificate4126)

theorem tree25_13_ok : checkTree (spec 16 45) [] coverTree705 = true := by
  tree_decide

/-- The cell tree of the base pair 494, words [16, 46]. -/
noncomputable def coverTree706 : Cover.Tree Split :=
  .cert (certificate4127)

theorem tree25_14_ok : checkTree (spec 16 46) [] coverTree706 = true := by
  tree_decide

/-- The cell tree of the base pair 495, words [16, 47]. -/
noncomputable def coverTree707 : Cover.Tree Split :=
  .cert (certificate4128)

theorem tree25_15_ok : checkTree (spec 16 47) [] coverTree707 = true := by
  tree_decide

/-- The cell tree of the base pair 496, words [16, 48]. -/
noncomputable def coverTree708 : Cover.Tree Split :=
  .cert (certificate4129)

theorem tree25_16_ok : checkTree (spec 16 48) [] coverTree708 = true := by
  tree_decide

/-- The cell tree of the base pair 497, words [16, 50]. -/
noncomputable def coverTree709 : Cover.Tree Split :=
  .cert (certificate4130)

theorem tree25_17_ok : checkTree (spec 16 50) [] coverTree709 = true := by
  tree_decide

/-- The cell tree of the base pair 498, words [16, 51]. -/
noncomputable def coverTree710 : Cover.Tree Split :=
  .cert (certificate4131)

theorem tree25_18_ok : checkTree (spec 16 51) [] coverTree710 = true := by
  tree_decide

/-- The cell tree of the base pair 499, words [17, 19]. -/
noncomputable def coverTree711 : Cover.Tree Split :=
  .cert (certificate4132)

theorem tree25_19_ok : checkTree (spec 17 19) [] coverTree711 = true := by
  tree_decide

/-- The cell tree of the base pair 500, words [17, 20]. -/
noncomputable def coverTree712 : Cover.Tree Split :=
  .cert (certificate4133)

theorem tree25_20_ok : checkTree (spec 17 20) [] coverTree712 = true := by
  tree_decide

/-- The cell tree of the base pair 501, words [17, 21]. -/
noncomputable def coverTree713 : Cover.Tree Split :=
  .cert (certificate4134)

theorem tree25_21_ok : checkTree (spec 17 21) [] coverTree713 = true := by
  tree_decide

/-- The cell tree of the base pair 502, words [17, 22]. -/
noncomputable def coverTree714 : Cover.Tree Split :=
  .cert (certificate4135)

theorem tree25_22_ok : checkTree (spec 17 22) [] coverTree714 = true := by
  tree_decide

/-- The cell tree of the base pair 503, words [17, 23]. -/
noncomputable def coverTree715 : Cover.Tree Split :=
  .cert (certificate4136)

theorem tree25_23_ok : checkTree (spec 17 23) [] coverTree715 = true := by
  tree_decide

/-- The cell tree of the base pair 504, words [17, 24]. -/
noncomputable def coverTree716 : Cover.Tree Split :=
  .cert (certificate4137)

theorem tree25_24_ok : checkTree (spec 17 24) [] coverTree716 = true := by
  tree_decide

/-- The cell tree of the base pair 505, words [17, 26]. -/
noncomputable def coverTree717 : Cover.Tree Split :=
  .cert (certificate4138)

theorem tree25_25_ok : checkTree (spec 17 26) [] coverTree717 = true := by
  tree_decide

/-- The cell tree of the base pair 506, words [17, 27]. -/
noncomputable def coverTree718 : Cover.Tree Split :=
  .cert (certificate4139)

theorem tree25_26_ok : checkTree (spec 17 27) [] coverTree718 = true := by
  tree_decide

/-- The cell tree of the base pair 507, words [17, 28]. -/
noncomputable def coverTree719 : Cover.Tree Split :=
  .cert (certificate4140)

theorem tree25_27_ok : checkTree (spec 17 28) [] coverTree719 = true := by
  tree_decide

/-- The cell tree of the base pair 508, words [17, 29]. -/
noncomputable def coverTree720 : Cover.Tree Split :=
  .cert (certificate4141)

theorem tree25_28_ok : checkTree (spec 17 29) [] coverTree720 = true := by
  tree_decide

/-- The cell tree of the base pair 509, words [17, 31]. -/
noncomputable def coverTree721 : Cover.Tree Split :=
  .cert (certificate4142)

theorem tree25_29_ok : checkTree (spec 17 31) [] coverTree721 = true := by
  tree_decide

/-- The cell tree of the base pair 510, words [17, 32]. -/
noncomputable def coverTree722 : Cover.Tree Split :=
  .cert (certificate4143)

theorem tree25_30_ok : checkTree (spec 17 32) [] coverTree722 = true := by
  tree_decide

/-- The cell tree of the base pair 511, words [17, 35]. -/
noncomputable def coverTree723 : Cover.Tree Split :=
  .cert (certificate4144)

theorem tree25_31_ok : checkTree (spec 17 35) [] coverTree723 = true := by
  tree_decide

/-- The base pairs of chunk 25 with their trees. -/
noncomputable def chunk25 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((16, 19), coverTree692),
    ((16, 21), coverTree693),
    ((16, 25), coverTree694),
    ((16, 26), coverTree695),
    ((16, 30), coverTree696),
    ((16, 31), coverTree697),
    ((16, 33), coverTree698),
    ((16, 34), coverTree699),
    ((16, 35), coverTree700),
    ((16, 36), coverTree701),
    ((16, 41), coverTree702),
    ((16, 42), coverTree703),
    ((16, 43), coverTree704),
    ((16, 45), coverTree705),
    ((16, 46), coverTree706),
    ((16, 47), coverTree707),
    ((16, 48), coverTree708),
    ((16, 50), coverTree709),
    ((16, 51), coverTree710),
    ((17, 19), coverTree711),
    ((17, 20), coverTree712),
    ((17, 21), coverTree713),
    ((17, 22), coverTree714),
    ((17, 23), coverTree715),
    ((17, 24), coverTree716),
    ((17, 26), coverTree717),
    ((17, 27), coverTree718),
    ((17, 28), coverTree719),
    ((17, 29), coverTree720),
    ((17, 31), coverTree721),
    ((17, 32), coverTree722),
    ((17, 35), coverTree723)]

theorem chunk25_ok :
    chunk25.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk25, List.all_cons, List.all_nil, tree25_0_ok, tree25_1_ok, tree25_2_ok,
      tree25_3_ok, tree25_4_ok, tree25_5_ok, tree25_6_ok, tree25_7_ok, tree25_8_ok, tree25_9_ok,
      tree25_10_ok, tree25_11_ok, tree25_12_ok, tree25_13_ok, tree25_14_ok, tree25_15_ok,
      tree25_16_ok, tree25_17_ok, tree25_18_ok, tree25_19_ok, tree25_20_ok, tree25_21_ok,
      tree25_22_ok, tree25_23_ok, tree25_24_ok, tree25_25_ok, tree25_26_ok, tree25_27_ok,
      tree25_28_ok, tree25_29_ok, tree25_30_ok, tree25_31_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
