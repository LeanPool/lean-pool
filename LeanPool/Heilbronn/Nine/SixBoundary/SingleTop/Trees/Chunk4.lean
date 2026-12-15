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

/-! # Single-top cover, chunk 4

The cell trees of 24 base pairs (2485 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 64, words [2, 6]. -/
noncomputable def coverTree150 : Cover.Tree Split :=
  .cert (certificate3688)

theorem tree4_0_ok : checkTree (spec 2 6) [] coverTree150 = true := by
  tree_decide

/-- The cell tree of the base pair 65, words [2, 7]. -/
noncomputable def coverTree151 : Cover.Tree Split :=
  .cert (certificate3689)

theorem tree4_1_ok : checkTree (spec 2 7) [] coverTree151 = true := by
  tree_decide

/-- The cell tree of the base pair 66, words [2, 9]. -/
noncomputable def coverTree152 : Cover.Tree Split :=
  .cert (certificate3690)

theorem tree4_2_ok : checkTree (spec 2 9) [] coverTree152 = true := by
  tree_decide

/-- The cell tree of the base pair 67, words [2, 10]. -/
noncomputable def coverTree153 : Cover.Tree Split :=
  .cert (certificate3691)

theorem tree4_3_ok : checkTree (spec 2 10) [] coverTree153 = true := by
  tree_decide

/-- The cell tree of the base pair 68, words [2, 11]. -/
noncomputable def coverTree154 : Cover.Tree Split :=
  .cert (certificate3692)

theorem tree4_4_ok : checkTree (spec 2 11) [] coverTree154 = true := by
  tree_decide

/-- The cell tree of the base pair 69, words [2, 13]. -/
noncomputable def coverTree155 : Cover.Tree Split :=
  .cert (certificate3693)

theorem tree4_5_ok : checkTree (spec 2 13) [] coverTree155 = true := by
  tree_decide

/-- The cell tree of the base pair 70, words [2, 14]. -/
noncomputable def coverTree156 : Cover.Tree Split :=
  .cert (certificate3694)

theorem tree4_6_ok : checkTree (spec 2 14) [] coverTree156 = true := by
  tree_decide

/-- The cell tree of the base pair 71, words [2, 16]. -/
noncomputable def coverTree157 : Cover.Tree Split :=
  .cert (certificate3695)

theorem tree4_7_ok : checkTree (spec 2 16) [] coverTree157 = true := by
  tree_decide

/-- The cell tree of the base pair 72, words [2, 19]. -/
noncomputable def coverTree158 : Cover.Tree Split :=
  .cert (certificate3696)

theorem tree4_8_ok : checkTree (spec 2 19) [] coverTree158 = true := by
  tree_decide

/-- The cell tree of the base pair 73, words [2, 20]. -/
noncomputable def coverTree159 : Cover.Tree Split :=
  .cert (certificate3697)

theorem tree4_9_ok : checkTree (spec 2 20) [] coverTree159 = true := by
  tree_decide

/-- The cell tree of the base pair 74, words [2, 21]. -/
noncomputable def coverTree160 : Cover.Tree Split :=
  .cert (certificate3698)

theorem tree4_10_ok : checkTree (spec 2 21) [] coverTree160 = true := by
  tree_decide

/-- The cell tree of the base pair 75, words [2, 22]. -/
noncomputable def coverTree161 : Cover.Tree Split :=
  .cert (certificate3699)

theorem tree4_11_ok : checkTree (spec 2 22) [] coverTree161 = true := by
  tree_decide

/-- The cell tree of the base pair 76, words [2, 23]. -/
noncomputable def coverTree162 : Cover.Tree Split :=
  .cert (certificate3700)

theorem tree4_12_ok : checkTree (spec 2 23) [] coverTree162 = true := by
  tree_decide

/-- The cell tree of the base pair 77, words [2, 24]. -/
noncomputable def coverTree163 : Cover.Tree Split :=
  .cert (certificate3701)

theorem tree4_13_ok : checkTree (spec 2 24) [] coverTree163 = true := by
  tree_decide

/-- The cell tree of the base pair 78, words [2, 26]. -/
noncomputable def coverTree164 : Cover.Tree Split :=
  .cert (certificate3702)

theorem tree4_14_ok : checkTree (spec 2 26) [] coverTree164 = true := by
  tree_decide

/-- The cell tree of the base pair 79, words [2, 27]. -/
noncomputable def coverTree165 : Cover.Tree Split :=
  .cert (certificate3703)

theorem tree4_15_ok : checkTree (spec 2 27) [] coverTree165 = true := by
  tree_decide

/-- The cell tree of the base pair 80, words [2, 28]. -/
noncomputable def coverTree166 : Cover.Tree Split :=
  .cert (certificate3704)

theorem tree4_16_ok : checkTree (spec 2 28) [] coverTree166 = true := by
  tree_decide

/-- The cell tree of the base pair 81, words [2, 29]. -/
noncomputable def coverTree167 : Cover.Tree Split :=
  .cert (certificate3705)

theorem tree4_17_ok : checkTree (spec 2 29) [] coverTree167 = true := by
  tree_decide

/-- The cell tree of the base pair 82, words [2, 31]. -/
noncomputable def coverTree168 : Cover.Tree Split :=
  .cert (certificate3706)

theorem tree4_18_ok : checkTree (spec 2 31) [] coverTree168 = true := by
  tree_decide

/-- The cell tree of the base pair 83, words [2, 32]. -/
noncomputable def coverTree169 : Cover.Tree Split :=
  .cert (certificate3707)

theorem tree4_19_ok : checkTree (spec 2 32) [] coverTree169 = true := by
  tree_decide

/-- The cell tree of the base pair 84, words [2, 35]. -/
noncomputable def coverTree170 : Cover.Tree Split :=
  .cert (certificate3708)

theorem tree4_20_ok : checkTree (spec 2 35) [] coverTree170 = true := by
  tree_decide

/-- The cell tree of the base pair 85, words [2, 36]. -/
noncomputable def coverTree171 : Cover.Tree Split :=
  .cert (certificate3709)

theorem tree4_21_ok : checkTree (spec 2 36) [] coverTree171 = true := by
  tree_decide

/-- The cell tree of the base pair 86, words [2, 37]. -/
noncomputable def coverTree172 : Cover.Tree Split :=
  .cert (certificate3710)

theorem tree4_22_ok : checkTree (spec 2 37) [] coverTree172 = true := by
  tree_decide

/-- The cell tree of the base pair 87, words [2, 38]. -/
noncomputable def coverTree173 : Cover.Tree Split :=
  .cert (certificate3711)

theorem tree4_23_ok : checkTree (spec 2 38) [] coverTree173 = true := by
  tree_decide

/-- The base pairs of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((2, 6), coverTree150),
    ((2, 7), coverTree151),
    ((2, 9), coverTree152),
    ((2, 10), coverTree153),
    ((2, 11), coverTree154),
    ((2, 13), coverTree155),
    ((2, 14), coverTree156),
    ((2, 16), coverTree157),
    ((2, 19), coverTree158),
    ((2, 20), coverTree159),
    ((2, 21), coverTree160),
    ((2, 22), coverTree161),
    ((2, 23), coverTree162),
    ((2, 24), coverTree163),
    ((2, 26), coverTree164),
    ((2, 27), coverTree165),
    ((2, 28), coverTree166),
    ((2, 29), coverTree167),
    ((2, 31), coverTree168),
    ((2, 32), coverTree169),
    ((2, 35), coverTree170),
    ((2, 36), coverTree171),
    ((2, 37), coverTree172),
    ((2, 38), coverTree173)]

theorem chunk4_ok :
    chunk4.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk4, List.all_cons, List.all_nil, tree4_0_ok, tree4_1_ok, tree4_2_ok, tree4_3_ok,
      tree4_4_ok, tree4_5_ok, tree4_6_ok, tree4_7_ok, tree4_8_ok, tree4_9_ok, tree4_10_ok,
      tree4_11_ok, tree4_12_ok, tree4_13_ok, tree4_14_ok, tree4_15_ok, tree4_16_ok, tree4_17_ok,
      tree4_18_ok, tree4_19_ok, tree4_20_ok, tree4_21_ok, tree4_22_ok, tree4_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
