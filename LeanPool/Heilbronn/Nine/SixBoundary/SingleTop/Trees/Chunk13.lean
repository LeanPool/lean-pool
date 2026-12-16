/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 13

The cell trees of 17 base pairs (2487 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 242, words [7, 41]. -/
noncomputable def coverTree452 : Cover.Tree Split :=
  .cert (certificate3868)

theorem tree13_0_ok : checkTree (spec 7 41) [] coverTree452 = true := by
  tree_decide

/-- The cell tree of the base pair 243, words [7, 42]. -/
noncomputable def coverTree453 : Cover.Tree Split :=
  .cert (certificate3869)

theorem tree13_1_ok : checkTree (spec 7 42) [] coverTree453 = true := by
  tree_decide

/-- The cell tree of the base pair 244, words [7, 43]. -/
noncomputable def coverTree454 : Cover.Tree Split :=
  .cert (certificate3870)

theorem tree13_2_ok : checkTree (spec 7 43) [] coverTree454 = true := by
  tree_decide

/-- The cell tree of the base pair 245, words [7, 45]. -/
noncomputable def coverTree455 : Cover.Tree Split :=
  .cert (certificate3871)

theorem tree13_3_ok : checkTree (spec 7 45) [] coverTree455 = true := by
  tree_decide

/-- The cell tree of the base pair 246, words [7, 46]. -/
noncomputable def coverTree456 : Cover.Tree Split :=
  .cert (certificate3872)

theorem tree13_4_ok : checkTree (spec 7 46) [] coverTree456 = true := by
  tree_decide

/-- The cell tree of the base pair 247, words [7, 47]. -/
noncomputable def coverTree457 : Cover.Tree Split :=
  .cert (certificate3873)

theorem tree13_5_ok : checkTree (spec 7 47) [] coverTree457 = true := by
  tree_decide

/-- The cell tree of the base pair 248, words [7, 48]. -/
noncomputable def coverTree458 : Cover.Tree Split :=
  .cert (certificate3874)

theorem tree13_6_ok : checkTree (spec 7 48) [] coverTree458 = true := by
  tree_decide

/-- The cell tree of the base pair 249, words [7, 50]. -/
noncomputable def coverTree459 : Cover.Tree Split :=
  .cert (certificate3875)

theorem tree13_7_ok : checkTree (spec 7 50) [] coverTree459 = true := by
  tree_decide

/-- The cell tree of the base pair 250, words [7, 51]. -/
noncomputable def coverTree460 : Cover.Tree Split :=
  .cert (certificate3876)

theorem tree13_8_ok : checkTree (spec 7 51) [] coverTree460 = true := by
  tree_decide

/-- The cell tree of the base pair 251, words [8, 9]. -/
noncomputable def coverTree461 : Cover.Tree Split :=
  .cert (certificate3877)

theorem tree13_9_ok : checkTree (spec 8 9) [] coverTree461 = true := by
  tree_decide

/-- The cell tree of the base pair 252, words [8, 10]. -/
noncomputable def coverTree462 : Cover.Tree Split :=
  .cert (certificate3878)

theorem tree13_10_ok : checkTree (spec 8 10) [] coverTree462 = true := by
  tree_decide

/-- The cell tree of the base pair 253, words [8, 11]. -/
noncomputable def coverTree463 : Cover.Tree Split :=
  .cert (certificate3879)

theorem tree13_11_ok : checkTree (spec 8 11) [] coverTree463 = true := by
  tree_decide

/-- The cell tree of the base pair 254, words [8, 13]. -/
noncomputable def coverTree464 : Cover.Tree Split :=
  .cert (certificate3880)

theorem tree13_12_ok : checkTree (spec 8 13) [] coverTree464 = true := by
  tree_decide

/-- The cell tree of the base pair 255, words [8, 14]. -/
noncomputable def coverTree465 : Cover.Tree Split :=
  .cert (certificate3881)

theorem tree13_13_ok : checkTree (spec 8 14) [] coverTree465 = true := by
  tree_decide

/-- The cell tree of the base pair 256, words [8, 16]. -/
noncomputable def coverTree466 : Cover.Tree Split :=
  .cert (certificate3882)

theorem tree13_14_ok : checkTree (spec 8 16) [] coverTree466 = true := by
  tree_decide

/-- The cell tree of the base pair 257, words [8, 19]. -/
noncomputable def coverTree467 : Cover.Tree Split :=
  .cert (certificate3883)

theorem tree13_15_ok : checkTree (spec 8 19) [] coverTree467 = true := by
  tree_decide

/-- The cell tree of the base pair 258, words [8, 20]. -/
noncomputable def coverTree468 : Cover.Tree Split :=
  .cert (certificate3884)

theorem tree13_16_ok : checkTree (spec 8 20) [] coverTree468 = true := by
  tree_decide

/-- The base pairs of chunk 13 with their trees. -/
noncomputable def chunk13 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((7, 41), coverTree452),
    ((7, 42), coverTree453),
    ((7, 43), coverTree454),
    ((7, 45), coverTree455),
    ((7, 46), coverTree456),
    ((7, 47), coverTree457),
    ((7, 48), coverTree458),
    ((7, 50), coverTree459),
    ((7, 51), coverTree460),
    ((8, 9), coverTree461),
    ((8, 10), coverTree462),
    ((8, 11), coverTree463),
    ((8, 13), coverTree464),
    ((8, 14), coverTree465),
    ((8, 16), coverTree466),
    ((8, 19), coverTree467),
    ((8, 20), coverTree468)]

theorem chunk13_ok :
    chunk13.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, tree13_0_ok, tree13_1_ok, tree13_2_ok,
      tree13_3_ok, tree13_4_ok, tree13_5_ok, tree13_6_ok, tree13_7_ok, tree13_8_ok, tree13_9_ok,
      tree13_10_ok, tree13_11_ok, tree13_12_ok, tree13_13_ok, tree13_14_ok, tree13_15_ok,
      tree13_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
