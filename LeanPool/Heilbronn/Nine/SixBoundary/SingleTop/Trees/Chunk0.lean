/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block20

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 0

The cell trees of 14 base pairs (2388 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 0, words [0, 9]. -/
noncomputable def coverTree3 : Cover.Tree Split :=
  .cert (certificate3624)

theorem tree0_0_ok : checkTree (spec 0 9) [] coverTree3 = true := by
  tree_decide

/-- The cell tree of the base pair 1, words [0, 10]. -/
noncomputable def coverTree6 : Cover.Tree Split :=
  .cert (certificate3625)

theorem tree0_1_ok : checkTree (spec 0 10) [] coverTree6 = true := by
  tree_decide

/-- The cell tree of the base pair 2, words [0, 11]. -/
noncomputable def coverTree8 : Cover.Tree Split :=
  .cert (certificate3626)

theorem tree0_2_ok : checkTree (spec 0 11) [] coverTree8 = true := by
  tree_decide

/-- The cell tree of the base pair 3, words [0, 13]. -/
noncomputable def coverTree10 : Cover.Tree Split :=
  .cert (certificate3627)

theorem tree0_3_ok : checkTree (spec 0 13) [] coverTree10 = true := by
  tree_decide

/-- The cell tree of the base pair 4, words [0, 14]. -/
noncomputable def coverTree11 : Cover.Tree Split :=
  .cert (certificate3628)

theorem tree0_4_ok : checkTree (spec 0 14) [] coverTree11 = true := by
  tree_decide

/-- The cell tree of the base pair 5, words [0, 16]. -/
noncomputable def coverTree12 : Cover.Tree Split :=
  .cert (certificate3629)

theorem tree0_5_ok : checkTree (spec 0 16) [] coverTree12 = true := by
  tree_decide

/-- The cell tree of the base pair 6, words [0, 19]. -/
noncomputable def coverTree13 : Cover.Tree Split :=
  .cert (certificate3630)

theorem tree0_6_ok : checkTree (spec 0 19) [] coverTree13 = true := by
  tree_decide

/-- The cell tree of the base pair 7, words [0, 20]. -/
noncomputable def coverTree14 : Cover.Tree Split :=
  .cert (certificate3631)

theorem tree0_7_ok : checkTree (spec 0 20) [] coverTree14 = true := by
  tree_decide

/-- The cell tree of the base pair 8, words [0, 21]. -/
noncomputable def coverTree15 : Cover.Tree Split :=
  .cert (certificate3632)

theorem tree0_8_ok : checkTree (spec 0 21) [] coverTree15 = true := by
  tree_decide

/-- The cell tree of the base pair 9, words [0, 22]. -/
noncomputable def coverTree16 : Cover.Tree Split :=
  .cert (certificate3633)

theorem tree0_9_ok : checkTree (spec 0 22) [] coverTree16 = true := by
  tree_decide

/-- The cell tree of the base pair 10, words [0, 23]. -/
noncomputable def coverTree17 : Cover.Tree Split :=
  .cert (certificate3634)

theorem tree0_10_ok : checkTree (spec 0 23) [] coverTree17 = true := by
  tree_decide

/-- The cell tree of the base pair 11, words [0, 24]. -/
noncomputable def coverTree18 : Cover.Tree Split :=
  .cert (certificate3635)

theorem tree0_11_ok : checkTree (spec 0 24) [] coverTree18 = true := by
  tree_decide

/-- The cell tree of the base pair 12, words [0, 26]. -/
noncomputable def coverTree19 : Cover.Tree Split :=
  .cert (certificate3636)

theorem tree0_12_ok : checkTree (spec 0 26) [] coverTree19 = true := by
  tree_decide

/-- The cell tree of the base pair 13, words [0, 27]. -/
noncomputable def coverTree20 : Cover.Tree Split :=
  .cert (certificate3637)

theorem tree0_13_ok : checkTree (spec 0 27) [] coverTree20 = true := by
  tree_decide

/-- The base pairs of chunk 0 with their trees. -/
noncomputable def chunk0 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((0, 9), coverTree3),
    ((0, 10), coverTree6),
    ((0, 11), coverTree8),
    ((0, 13), coverTree10),
    ((0, 14), coverTree11),
    ((0, 16), coverTree12),
    ((0, 19), coverTree13),
    ((0, 20), coverTree14),
    ((0, 21), coverTree15),
    ((0, 22), coverTree16),
    ((0, 23), coverTree17),
    ((0, 24), coverTree18),
    ((0, 26), coverTree19),
    ((0, 27), coverTree20)]

theorem chunk0_ok :
    chunk0.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk0, List.all_cons, List.all_nil, tree0_0_ok, tree0_1_ok, tree0_2_ok, tree0_3_ok,
      tree0_4_ok, tree0_5_ok, tree0_6_ok, tree0_7_ok, tree0_8_ok, tree0_9_ok, tree0_10_ok,
      tree0_11_ok, tree0_12_ok, tree0_13_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
