/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block22
public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 15

The cell trees of 8 base pairs (2370 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 267, words [8, 31]. -/
noncomputable def coverTree479 : Cover.Tree Split :=
  .cert (certificate3897)

theorem tree15_0_ok : checkTree (spec 8 31) [] coverTree479 = true := by
  tree_decide

/-- The cell tree of the base pair 268, words [8, 32]. -/
noncomputable def coverTree480 : Cover.Tree Split :=
  .cert (certificate3898)

theorem tree15_1_ok : checkTree (spec 8 32) [] coverTree480 = true := by
  tree_decide

/-- The cell tree of the base pair 269, words [8, 35]. -/
noncomputable def coverTree481 : Cover.Tree Split :=
  .cert (certificate3899)

theorem tree15_2_ok : checkTree (spec 8 35) [] coverTree481 = true := by
  tree_decide

/-- The cell tree of the base pair 270, words [8, 36]. -/
noncomputable def coverTree482 : Cover.Tree Split :=
  .cert (certificate3900)

theorem tree15_3_ok : checkTree (spec 8 36) [] coverTree482 = true := by
  tree_decide

/-- The cell tree of the base pair 271, words [8, 37]. -/
noncomputable def coverTree483 : Cover.Tree Split :=
  .node (.cut 3 (7 / 8)) [.cert (certificate3901), .cert (certificate3902)]

theorem tree15_4_ok : checkTree (spec 8 37) [] coverTree483 = true := by
  tree_decide

/-- The cell tree of the base pair 272, words [8, 38]. -/
noncomputable def coverTree484 : Cover.Tree Split :=
  .cert (certificate3903)

theorem tree15_5_ok : checkTree (spec 8 38) [] coverTree484 = true := by
  tree_decide

/-- The cell tree of the base pair 273, words [8, 39]. -/
noncomputable def coverTree485 : Cover.Tree Split :=
  .cert (certificate3904)

theorem tree15_6_ok : checkTree (spec 8 39) [] coverTree485 = true := by
  tree_decide

/-- The cell tree of the base pair 274, words [8, 40]. -/
noncomputable def coverTree486 : Cover.Tree Split :=
  .node (.tri 5 7 8) [.node (.cut 10 (1 / 2)) [.cert (certificate3905), .cert (certificate3906)],
    .cert (certificate3907)]

theorem tree15_7_ok : checkTree (spec 8 40) [] coverTree486 = true := by
  tree_decide

/-- The base pairs of chunk 15 with their trees. -/
noncomputable def chunk15 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((8, 31), coverTree479),
    ((8, 32), coverTree480),
    ((8, 35), coverTree481),
    ((8, 36), coverTree482),
    ((8, 37), coverTree483),
    ((8, 38), coverTree484),
    ((8, 39), coverTree485),
    ((8, 40), coverTree486)]

theorem chunk15_ok :
    chunk15.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk15, List.all_cons, List.all_nil, tree15_0_ok, tree15_1_ok, tree15_2_ok,
      tree15_3_ok, tree15_4_ok, tree15_5_ok, tree15_6_ok, tree15_7_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
