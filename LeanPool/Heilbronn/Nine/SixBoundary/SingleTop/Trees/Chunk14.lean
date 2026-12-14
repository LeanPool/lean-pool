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

/-! # Single-top cover, chunk 14

The cell trees of 8 base pairs (2451 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 259, words [8, 21]. -/
noncomputable def coverTree471 : Cover.Tree Split :=
  .cert (certificate3885)

theorem tree14_0_ok : checkTree (spec 8 21) [] coverTree471 = true := by
  tree_decide

/-- The cell tree of the base pair 260, words [8, 22]. -/
noncomputable def coverTree472 : Cover.Tree Split :=
  .node (.tri 4 7 8) [.cert (certificate3886), .cert (certificate3887)]

theorem tree14_1_ok : checkTree (spec 8 22) [] coverTree472 = true := by
  tree_decide

/-- The cell tree of the base pair 261, words [8, 23]. -/
noncomputable def coverTree473 : Cover.Tree Split :=
  .cert (certificate3888)

theorem tree14_2_ok : checkTree (spec 8 23) [] coverTree473 = true := by
  tree_decide

/-- The cell tree of the base pair 262, words [8, 24]. -/
noncomputable def coverTree474 : Cover.Tree Split :=
  .node (.tri 4 7 8) [.node (.tri 5 7 8) [.cert (certificate3889), .cert (certificate3891)], .node
    (.tri 5 7 8) [.cert (certificate3890), .cert (certificate3892)]]

theorem tree14_3_ok : checkTree (spec 8 24) [] coverTree474 = true := by
  tree_decide

/-- The cell tree of the base pair 263, words [8, 26]. -/
noncomputable def coverTree475 : Cover.Tree Split :=
  .cert (certificate3893)

theorem tree14_4_ok : checkTree (spec 8 26) [] coverTree475 = true := by
  tree_decide

/-- The cell tree of the base pair 264, words [8, 27]. -/
noncomputable def coverTree476 : Cover.Tree Split :=
  .cert (certificate3894)

theorem tree14_5_ok : checkTree (spec 8 27) [] coverTree476 = true := by
  tree_decide

/-- The cell tree of the base pair 265, words [8, 28]. -/
noncomputable def coverTree477 : Cover.Tree Split :=
  .cert (certificate3895)

theorem tree14_6_ok : checkTree (spec 8 28) [] coverTree477 = true := by
  tree_decide

/-- The cell tree of the base pair 266, words [8, 29]. -/
noncomputable def coverTree478 : Cover.Tree Split :=
  .cert (certificate3896)

theorem tree14_7_ok : checkTree (spec 8 29) [] coverTree478 = true := by
  tree_decide

/-- The base pairs of chunk 14 with their trees. -/
noncomputable def chunk14 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((8, 21), coverTree471),
    ((8, 22), coverTree472),
    ((8, 23), coverTree473),
    ((8, 24), coverTree474),
    ((8, 26), coverTree475),
    ((8, 27), coverTree476),
    ((8, 28), coverTree477),
    ((8, 29), coverTree478)]

theorem chunk14_ok :
    chunk14.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk14, List.all_cons, List.all_nil, tree14_0_ok, tree14_1_ok, tree14_2_ok,
      tree14_3_ok, tree14_4_ok, tree14_5_ok, tree14_6_ok, tree14_7_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
