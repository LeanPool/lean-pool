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

/-! # Single-top cover, chunk 5

The cell trees of 18 base pairs (2336 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 88, words [2, 39]. -/
noncomputable def coverTree182 : Cover.Tree Split :=
  .cert (certificate3712)

theorem tree5_0_ok : checkTree (spec 2 39) [] coverTree182 = true := by
  tree_decide

/-- The cell tree of the base pair 89, words [2, 40]. -/
noncomputable def coverTree183 : Cover.Tree Split :=
  .cert (certificate3713)

theorem tree5_1_ok : checkTree (spec 2 40) [] coverTree183 = true := by
  tree_decide

/-- The cell tree of the base pair 90, words [2, 42]. -/
noncomputable def coverTree184 : Cover.Tree Split :=
  .cert (certificate3714)

theorem tree5_2_ok : checkTree (spec 2 42) [] coverTree184 = true := by
  tree_decide

/-- The cell tree of the base pair 91, words [2, 43]. -/
noncomputable def coverTree185 : Cover.Tree Split :=
  .cert (certificate3715)

theorem tree5_3_ok : checkTree (spec 2 43) [] coverTree185 = true := by
  tree_decide

/-- The cell tree of the base pair 92, words [2, 44]. -/
noncomputable def coverTree186 : Cover.Tree Split :=
  .cert (certificate3716)

theorem tree5_4_ok : checkTree (spec 2 44) [] coverTree186 = true := by
  tree_decide

/-- The cell tree of the base pair 93, words [2, 47]. -/
noncomputable def coverTree187 : Cover.Tree Split :=
  .cert (certificate3717)

theorem tree5_5_ok : checkTree (spec 2 47) [] coverTree187 = true := by
  tree_decide

/-- The cell tree of the base pair 94, words [2, 48]. -/
noncomputable def coverTree188 : Cover.Tree Split :=
  .cert (certificate3718)

theorem tree5_6_ok : checkTree (spec 2 48) [] coverTree188 = true := by
  tree_decide

/-- The cell tree of the base pair 95, words [2, 49]. -/
noncomputable def coverTree189 : Cover.Tree Split :=
  .cert (certificate3719)

theorem tree5_7_ok : checkTree (spec 2 49) [] coverTree189 = true := by
  tree_decide

/-- The cell tree of the base pair 96, words [3, 5]. -/
noncomputable def coverTree190 : Cover.Tree Split :=
  .cert (certificate3720)

theorem tree5_8_ok : checkTree (spec 3 5) [] coverTree190 = true := by
  tree_decide

/-- The cell tree of the base pair 97, words [3, 6]. -/
noncomputable def coverTree191 : Cover.Tree Split :=
  .cert (certificate3721)

theorem tree5_9_ok : checkTree (spec 3 6) [] coverTree191 = true := by
  tree_decide

/-- The cell tree of the base pair 98, words [3, 7]. -/
noncomputable def coverTree192 : Cover.Tree Split :=
  .cert (certificate3722)

theorem tree5_10_ok : checkTree (spec 3 7) [] coverTree192 = true := by
  tree_decide

/-- The cell tree of the base pair 99, words [3, 9]. -/
noncomputable def coverTree193 : Cover.Tree Split :=
  .cert (certificate3723)

theorem tree5_11_ok : checkTree (spec 3 9) [] coverTree193 = true := by
  tree_decide

/-- The cell tree of the base pair 100, words [3, 10]. -/
noncomputable def coverTree194 : Cover.Tree Split :=
  .cert (certificate3724)

theorem tree5_12_ok : checkTree (spec 3 10) [] coverTree194 = true := by
  tree_decide

/-- The cell tree of the base pair 101, words [3, 11]. -/
noncomputable def coverTree195 : Cover.Tree Split :=
  .cert (certificate3725)

theorem tree5_13_ok : checkTree (spec 3 11) [] coverTree195 = true := by
  tree_decide

/-- The cell tree of the base pair 102, words [3, 13]. -/
noncomputable def coverTree196 : Cover.Tree Split :=
  .cert (certificate3726)

theorem tree5_14_ok : checkTree (spec 3 13) [] coverTree196 = true := by
  tree_decide

/-- The cell tree of the base pair 103, words [3, 14]. -/
noncomputable def coverTree197 : Cover.Tree Split :=
  .cert (certificate3727)

theorem tree5_15_ok : checkTree (spec 3 14) [] coverTree197 = true := by
  tree_decide

/-- The cell tree of the base pair 104, words [3, 16]. -/
noncomputable def coverTree198 : Cover.Tree Split :=
  .cert (certificate3728)

theorem tree5_16_ok : checkTree (spec 3 16) [] coverTree198 = true := by
  tree_decide

/-- The cell tree of the base pair 105, words [3, 19]. -/
noncomputable def coverTree199 : Cover.Tree Split :=
  .cert (certificate3729)

theorem tree5_17_ok : checkTree (spec 3 19) [] coverTree199 = true := by
  tree_decide

/-- The base pairs of chunk 5 with their trees. -/
noncomputable def chunk5 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((2, 39), coverTree182),
    ((2, 40), coverTree183),
    ((2, 42), coverTree184),
    ((2, 43), coverTree185),
    ((2, 44), coverTree186),
    ((2, 47), coverTree187),
    ((2, 48), coverTree188),
    ((2, 49), coverTree189),
    ((3, 5), coverTree190),
    ((3, 6), coverTree191),
    ((3, 7), coverTree192),
    ((3, 9), coverTree193),
    ((3, 10), coverTree194),
    ((3, 11), coverTree195),
    ((3, 13), coverTree196),
    ((3, 14), coverTree197),
    ((3, 16), coverTree198),
    ((3, 19), coverTree199)]

theorem chunk5_ok :
    chunk5.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk5, List.all_cons, List.all_nil, tree5_0_ok, tree5_1_ok, tree5_2_ok, tree5_3_ok,
      tree5_4_ok, tree5_5_ok, tree5_6_ok, tree5_7_ok, tree5_8_ok, tree5_9_ok, tree5_10_ok,
      tree5_11_ok, tree5_12_ok, tree5_13_ok, tree5_14_ok, tree5_15_ok, tree5_16_ok, tree5_17_ok,
      Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
