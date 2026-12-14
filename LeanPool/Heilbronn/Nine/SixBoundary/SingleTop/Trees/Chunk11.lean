/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 11

The cell trees of 13 base pairs (2440 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 212, words [6, 40]. -/
noncomputable def tree11_0 : Cover.Tree Split :=
  .cert (certificate3837)

theorem tree11_0_ok : checkTree (spec 6 40) [] tree11_0 = true := by
  tree_decide

/-- The cell tree of the base pair 213, words [6, 41]. -/
noncomputable def tree11_1 : Cover.Tree Split :=
  .node (.cut 4 (1 / 2)) [.cert (certificate3838), .cert (certificate3839)]

theorem tree11_1_ok : checkTree (spec 6 41) [] tree11_1 = true := by
  tree_decide

/-- The cell tree of the base pair 214, words [6, 42]. -/
noncomputable def tree11_2 : Cover.Tree Split :=
  .cert (certificate3840)

theorem tree11_2_ok : checkTree (spec 6 42) [] tree11_2 = true := by
  tree_decide

/-- The cell tree of the base pair 215, words [6, 43]. -/
noncomputable def tree11_3 : Cover.Tree Split :=
  .cert (certificate3841)

theorem tree11_3_ok : checkTree (spec 6 43) [] tree11_3 = true := by
  tree_decide

/-- The cell tree of the base pair 216, words [6, 44]. -/
noncomputable def tree11_4 : Cover.Tree Split :=
  .cert (certificate3842)

theorem tree11_4_ok : checkTree (spec 6 44) [] tree11_4 = true := by
  tree_decide

/-- The cell tree of the base pair 217, words [6, 45]. -/
noncomputable def tree11_5 : Cover.Tree Split :=
  .cert (certificate3843)

theorem tree11_5_ok : checkTree (spec 6 45) [] tree11_5 = true := by
  tree_decide

/-- The cell tree of the base pair 218, words [6, 46]. -/
noncomputable def tree11_6 : Cover.Tree Split :=
  .cert (certificate3844)

theorem tree11_6_ok : checkTree (spec 6 46) [] tree11_6 = true := by
  tree_decide

/-- The cell tree of the base pair 219, words [6, 47]. -/
noncomputable def tree11_7 : Cover.Tree Split :=
  .cert (certificate3845)

theorem tree11_7_ok : checkTree (spec 6 47) [] tree11_7 = true := by
  tree_decide

/-- The cell tree of the base pair 220, words [6, 48]. -/
noncomputable def tree11_8 : Cover.Tree Split :=
  .cert (certificate3846)

theorem tree11_8_ok : checkTree (spec 6 48) [] tree11_8 = true := by
  tree_decide

/-- The cell tree of the base pair 221, words [6, 49]. -/
noncomputable def tree11_9 : Cover.Tree Split :=
  .cert (certificate3847)

theorem tree11_9_ok : checkTree (spec 6 49) [] tree11_9 = true := by
  tree_decide

/-- The cell tree of the base pair 222, words [6, 50]. -/
noncomputable def tree11_10 : Cover.Tree Split :=
  .cert (certificate3848)

theorem tree11_10_ok : checkTree (spec 6 50) [] tree11_10 = true := by
  tree_decide

/-- The cell tree of the base pair 223, words [6, 51]. -/
noncomputable def tree11_11 : Cover.Tree Split :=
  .cert (certificate3849)

theorem tree11_11_ok : checkTree (spec 6 51) [] tree11_11 = true := by
  tree_decide

/-- The cell tree of the base pair 224, words [7, 12]. -/
noncomputable def tree11_12 : Cover.Tree Split :=
  .cert (certificate3850)

theorem tree11_12_ok : checkTree (spec 7 12) [] tree11_12 = true := by
  tree_decide

/-- The base pairs of chunk 11 with their trees. -/
noncomputable def chunk11 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((6, 40), tree11_0),
    ((6, 41), tree11_1),
    ((6, 42), tree11_2),
    ((6, 43), tree11_3),
    ((6, 44), tree11_4),
    ((6, 45), tree11_5),
    ((6, 46), tree11_6),
    ((6, 47), tree11_7),
    ((6, 48), tree11_8),
    ((6, 49), tree11_9),
    ((6, 50), tree11_10),
    ((6, 51), tree11_11),
    ((7, 12), tree11_12)]

theorem chunk11_ok :
    chunk11.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, tree11_0_ok, tree11_1_ok, tree11_2_ok,
      tree11_3_ok, tree11_4_ok, tree11_5_ok, tree11_6_ok, tree11_7_ok, tree11_8_ok, tree11_9_ok,
      tree11_10_ok, tree11_11_ok, tree11_12_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
