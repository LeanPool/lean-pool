/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block22

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 9

The cell trees of 17 base pairs (2499 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 182, words [5, 41]. -/
noncomputable def tree9_0 : Cover.Tree Split :=
  .cert (certificate3806)

theorem tree9_0_ok : checkTree (spec 5 41) [] tree9_0 = true := by
  tree_decide

/-- The cell tree of the base pair 183, words [5, 42]. -/
noncomputable def tree9_1 : Cover.Tree Split :=
  .cert (certificate3807)

theorem tree9_1_ok : checkTree (spec 5 42) [] tree9_1 = true := by
  tree_decide

/-- The cell tree of the base pair 184, words [5, 43]. -/
noncomputable def tree9_2 : Cover.Tree Split :=
  .cert (certificate3808)

theorem tree9_2_ok : checkTree (spec 5 43) [] tree9_2 = true := by
  tree_decide

/-- The cell tree of the base pair 185, words [5, 44]. -/
noncomputable def tree9_3 : Cover.Tree Split :=
  .cert (certificate3809)

theorem tree9_3_ok : checkTree (spec 5 44) [] tree9_3 = true := by
  tree_decide

/-- The cell tree of the base pair 186, words [5, 45]. -/
noncomputable def tree9_4 : Cover.Tree Split :=
  .cert (certificate3810)

theorem tree9_4_ok : checkTree (spec 5 45) [] tree9_4 = true := by
  tree_decide

/-- The cell tree of the base pair 187, words [5, 46]. -/
noncomputable def tree9_5 : Cover.Tree Split :=
  .cert (certificate3811)

theorem tree9_5_ok : checkTree (spec 5 46) [] tree9_5 = true := by
  tree_decide

/-- The cell tree of the base pair 188, words [5, 47]. -/
noncomputable def tree9_6 : Cover.Tree Split :=
  .cert (certificate3812)

theorem tree9_6_ok : checkTree (spec 5 47) [] tree9_6 = true := by
  tree_decide

/-- The cell tree of the base pair 189, words [5, 48]. -/
noncomputable def tree9_7 : Cover.Tree Split :=
  .cert (certificate3813)

theorem tree9_7_ok : checkTree (spec 5 48) [] tree9_7 = true := by
  tree_decide

/-- The cell tree of the base pair 190, words [5, 49]. -/
noncomputable def tree9_8 : Cover.Tree Split :=
  .cert (certificate3814)

theorem tree9_8_ok : checkTree (spec 5 49) [] tree9_8 = true := by
  tree_decide

/-- The cell tree of the base pair 191, words [5, 50]. -/
noncomputable def tree9_9 : Cover.Tree Split :=
  .cert (certificate3815)

theorem tree9_9_ok : checkTree (spec 5 50) [] tree9_9 = true := by
  tree_decide

/-- The cell tree of the base pair 192, words [5, 51]. -/
noncomputable def tree9_10 : Cover.Tree Split :=
  .cert (certificate3816)

theorem tree9_10_ok : checkTree (spec 5 51) [] tree9_10 = true := by
  tree_decide

/-- The cell tree of the base pair 193, words [6, 11]. -/
noncomputable def tree9_11 : Cover.Tree Split :=
  .cert (certificate3817)

theorem tree9_11_ok : checkTree (spec 6 11) [] tree9_11 = true := by
  tree_decide

/-- The cell tree of the base pair 194, words [6, 12]. -/
noncomputable def tree9_12 : Cover.Tree Split :=
  .cert (certificate3818)

theorem tree9_12_ok : checkTree (spec 6 12) [] tree9_12 = true := by
  tree_decide

/-- The cell tree of the base pair 195, words [6, 14]. -/
noncomputable def tree9_13 : Cover.Tree Split :=
  .cert (certificate3819)

theorem tree9_13_ok : checkTree (spec 6 14) [] tree9_13 = true := by
  tree_decide

/-- The cell tree of the base pair 196, words [6, 15]. -/
noncomputable def tree9_14 : Cover.Tree Split :=
  .node (.tri 0 7 8) [.cert (certificate3820), .cert (certificate3821)]

theorem tree9_14_ok : checkTree (spec 6 15) [] tree9_14 = true := by
  tree_decide

/-- The cell tree of the base pair 197, words [6, 16]. -/
noncomputable def tree9_15 : Cover.Tree Split :=
  .cert (certificate3822)

theorem tree9_15_ok : checkTree (spec 6 16) [] tree9_15 = true := by
  tree_decide

/-- The cell tree of the base pair 198, words [6, 17]. -/
noncomputable def tree9_16 : Cover.Tree Split :=
  .cert (certificate3823)

theorem tree9_16_ok : checkTree (spec 6 17) [] tree9_16 = true := by
  tree_decide

/-- The base pairs of chunk 9 with their trees. -/
noncomputable def chunk9 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((5, 41), tree9_0),
    ((5, 42), tree9_1),
    ((5, 43), tree9_2),
    ((5, 44), tree9_3),
    ((5, 45), tree9_4),
    ((5, 46), tree9_5),
    ((5, 47), tree9_6),
    ((5, 48), tree9_7),
    ((5, 49), tree9_8),
    ((5, 50), tree9_9),
    ((5, 51), tree9_10),
    ((6, 11), tree9_11),
    ((6, 12), tree9_12),
    ((6, 14), tree9_13),
    ((6, 15), tree9_14),
    ((6, 16), tree9_15),
    ((6, 17), tree9_16)]

theorem chunk9_ok :
    chunk9.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk9, List.all_cons, List.all_nil, tree9_0_ok, tree9_1_ok, tree9_2_ok, tree9_3_ok,
      tree9_4_ok, tree9_5_ok, tree9_6_ok, tree9_7_ok, tree9_8_ok, tree9_9_ok, tree9_10_ok,
      tree9_11_ok, tree9_12_ok, tree9_13_ok, tree9_14_ok, tree9_15_ok, tree9_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
