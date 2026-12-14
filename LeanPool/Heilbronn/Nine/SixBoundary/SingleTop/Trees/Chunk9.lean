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

/-! # Single-top cover, chunk 9

The cell trees of 17 base pairs (2499 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 182, words [5, 41]. -/
noncomputable def coverTree329 : Cover.Tree Split :=
  .cert (certificate3806)

theorem tree9_0_ok : checkTree (spec 5 41) [] coverTree329 = true := by
  tree_decide

/-- The cell tree of the base pair 183, words [5, 42]. -/
noncomputable def coverTree330 : Cover.Tree Split :=
  .cert (certificate3807)

theorem tree9_1_ok : checkTree (spec 5 42) [] coverTree330 = true := by
  tree_decide

/-- The cell tree of the base pair 184, words [5, 43]. -/
noncomputable def coverTree331 : Cover.Tree Split :=
  .cert (certificate3808)

theorem tree9_2_ok : checkTree (spec 5 43) [] coverTree331 = true := by
  tree_decide

/-- The cell tree of the base pair 185, words [5, 44]. -/
noncomputable def coverTree332 : Cover.Tree Split :=
  .cert (certificate3809)

theorem tree9_3_ok : checkTree (spec 5 44) [] coverTree332 = true := by
  tree_decide

/-- The cell tree of the base pair 186, words [5, 45]. -/
noncomputable def coverTree333 : Cover.Tree Split :=
  .cert (certificate3810)

theorem tree9_4_ok : checkTree (spec 5 45) [] coverTree333 = true := by
  tree_decide

/-- The cell tree of the base pair 187, words [5, 46]. -/
noncomputable def coverTree334 : Cover.Tree Split :=
  .cert (certificate3811)

theorem tree9_5_ok : checkTree (spec 5 46) [] coverTree334 = true := by
  tree_decide

/-- The cell tree of the base pair 188, words [5, 47]. -/
noncomputable def coverTree335 : Cover.Tree Split :=
  .cert (certificate3812)

theorem tree9_6_ok : checkTree (spec 5 47) [] coverTree335 = true := by
  tree_decide

/-- The cell tree of the base pair 189, words [5, 48]. -/
noncomputable def coverTree336 : Cover.Tree Split :=
  .cert (certificate3813)

theorem tree9_7_ok : checkTree (spec 5 48) [] coverTree336 = true := by
  tree_decide

/-- The cell tree of the base pair 190, words [5, 49]. -/
noncomputable def coverTree337 : Cover.Tree Split :=
  .cert (certificate3814)

theorem tree9_8_ok : checkTree (spec 5 49) [] coverTree337 = true := by
  tree_decide

/-- The cell tree of the base pair 191, words [5, 50]. -/
noncomputable def coverTree338 : Cover.Tree Split :=
  .cert (certificate3815)

theorem tree9_9_ok : checkTree (spec 5 50) [] coverTree338 = true := by
  tree_decide

/-- The cell tree of the base pair 192, words [5, 51]. -/
noncomputable def coverTree339 : Cover.Tree Split :=
  .cert (certificate3816)

theorem tree9_10_ok : checkTree (spec 5 51) [] coverTree339 = true := by
  tree_decide

/-- The cell tree of the base pair 193, words [6, 11]. -/
noncomputable def coverTree340 : Cover.Tree Split :=
  .cert (certificate3817)

theorem tree9_11_ok : checkTree (spec 6 11) [] coverTree340 = true := by
  tree_decide

/-- The cell tree of the base pair 194, words [6, 12]. -/
noncomputable def coverTree341 : Cover.Tree Split :=
  .cert (certificate3818)

theorem tree9_12_ok : checkTree (spec 6 12) [] coverTree341 = true := by
  tree_decide

/-- The cell tree of the base pair 195, words [6, 14]. -/
noncomputable def coverTree342 : Cover.Tree Split :=
  .cert (certificate3819)

theorem tree9_13_ok : checkTree (spec 6 14) [] coverTree342 = true := by
  tree_decide

/-- The cell tree of the base pair 196, words [6, 15]. -/
noncomputable def coverTree343 : Cover.Tree Split :=
  .node (.tri 0 7 8) [.cert (certificate3820), .cert (certificate3821)]

theorem tree9_14_ok : checkTree (spec 6 15) [] coverTree343 = true := by
  tree_decide

/-- The cell tree of the base pair 197, words [6, 16]. -/
noncomputable def coverTree344 : Cover.Tree Split :=
  .cert (certificate3822)

theorem tree9_15_ok : checkTree (spec 6 16) [] coverTree344 = true := by
  tree_decide

/-- The cell tree of the base pair 198, words [6, 17]. -/
noncomputable def coverTree345 : Cover.Tree Split :=
  .cert (certificate3823)

theorem tree9_16_ok : checkTree (spec 6 17) [] coverTree345 = true := by
  tree_decide

/-- The base pairs of chunk 9 with their trees. -/
noncomputable def chunk9 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((5, 41), coverTree329),
    ((5, 42), coverTree330),
    ((5, 43), coverTree331),
    ((5, 44), coverTree332),
    ((5, 45), coverTree333),
    ((5, 46), coverTree334),
    ((5, 47), coverTree335),
    ((5, 48), coverTree336),
    ((5, 49), coverTree337),
    ((5, 50), coverTree338),
    ((5, 51), coverTree339),
    ((6, 11), coverTree340),
    ((6, 12), coverTree341),
    ((6, 14), coverTree342),
    ((6, 15), coverTree343),
    ((6, 16), coverTree344),
    ((6, 17), coverTree345)]

theorem chunk9_ok :
    chunk9.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk9, List.all_cons, List.all_nil, tree9_0_ok, tree9_1_ok, tree9_2_ok, tree9_3_ok,
      tree9_4_ok, tree9_5_ok, tree9_6_ok, tree9_7_ok, tree9_8_ok, tree9_9_ok, tree9_10_ok,
      tree9_11_ok, tree9_12_ok, tree9_13_ok, tree9_14_ok, tree9_15_ok, tree9_16_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
