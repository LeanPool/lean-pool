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

/-! # Single-top cover, chunk 11

The cell trees of 13 base pairs (2440 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 212, words [6, 40]. -/
noncomputable def coverTree391 : Cover.Tree Split :=
  .cert (certificate3837)

theorem tree11_0_ok : checkTree (spec 6 40) [] coverTree391 = true := by
  tree_decide

/-- The cell tree of the base pair 213, words [6, 41]. -/
noncomputable def coverTree392 : Cover.Tree Split :=
  .node (.cut 4 (1 / 2)) [.cert (certificate3838), .cert (certificate3839)]

theorem tree11_1_ok : checkTree (spec 6 41) [] coverTree392 = true := by
  tree_decide

/-- The cell tree of the base pair 214, words [6, 42]. -/
noncomputable def coverTree393 : Cover.Tree Split :=
  .cert (certificate3840)

theorem tree11_2_ok : checkTree (spec 6 42) [] coverTree393 = true := by
  tree_decide

/-- The cell tree of the base pair 215, words [6, 43]. -/
noncomputable def coverTree394 : Cover.Tree Split :=
  .cert (certificate3841)

theorem tree11_3_ok : checkTree (spec 6 43) [] coverTree394 = true := by
  tree_decide

/-- The cell tree of the base pair 216, words [6, 44]. -/
noncomputable def coverTree395 : Cover.Tree Split :=
  .cert (certificate3842)

theorem tree11_4_ok : checkTree (spec 6 44) [] coverTree395 = true := by
  tree_decide

/-- The cell tree of the base pair 217, words [6, 45]. -/
noncomputable def coverTree396 : Cover.Tree Split :=
  .cert (certificate3843)

theorem tree11_5_ok : checkTree (spec 6 45) [] coverTree396 = true := by
  tree_decide

/-- The cell tree of the base pair 218, words [6, 46]. -/
noncomputable def coverTree397 : Cover.Tree Split :=
  .cert (certificate3844)

theorem tree11_6_ok : checkTree (spec 6 46) [] coverTree397 = true := by
  tree_decide

/-- The cell tree of the base pair 219, words [6, 47]. -/
noncomputable def coverTree398 : Cover.Tree Split :=
  .cert (certificate3845)

theorem tree11_7_ok : checkTree (spec 6 47) [] coverTree398 = true := by
  tree_decide

/-- The cell tree of the base pair 220, words [6, 48]. -/
noncomputable def coverTree399 : Cover.Tree Split :=
  .cert (certificate3846)

theorem tree11_8_ok : checkTree (spec 6 48) [] coverTree399 = true := by
  tree_decide

/-- The cell tree of the base pair 221, words [6, 49]. -/
noncomputable def coverTree400 : Cover.Tree Split :=
  .cert (certificate3847)

theorem tree11_9_ok : checkTree (spec 6 49) [] coverTree400 = true := by
  tree_decide

/-- The cell tree of the base pair 222, words [6, 50]. -/
noncomputable def coverTree401 : Cover.Tree Split :=
  .cert (certificate3848)

theorem tree11_10_ok : checkTree (spec 6 50) [] coverTree401 = true := by
  tree_decide

/-- The cell tree of the base pair 223, words [6, 51]. -/
noncomputable def coverTree402 : Cover.Tree Split :=
  .cert (certificate3849)

theorem tree11_11_ok : checkTree (spec 6 51) [] coverTree402 = true := by
  tree_decide

/-- The cell tree of the base pair 224, words [7, 12]. -/
noncomputable def coverTree403 : Cover.Tree Split :=
  .cert (certificate3850)

theorem tree11_12_ok : checkTree (spec 7 12) [] coverTree403 = true := by
  tree_decide

/-- The base pairs of chunk 11 with their trees. -/
noncomputable def chunk11 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((6, 40), coverTree391),
    ((6, 41), coverTree392),
    ((6, 42), coverTree393),
    ((6, 43), coverTree394),
    ((6, 44), coverTree395),
    ((6, 45), coverTree396),
    ((6, 46), coverTree397),
    ((6, 47), coverTree398),
    ((6, 48), coverTree399),
    ((6, 49), coverTree400),
    ((6, 50), coverTree401),
    ((6, 51), coverTree402),
    ((7, 12), coverTree403)]

theorem chunk11_ok :
    chunk11.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, tree11_0_ok, tree11_1_ok, tree11_2_ok,
      tree11_3_ok, tree11_4_ok, tree11_5_ok, tree11_6_ok, tree11_7_ok, tree11_8_ok, tree11_9_ok,
      tree11_10_ok, tree11_11_ok, tree11_12_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
