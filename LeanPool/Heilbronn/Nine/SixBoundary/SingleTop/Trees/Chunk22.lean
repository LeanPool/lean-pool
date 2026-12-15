/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block24

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 22

The cell trees of 21 base pairs (2334 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 400, words [13, 16]. -/
noncomputable def coverTree612 : Cover.Tree Split :=
  .cert (certificate4033)

theorem tree22_0_ok : checkTree (spec 13 16) [] coverTree612 = true := by
  tree_decide

/-- The cell tree of the base pair 401, words [13, 17]. -/
noncomputable def coverTree613 : Cover.Tree Split :=
  .cert (certificate4034)

theorem tree22_1_ok : checkTree (spec 13 17) [] coverTree613 = true := by
  tree_decide

/-- The cell tree of the base pair 402, words [13, 18]. -/
noncomputable def coverTree614 : Cover.Tree Split :=
  .cert (certificate4035)

theorem tree22_2_ok : checkTree (spec 13 18) [] coverTree614 = true := by
  tree_decide

/-- The cell tree of the base pair 403, words [13, 23]. -/
noncomputable def coverTree615 : Cover.Tree Split :=
  .cert (certificate4036)

theorem tree22_3_ok : checkTree (spec 13 23) [] coverTree615 = true := by
  tree_decide

/-- The cell tree of the base pair 404, words [13, 24]. -/
noncomputable def coverTree616 : Cover.Tree Split :=
  .cert (certificate4037)

theorem tree22_4_ok : checkTree (spec 13 24) [] coverTree616 = true := by
  tree_decide

/-- The cell tree of the base pair 405, words [13, 25]. -/
noncomputable def coverTree617 : Cover.Tree Split :=
  .cert (certificate4038)

theorem tree22_5_ok : checkTree (spec 13 25) [] coverTree617 = true := by
  tree_decide

/-- The cell tree of the base pair 406, words [13, 28]. -/
noncomputable def coverTree618 : Cover.Tree Split :=
  .cert (certificate4039)

theorem tree22_6_ok : checkTree (spec 13 28) [] coverTree618 = true := by
  tree_decide

/-- The cell tree of the base pair 407, words [13, 29]. -/
noncomputable def coverTree619 : Cover.Tree Split :=
  .cert (certificate4040)

theorem tree22_7_ok : checkTree (spec 13 29) [] coverTree619 = true := by
  tree_decide

/-- The cell tree of the base pair 408, words [13, 30]. -/
noncomputable def coverTree620 : Cover.Tree Split :=
  .cert (certificate4041)

theorem tree22_8_ok : checkTree (spec 13 30) [] coverTree620 = true := by
  tree_decide

/-- The cell tree of the base pair 409, words [13, 31]. -/
noncomputable def coverTree621 : Cover.Tree Split :=
  .cert (certificate4042)

theorem tree22_9_ok : checkTree (spec 13 31) [] coverTree621 = true := by
  tree_decide

/-- The cell tree of the base pair 410, words [13, 32]. -/
noncomputable def coverTree622 : Cover.Tree Split :=
  .cert (certificate4043)

theorem tree22_10_ok : checkTree (spec 13 32) [] coverTree622 = true := by
  tree_decide

/-- The cell tree of the base pair 411, words [13, 33]. -/
noncomputable def coverTree623 : Cover.Tree Split :=
  .cert (certificate4044)

theorem tree22_11_ok : checkTree (spec 13 33) [] coverTree623 = true := by
  tree_decide

/-- The cell tree of the base pair 412, words [13, 34]. -/
noncomputable def coverTree624 : Cover.Tree Split :=
  .cert (certificate4045)

theorem tree22_12_ok : checkTree (spec 13 34) [] coverTree624 = true := by
  tree_decide

/-- The cell tree of the base pair 413, words [13, 38]. -/
noncomputable def coverTree625 : Cover.Tree Split :=
  .cert (certificate4046)

theorem tree22_13_ok : checkTree (spec 13 38) [] coverTree625 = true := by
  tree_decide

/-- The cell tree of the base pair 414, words [13, 39]. -/
noncomputable def coverTree626 : Cover.Tree Split :=
  .cert (certificate4047)

theorem tree22_14_ok : checkTree (spec 13 39) [] coverTree626 = true := by
  tree_decide

/-- The cell tree of the base pair 415, words [13, 40]. -/
noncomputable def coverTree627 : Cover.Tree Split :=
  .cert (certificate4048)

theorem tree22_15_ok : checkTree (spec 13 40) [] coverTree627 = true := by
  tree_decide

/-- The cell tree of the base pair 416, words [13, 41]. -/
noncomputable def coverTree628 : Cover.Tree Split :=
  .cert (certificate4049)

theorem tree22_16_ok : checkTree (spec 13 41) [] coverTree628 = true := by
  tree_decide

/-- The cell tree of the base pair 417, words [13, 42]. -/
noncomputable def coverTree629 : Cover.Tree Split :=
  .cert (certificate4050)

theorem tree22_17_ok : checkTree (spec 13 42) [] coverTree629 = true := by
  tree_decide

/-- The cell tree of the base pair 418, words [13, 43]. -/
noncomputable def coverTree630 : Cover.Tree Split :=
  .cert (certificate4051)

theorem tree22_18_ok : checkTree (spec 13 43) [] coverTree630 = true := by
  tree_decide

/-- The cell tree of the base pair 419, words [13, 44]. -/
noncomputable def coverTree631 : Cover.Tree Split :=
  .cert (certificate4052)

theorem tree22_19_ok : checkTree (spec 13 44) [] coverTree631 = true := by
  tree_decide

/-- The cell tree of the base pair 420, words [13, 45]. -/
noncomputable def coverTree632 : Cover.Tree Split :=
  .cert (certificate4053)

theorem tree22_20_ok : checkTree (spec 13 45) [] coverTree632 = true := by
  tree_decide

/-- The base pairs of chunk 22 with their trees. -/
noncomputable def chunk22 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((13, 16), coverTree612),
    ((13, 17), coverTree613),
    ((13, 18), coverTree614),
    ((13, 23), coverTree615),
    ((13, 24), coverTree616),
    ((13, 25), coverTree617),
    ((13, 28), coverTree618),
    ((13, 29), coverTree619),
    ((13, 30), coverTree620),
    ((13, 31), coverTree621),
    ((13, 32), coverTree622),
    ((13, 33), coverTree623),
    ((13, 34), coverTree624),
    ((13, 38), coverTree625),
    ((13, 39), coverTree626),
    ((13, 40), coverTree627),
    ((13, 41), coverTree628),
    ((13, 42), coverTree629),
    ((13, 43), coverTree630),
    ((13, 44), coverTree631),
    ((13, 45), coverTree632)]

theorem chunk22_ok :
    chunk22.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, tree22_0_ok, tree22_1_ok, tree22_2_ok,
      tree22_3_ok, tree22_4_ok, tree22_5_ok, tree22_6_ok, tree22_7_ok, tree22_8_ok, tree22_9_ok,
      tree22_10_ok, tree22_11_ok, tree22_12_ok, tree22_13_ok, tree22_14_ok, tree22_15_ok,
      tree22_16_ok, tree22_17_ok, tree22_18_ok, tree22_19_ok, tree22_20_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
