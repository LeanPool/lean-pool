/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree22_0 : Cover.Tree Split :=
  .cert (certificate4033)

theorem tree22_0_ok : checkTree (spec 13 16) [] tree22_0 = true := by
  tree_decide

/-- The cell tree of the base pair 401, words [13, 17]. -/
noncomputable def tree22_1 : Cover.Tree Split :=
  .cert (certificate4034)

theorem tree22_1_ok : checkTree (spec 13 17) [] tree22_1 = true := by
  tree_decide

/-- The cell tree of the base pair 402, words [13, 18]. -/
noncomputable def tree22_2 : Cover.Tree Split :=
  .cert (certificate4035)

theorem tree22_2_ok : checkTree (spec 13 18) [] tree22_2 = true := by
  tree_decide

/-- The cell tree of the base pair 403, words [13, 23]. -/
noncomputable def tree22_3 : Cover.Tree Split :=
  .cert (certificate4036)

theorem tree22_3_ok : checkTree (spec 13 23) [] tree22_3 = true := by
  tree_decide

/-- The cell tree of the base pair 404, words [13, 24]. -/
noncomputable def tree22_4 : Cover.Tree Split :=
  .cert (certificate4037)

theorem tree22_4_ok : checkTree (spec 13 24) [] tree22_4 = true := by
  tree_decide

/-- The cell tree of the base pair 405, words [13, 25]. -/
noncomputable def tree22_5 : Cover.Tree Split :=
  .cert (certificate4038)

theorem tree22_5_ok : checkTree (spec 13 25) [] tree22_5 = true := by
  tree_decide

/-- The cell tree of the base pair 406, words [13, 28]. -/
noncomputable def tree22_6 : Cover.Tree Split :=
  .cert (certificate4039)

theorem tree22_6_ok : checkTree (spec 13 28) [] tree22_6 = true := by
  tree_decide

/-- The cell tree of the base pair 407, words [13, 29]. -/
noncomputable def tree22_7 : Cover.Tree Split :=
  .cert (certificate4040)

theorem tree22_7_ok : checkTree (spec 13 29) [] tree22_7 = true := by
  tree_decide

/-- The cell tree of the base pair 408, words [13, 30]. -/
noncomputable def tree22_8 : Cover.Tree Split :=
  .cert (certificate4041)

theorem tree22_8_ok : checkTree (spec 13 30) [] tree22_8 = true := by
  tree_decide

/-- The cell tree of the base pair 409, words [13, 31]. -/
noncomputable def tree22_9 : Cover.Tree Split :=
  .cert (certificate4042)

theorem tree22_9_ok : checkTree (spec 13 31) [] tree22_9 = true := by
  tree_decide

/-- The cell tree of the base pair 410, words [13, 32]. -/
noncomputable def tree22_10 : Cover.Tree Split :=
  .cert (certificate4043)

theorem tree22_10_ok : checkTree (spec 13 32) [] tree22_10 = true := by
  tree_decide

/-- The cell tree of the base pair 411, words [13, 33]. -/
noncomputable def tree22_11 : Cover.Tree Split :=
  .cert (certificate4044)

theorem tree22_11_ok : checkTree (spec 13 33) [] tree22_11 = true := by
  tree_decide

/-- The cell tree of the base pair 412, words [13, 34]. -/
noncomputable def tree22_12 : Cover.Tree Split :=
  .cert (certificate4045)

theorem tree22_12_ok : checkTree (spec 13 34) [] tree22_12 = true := by
  tree_decide

/-- The cell tree of the base pair 413, words [13, 38]. -/
noncomputable def tree22_13 : Cover.Tree Split :=
  .cert (certificate4046)

theorem tree22_13_ok : checkTree (spec 13 38) [] tree22_13 = true := by
  tree_decide

/-- The cell tree of the base pair 414, words [13, 39]. -/
noncomputable def tree22_14 : Cover.Tree Split :=
  .cert (certificate4047)

theorem tree22_14_ok : checkTree (spec 13 39) [] tree22_14 = true := by
  tree_decide

/-- The cell tree of the base pair 415, words [13, 40]. -/
noncomputable def tree22_15 : Cover.Tree Split :=
  .cert (certificate4048)

theorem tree22_15_ok : checkTree (spec 13 40) [] tree22_15 = true := by
  tree_decide

/-- The cell tree of the base pair 416, words [13, 41]. -/
noncomputable def tree22_16 : Cover.Tree Split :=
  .cert (certificate4049)

theorem tree22_16_ok : checkTree (spec 13 41) [] tree22_16 = true := by
  tree_decide

/-- The cell tree of the base pair 417, words [13, 42]. -/
noncomputable def tree22_17 : Cover.Tree Split :=
  .cert (certificate4050)

theorem tree22_17_ok : checkTree (spec 13 42) [] tree22_17 = true := by
  tree_decide

/-- The cell tree of the base pair 418, words [13, 43]. -/
noncomputable def tree22_18 : Cover.Tree Split :=
  .cert (certificate4051)

theorem tree22_18_ok : checkTree (spec 13 43) [] tree22_18 = true := by
  tree_decide

/-- The cell tree of the base pair 419, words [13, 44]. -/
noncomputable def tree22_19 : Cover.Tree Split :=
  .cert (certificate4052)

theorem tree22_19_ok : checkTree (spec 13 44) [] tree22_19 = true := by
  tree_decide

/-- The cell tree of the base pair 420, words [13, 45]. -/
noncomputable def tree22_20 : Cover.Tree Split :=
  .cert (certificate4053)

theorem tree22_20_ok : checkTree (spec 13 45) [] tree22_20 = true := by
  tree_decide

/-- The base pairs of chunk 22 with their trees. -/
noncomputable def chunk22 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((13, 16), tree22_0),
    ((13, 17), tree22_1),
    ((13, 18), tree22_2),
    ((13, 23), tree22_3),
    ((13, 24), tree22_4),
    ((13, 25), tree22_5),
    ((13, 28), tree22_6),
    ((13, 29), tree22_7),
    ((13, 30), tree22_8),
    ((13, 31), tree22_9),
    ((13, 32), tree22_10),
    ((13, 33), tree22_11),
    ((13, 34), tree22_12),
    ((13, 38), tree22_13),
    ((13, 39), tree22_14),
    ((13, 40), tree22_15),
    ((13, 41), tree22_16),
    ((13, 42), tree22_17),
    ((13, 43), tree22_18),
    ((13, 44), tree22_19),
    ((13, 45), tree22_20)]

theorem chunk22_ok :
    chunk22.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, tree22_0_ok, tree22_1_ok, tree22_2_ok,
      tree22_3_ok, tree22_4_ok, tree22_5_ok, tree22_6_ok, tree22_7_ok, tree22_8_ok, tree22_9_ok,
      tree22_10_ok, tree22_11_ok, tree22_12_ok, tree22_13_ok, tree22_14_ok, tree22_15_ok,
      tree22_16_ok, tree22_17_ok, tree22_18_ok, tree22_19_ok, tree22_20_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
