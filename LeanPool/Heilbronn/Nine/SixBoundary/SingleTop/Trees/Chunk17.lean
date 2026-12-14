/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block23

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-top cover, chunk 17

The cell trees of 24 base pairs (2476 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 297, words [9, 34]. -/
noncomputable def tree17_0 : Cover.Tree Split :=
  .cert (certificate3930)

theorem tree17_0_ok : checkTree (spec 9 34) [] tree17_0 = true := by
  tree_decide

/-- The cell tree of the base pair 298, words [9, 38]. -/
noncomputable def tree17_1 : Cover.Tree Split :=
  .cert (certificate3931)

theorem tree17_1_ok : checkTree (spec 9 38) [] tree17_1 = true := by
  tree_decide

/-- The cell tree of the base pair 299, words [9, 39]. -/
noncomputable def tree17_2 : Cover.Tree Split :=
  .cert (certificate3932)

theorem tree17_2_ok : checkTree (spec 9 39) [] tree17_2 = true := by
  tree_decide

/-- The cell tree of the base pair 300, words [9, 40]. -/
noncomputable def tree17_3 : Cover.Tree Split :=
  .cert (certificate3933)

theorem tree17_3_ok : checkTree (spec 9 40) [] tree17_3 = true := by
  tree_decide

/-- The cell tree of the base pair 301, words [9, 41]. -/
noncomputable def tree17_4 : Cover.Tree Split :=
  .cert (certificate3934)

theorem tree17_4_ok : checkTree (spec 9 41) [] tree17_4 = true := by
  tree_decide

/-- The cell tree of the base pair 302, words [9, 42]. -/
noncomputable def tree17_5 : Cover.Tree Split :=
  .cert (certificate3935)

theorem tree17_5_ok : checkTree (spec 9 42) [] tree17_5 = true := by
  tree_decide

/-- The cell tree of the base pair 303, words [9, 43]. -/
noncomputable def tree17_6 : Cover.Tree Split :=
  .cert (certificate3936)

theorem tree17_6_ok : checkTree (spec 9 43) [] tree17_6 = true := by
  tree_decide

/-- The cell tree of the base pair 304, words [9, 44]. -/
noncomputable def tree17_7 : Cover.Tree Split :=
  .cert (certificate3937)

theorem tree17_7_ok : checkTree (spec 9 44) [] tree17_7 = true := by
  tree_decide

/-- The cell tree of the base pair 305, words [9, 45]. -/
noncomputable def tree17_8 : Cover.Tree Split :=
  .cert (certificate3938)

theorem tree17_8_ok : checkTree (spec 9 45) [] tree17_8 = true := by
  tree_decide

/-- The cell tree of the base pair 306, words [9, 46]. -/
noncomputable def tree17_9 : Cover.Tree Split :=
  .cert (certificate3939)

theorem tree17_9_ok : checkTree (spec 9 46) [] tree17_9 = true := by
  tree_decide

/-- The cell tree of the base pair 307, words [9, 47]. -/
noncomputable def tree17_10 : Cover.Tree Split :=
  .cert (certificate3940)

theorem tree17_10_ok : checkTree (spec 9 47) [] tree17_10 = true := by
  tree_decide

/-- The cell tree of the base pair 308, words [9, 48]. -/
noncomputable def tree17_11 : Cover.Tree Split :=
  .cert (certificate3941)

theorem tree17_11_ok : checkTree (spec 9 48) [] tree17_11 = true := by
  tree_decide

/-- The cell tree of the base pair 309, words [9, 49]. -/
noncomputable def tree17_12 : Cover.Tree Split :=
  .cert (certificate3942)

theorem tree17_12_ok : checkTree (spec 9 49) [] tree17_12 = true := by
  tree_decide

/-- The cell tree of the base pair 310, words [9, 50]. -/
noncomputable def tree17_13 : Cover.Tree Split :=
  .cert (certificate3943)

theorem tree17_13_ok : checkTree (spec 9 50) [] tree17_13 = true := by
  tree_decide

/-- The cell tree of the base pair 311, words [9, 51]. -/
noncomputable def tree17_14 : Cover.Tree Split :=
  .cert (certificate3944)

theorem tree17_14_ok : checkTree (spec 9 51) [] tree17_14 = true := by
  tree_decide

/-- The cell tree of the base pair 312, words [10, 11]. -/
noncomputable def tree17_15 : Cover.Tree Split :=
  .cert (certificate3945)

theorem tree17_15_ok : checkTree (spec 10 11) [] tree17_15 = true := by
  tree_decide

/-- The cell tree of the base pair 313, words [10, 12]. -/
noncomputable def tree17_16 : Cover.Tree Split :=
  .cert (certificate3946)

theorem tree17_16_ok : checkTree (spec 10 12) [] tree17_16 = true := by
  tree_decide

/-- The cell tree of the base pair 314, words [10, 14]. -/
noncomputable def tree17_17 : Cover.Tree Split :=
  .cert (certificate3947)

theorem tree17_17_ok : checkTree (spec 10 14) [] tree17_17 = true := by
  tree_decide

/-- The cell tree of the base pair 315, words [10, 15]. -/
noncomputable def tree17_18 : Cover.Tree Split :=
  .cert (certificate3948)

theorem tree17_18_ok : checkTree (spec 10 15) [] tree17_18 = true := by
  tree_decide

/-- The cell tree of the base pair 316, words [10, 16]. -/
noncomputable def tree17_19 : Cover.Tree Split :=
  .cert (certificate3949)

theorem tree17_19_ok : checkTree (spec 10 16) [] tree17_19 = true := by
  tree_decide

/-- The cell tree of the base pair 317, words [10, 17]. -/
noncomputable def tree17_20 : Cover.Tree Split :=
  .cert (certificate3950)

theorem tree17_20_ok : checkTree (spec 10 17) [] tree17_20 = true := by
  tree_decide

/-- The cell tree of the base pair 318, words [10, 18]. -/
noncomputable def tree17_21 : Cover.Tree Split :=
  .cert (certificate3951)

theorem tree17_21_ok : checkTree (spec 10 18) [] tree17_21 = true := by
  tree_decide

/-- The cell tree of the base pair 319, words [10, 23]. -/
noncomputable def tree17_22 : Cover.Tree Split :=
  .cert (certificate3952)

theorem tree17_22_ok : checkTree (spec 10 23) [] tree17_22 = true := by
  tree_decide

/-- The cell tree of the base pair 320, words [10, 24]. -/
noncomputable def tree17_23 : Cover.Tree Split :=
  .cert (certificate3953)

theorem tree17_23_ok : checkTree (spec 10 24) [] tree17_23 = true := by
  tree_decide

/-- The base pairs of chunk 17 with their trees. -/
noncomputable def chunk17 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((9, 34), tree17_0),
    ((9, 38), tree17_1),
    ((9, 39), tree17_2),
    ((9, 40), tree17_3),
    ((9, 41), tree17_4),
    ((9, 42), tree17_5),
    ((9, 43), tree17_6),
    ((9, 44), tree17_7),
    ((9, 45), tree17_8),
    ((9, 46), tree17_9),
    ((9, 47), tree17_10),
    ((9, 48), tree17_11),
    ((9, 49), tree17_12),
    ((9, 50), tree17_13),
    ((9, 51), tree17_14),
    ((10, 11), tree17_15),
    ((10, 12), tree17_16),
    ((10, 14), tree17_17),
    ((10, 15), tree17_18),
    ((10, 16), tree17_19),
    ((10, 17), tree17_20),
    ((10, 18), tree17_21),
    ((10, 23), tree17_22),
    ((10, 24), tree17_23)]

theorem chunk17_ok :
    chunk17.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, tree17_0_ok, tree17_1_ok, tree17_2_ok,
      tree17_3_ok, tree17_4_ok, tree17_5_ok, tree17_6_ok, tree17_7_ok, tree17_8_ok, tree17_9_ok,
      tree17_10_ok, tree17_11_ok, tree17_12_ok, tree17_13_ok, tree17_14_ok, tree17_15_ok,
      tree17_16_ok, tree17_17_ok, tree17_18_ok, tree17_19_ok, tree17_20_ok, tree17_21_ok,
      tree17_22_ok, tree17_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
