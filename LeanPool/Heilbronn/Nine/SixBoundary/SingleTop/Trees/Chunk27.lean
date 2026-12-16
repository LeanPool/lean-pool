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

/-! # Single-top cover, chunk 27

The cell trees of 19 base pairs (2427 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 536, words [18, 36]. -/
noncomputable def coverTree748 : Cover.Tree Split :=
  .cert (certificate4169)

theorem tree27_0_ok : checkTree (spec 18 36) [] coverTree748 = true := by
  tree_decide

/-- The cell tree of the base pair 537, words [18, 37]. -/
noncomputable def coverTree749 : Cover.Tree Split :=
  .cert (certificate4170)

theorem tree27_1_ok : checkTree (spec 18 37) [] coverTree749 = true := by
  tree_decide

/-- The cell tree of the base pair 538, words [18, 38]. -/
noncomputable def coverTree750 : Cover.Tree Split :=
  .cert (certificate4171)

theorem tree27_2_ok : checkTree (spec 18 38) [] coverTree750 = true := by
  tree_decide

/-- The cell tree of the base pair 539, words [18, 39]. -/
noncomputable def coverTree751 : Cover.Tree Split :=
  .cert (certificate4172)

theorem tree27_3_ok : checkTree (spec 18 39) [] coverTree751 = true := by
  tree_decide

/-- The cell tree of the base pair 540, words [18, 40]. -/
noncomputable def coverTree752 : Cover.Tree Split :=
  .cert (certificate4173)

theorem tree27_4_ok : checkTree (spec 18 40) [] coverTree752 = true := by
  tree_decide

/-- The cell tree of the base pair 541, words [18, 42]. -/
noncomputable def coverTree753 : Cover.Tree Split :=
  .cert (certificate4174)

theorem tree27_5_ok : checkTree (spec 18 42) [] coverTree753 = true := by
  tree_decide

/-- The cell tree of the base pair 542, words [18, 43]. -/
noncomputable def coverTree754 : Cover.Tree Split :=
  .cert (certificate4175)

theorem tree27_6_ok : checkTree (spec 18 43) [] coverTree754 = true := by
  tree_decide

/-- The cell tree of the base pair 543, words [18, 44]. -/
noncomputable def coverTree755 : Cover.Tree Split :=
  .cert (certificate4176)

theorem tree27_7_ok : checkTree (spec 18 44) [] coverTree755 = true := by
  tree_decide

/-- The cell tree of the base pair 544, words [18, 47]. -/
noncomputable def coverTree756 : Cover.Tree Split :=
  .cert (certificate4177)

theorem tree27_8_ok : checkTree (spec 18 47) [] coverTree756 = true := by
  tree_decide

/-- The cell tree of the base pair 545, words [18, 48]. -/
noncomputable def coverTree757 : Cover.Tree Split :=
  .cert (certificate4178)

theorem tree27_9_ok : checkTree (spec 18 48) [] coverTree757 = true := by
  tree_decide

/-- The cell tree of the base pair 546, words [18, 49]. -/
noncomputable def coverTree758 : Cover.Tree Split :=
  .cert (certificate4179)

theorem tree27_10_ok : checkTree (spec 18 49) [] coverTree758 = true := by
  tree_decide

/-- The cell tree of the base pair 547, words [19, 24]. -/
noncomputable def coverTree759 : Cover.Tree Split :=
  .cert (certificate4180)

theorem tree27_11_ok : checkTree (spec 19 24) [] coverTree759 = true := by
  tree_decide

/-- The cell tree of the base pair 548, words [19, 25]. -/
noncomputable def coverTree760 : Cover.Tree Split :=
  .cert (certificate4181)

theorem tree27_12_ok : checkTree (spec 19 25) [] coverTree760 = true := by
  tree_decide

/-- The cell tree of the base pair 549, words [19, 29]. -/
noncomputable def coverTree761 : Cover.Tree Split :=
  .cert (certificate4182)

theorem tree27_13_ok : checkTree (spec 19 29) [] coverTree761 = true := by
  tree_decide

/-- The cell tree of the base pair 550, words [19, 30]. -/
noncomputable def coverTree762 : Cover.Tree Split :=
  .cert (certificate4183)

theorem tree27_14_ok : checkTree (spec 19 30) [] coverTree762 = true := by
  tree_decide

/-- The cell tree of the base pair 551, words [19, 32]. -/
noncomputable def coverTree763 : Cover.Tree Split :=
  .cert (certificate4184)

theorem tree27_15_ok : checkTree (spec 19 32) [] coverTree763 = true := by
  tree_decide

/-- The cell tree of the base pair 552, words [19, 33]. -/
noncomputable def coverTree764 : Cover.Tree Split :=
  .cert (certificate4185)

theorem tree27_16_ok : checkTree (spec 19 33) [] coverTree764 = true := by
  tree_decide

/-- The cell tree of the base pair 553, words [19, 34]. -/
noncomputable def coverTree765 : Cover.Tree Split :=
  .cert (certificate4186)

theorem tree27_17_ok : checkTree (spec 19 34) [] coverTree765 = true := by
  tree_decide

/-- The cell tree of the base pair 554, words [19, 40]. -/
noncomputable def coverTree766 : Cover.Tree Split :=
  .cert (certificate4187)

theorem tree27_18_ok : checkTree (spec 19 40) [] coverTree766 = true := by
  tree_decide

/-- The base pairs of chunk 27 with their trees. -/
noncomputable def chunk27 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((18, 36), coverTree748),
    ((18, 37), coverTree749),
    ((18, 38), coverTree750),
    ((18, 39), coverTree751),
    ((18, 40), coverTree752),
    ((18, 42), coverTree753),
    ((18, 43), coverTree754),
    ((18, 44), coverTree755),
    ((18, 47), coverTree756),
    ((18, 48), coverTree757),
    ((18, 49), coverTree758),
    ((19, 24), coverTree759),
    ((19, 25), coverTree760),
    ((19, 29), coverTree761),
    ((19, 30), coverTree762),
    ((19, 32), coverTree763),
    ((19, 33), coverTree764),
    ((19, 34), coverTree765),
    ((19, 40), coverTree766)]

theorem chunk27_ok :
    chunk27.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk27, List.all_cons, List.all_nil, tree27_0_ok, tree27_1_ok, tree27_2_ok,
      tree27_3_ok, tree27_4_ok, tree27_5_ok, tree27_6_ok, tree27_7_ok, tree27_8_ok, tree27_9_ok,
      tree27_10_ok, tree27_11_ok, tree27_12_ok, tree27_13_ok, tree27_14_ok, tree27_15_ok,
      tree27_16_ok, tree27_17_ok, tree27_18_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
