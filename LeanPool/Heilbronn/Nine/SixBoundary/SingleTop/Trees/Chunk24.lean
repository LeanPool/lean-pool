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

/-! # Single-top cover, chunk 24

The cell trees of 29 base pairs (2490 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 451, words [14, 50]. -/
noncomputable def coverTree663 : Cover.Tree Split :=
  .cert (certificate4084)

theorem tree24_0_ok : checkTree (spec 14 50) [] coverTree663 = true := by
  tree_decide

/-- The cell tree of the base pair 452, words [14, 51]. -/
noncomputable def coverTree664 : Cover.Tree Split :=
  .cert (certificate4085)

theorem tree24_1_ok : checkTree (spec 14 51) [] coverTree664 = true := by
  tree_decide

/-- The cell tree of the base pair 453, words [15, 16]. -/
noncomputable def coverTree665 : Cover.Tree Split :=
  .cert (certificate4086)

theorem tree24_2_ok : checkTree (spec 15 16) [] coverTree665 = true := by
  tree_decide

/-- The cell tree of the base pair 454, words [15, 19]. -/
noncomputable def coverTree666 : Cover.Tree Split :=
  .cert (certificate4087)

theorem tree24_3_ok : checkTree (spec 15 19) [] coverTree666 = true := by
  tree_decide

/-- The cell tree of the base pair 455, words [15, 20]. -/
noncomputable def coverTree667 : Cover.Tree Split :=
  .cert (certificate4088)

theorem tree24_4_ok : checkTree (spec 15 20) [] coverTree667 = true := by
  tree_decide

/-- The cell tree of the base pair 456, words [15, 21]. -/
noncomputable def coverTree668 : Cover.Tree Split :=
  .cert (certificate4089)

theorem tree24_5_ok : checkTree (spec 15 21) [] coverTree668 = true := by
  tree_decide

/-- The cell tree of the base pair 457, words [15, 22]. -/
noncomputable def coverTree669 : Cover.Tree Split :=
  .cert (certificate4090)

theorem tree24_6_ok : checkTree (spec 15 22) [] coverTree669 = true := by
  tree_decide

/-- The cell tree of the base pair 458, words [15, 23]. -/
noncomputable def coverTree670 : Cover.Tree Split :=
  .cert (certificate4091)

theorem tree24_7_ok : checkTree (spec 15 23) [] coverTree670 = true := by
  tree_decide

/-- The cell tree of the base pair 459, words [15, 24]. -/
noncomputable def coverTree671 : Cover.Tree Split :=
  .cert (certificate4092)

theorem tree24_8_ok : checkTree (spec 15 24) [] coverTree671 = true := by
  tree_decide

/-- The cell tree of the base pair 460, words [15, 26]. -/
noncomputable def coverTree672 : Cover.Tree Split :=
  .cert (certificate4093)

theorem tree24_9_ok : checkTree (spec 15 26) [] coverTree672 = true := by
  tree_decide

/-- The cell tree of the base pair 461, words [15, 27]. -/
noncomputable def coverTree673 : Cover.Tree Split :=
  .cert (certificate4094)

theorem tree24_10_ok : checkTree (spec 15 27) [] coverTree673 = true := by
  tree_decide

/-- The cell tree of the base pair 462, words [15, 28]. -/
noncomputable def coverTree674 : Cover.Tree Split :=
  .cert (certificate4095)

theorem tree24_11_ok : checkTree (spec 15 28) [] coverTree674 = true := by
  tree_decide

/-- The cell tree of the base pair 463, words [15, 29]. -/
noncomputable def coverTree675 : Cover.Tree Split :=
  .cert (certificate4096)

theorem tree24_12_ok : checkTree (spec 15 29) [] coverTree675 = true := by
  tree_decide

/-- The cell tree of the base pair 464, words [15, 31]. -/
noncomputable def coverTree676 : Cover.Tree Split :=
  .cert (certificate4097)

theorem tree24_13_ok : checkTree (spec 15 31) [] coverTree676 = true := by
  tree_decide

/-- The cell tree of the base pair 465, words [15, 32]. -/
noncomputable def coverTree677 : Cover.Tree Split :=
  .cert (certificate4098)

theorem tree24_14_ok : checkTree (spec 15 32) [] coverTree677 = true := by
  tree_decide

/-- The cell tree of the base pair 466, words [15, 35]. -/
noncomputable def coverTree678 : Cover.Tree Split :=
  .cert (certificate4099)

theorem tree24_15_ok : checkTree (spec 15 35) [] coverTree678 = true := by
  tree_decide

/-- The cell tree of the base pair 467, words [15, 36]. -/
noncomputable def coverTree679 : Cover.Tree Split :=
  .cert (certificate4100)

theorem tree24_16_ok : checkTree (spec 15 36) [] coverTree679 = true := by
  tree_decide

/-- The cell tree of the base pair 468, words [15, 37]. -/
noncomputable def coverTree680 : Cover.Tree Split :=
  .cert (certificate4101)

theorem tree24_17_ok : checkTree (spec 15 37) [] coverTree680 = true := by
  tree_decide

/-- The cell tree of the base pair 469, words [15, 38]. -/
noncomputable def coverTree681 : Cover.Tree Split :=
  .cert (certificate4102)

theorem tree24_18_ok : checkTree (spec 15 38) [] coverTree681 = true := by
  tree_decide

/-- The cell tree of the base pair 470, words [15, 39]. -/
noncomputable def coverTree682 : Cover.Tree Split :=
  .cert (certificate4103)

theorem tree24_19_ok : checkTree (spec 15 39) [] coverTree682 = true := by
  tree_decide

/-- The cell tree of the base pair 471, words [15, 40]. -/
noncomputable def coverTree683 : Cover.Tree Split :=
  .cert (certificate4104)

theorem tree24_20_ok : checkTree (spec 15 40) [] coverTree683 = true := by
  tree_decide

/-- The cell tree of the base pair 472, words [15, 42]. -/
noncomputable def coverTree684 : Cover.Tree Split :=
  .cert (certificate4105)

theorem tree24_21_ok : checkTree (spec 15 42) [] coverTree684 = true := by
  tree_decide

/-- The cell tree of the base pair 473, words [15, 43]. -/
noncomputable def coverTree685 : Cover.Tree Split :=
  .cert (certificate4106)

theorem tree24_22_ok : checkTree (spec 15 43) [] coverTree685 = true := by
  tree_decide

/-- The cell tree of the base pair 474, words [15, 44]. -/
noncomputable def coverTree686 : Cover.Tree Split :=
  .cert (certificate4107)

theorem tree24_23_ok : checkTree (spec 15 44) [] coverTree686 = true := by
  tree_decide

/-- The cell tree of the base pair 475, words [15, 47]. -/
noncomputable def coverTree687 : Cover.Tree Split :=
  .cert (certificate4108)

theorem tree24_24_ok : checkTree (spec 15 47) [] coverTree687 = true := by
  tree_decide

/-- The cell tree of the base pair 476, words [15, 48]. -/
noncomputable def coverTree688 : Cover.Tree Split :=
  .cert (certificate4109)

theorem tree24_25_ok : checkTree (spec 15 48) [] coverTree688 = true := by
  tree_decide

/-- The cell tree of the base pair 477, words [15, 49]. -/
noncomputable def coverTree689 : Cover.Tree Split :=
  .cert (certificate4110)

theorem tree24_26_ok : checkTree (spec 15 49) [] coverTree689 = true := by
  tree_decide

/-- The cell tree of the base pair 478, words [16, 17]. -/
noncomputable def coverTree690 : Cover.Tree Split :=
  .cert (certificate4111)

theorem tree24_27_ok : checkTree (spec 16 17) [] coverTree690 = true := by
  tree_decide

/-- The cell tree of the base pair 479, words [16, 18]. -/
noncomputable def coverTree691 : Cover.Tree Split :=
  .cert (certificate4112)

theorem tree24_28_ok : checkTree (spec 16 18) [] coverTree691 = true := by
  tree_decide

/-- The base pairs of chunk 24 with their trees. -/
noncomputable def chunk24 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((14, 50), coverTree663),
    ((14, 51), coverTree664),
    ((15, 16), coverTree665),
    ((15, 19), coverTree666),
    ((15, 20), coverTree667),
    ((15, 21), coverTree668),
    ((15, 22), coverTree669),
    ((15, 23), coverTree670),
    ((15, 24), coverTree671),
    ((15, 26), coverTree672),
    ((15, 27), coverTree673),
    ((15, 28), coverTree674),
    ((15, 29), coverTree675),
    ((15, 31), coverTree676),
    ((15, 32), coverTree677),
    ((15, 35), coverTree678),
    ((15, 36), coverTree679),
    ((15, 37), coverTree680),
    ((15, 38), coverTree681),
    ((15, 39), coverTree682),
    ((15, 40), coverTree683),
    ((15, 42), coverTree684),
    ((15, 43), coverTree685),
    ((15, 44), coverTree686),
    ((15, 47), coverTree687),
    ((15, 48), coverTree688),
    ((15, 49), coverTree689),
    ((16, 17), coverTree690),
    ((16, 18), coverTree691)]

theorem chunk24_ok :
    chunk24.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk24, List.all_cons, List.all_nil, tree24_0_ok, tree24_1_ok, tree24_2_ok,
      tree24_3_ok, tree24_4_ok, tree24_5_ok, tree24_6_ok, tree24_7_ok, tree24_8_ok, tree24_9_ok,
      tree24_10_ok, tree24_11_ok, tree24_12_ok, tree24_13_ok, tree24_14_ok, tree24_15_ok,
      tree24_16_ok, tree24_17_ok, tree24_18_ok, tree24_19_ok, tree24_20_ok, tree24_21_ok,
      tree24_22_ok, tree24_23_ok, tree24_24_ok, tree24_25_ok, tree24_26_ok, tree24_27_ok,
      tree24_28_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
