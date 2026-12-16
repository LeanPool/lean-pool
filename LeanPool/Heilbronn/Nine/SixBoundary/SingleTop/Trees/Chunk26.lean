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

/-! # Single-top cover, chunk 26

The cell trees of 24 base pairs (2346 certificate terms), each checked by the kernel in its own
theorem. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleTop.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base pair 512, words [17, 36]. -/
noncomputable def coverTree724 : Cover.Tree Split :=
  .cert (certificate4145)

theorem tree26_0_ok : checkTree (spec 17 36) [] coverTree724 = true := by
  tree_decide

/-- The cell tree of the base pair 513, words [17, 37]. -/
noncomputable def coverTree725 : Cover.Tree Split :=
  .cert (certificate4146)

theorem tree26_1_ok : checkTree (spec 17 37) [] coverTree725 = true := by
  tree_decide

/-- The cell tree of the base pair 514, words [17, 38]. -/
noncomputable def coverTree726 : Cover.Tree Split :=
  .cert (certificate4147)

theorem tree26_2_ok : checkTree (spec 17 38) [] coverTree726 = true := by
  tree_decide

/-- The cell tree of the base pair 515, words [17, 39]. -/
noncomputable def coverTree727 : Cover.Tree Split :=
  .cert (certificate4148)

theorem tree26_3_ok : checkTree (spec 17 39) [] coverTree727 = true := by
  tree_decide

/-- The cell tree of the base pair 516, words [17, 40]. -/
noncomputable def coverTree728 : Cover.Tree Split :=
  .cert (certificate4149)

theorem tree26_4_ok : checkTree (spec 17 40) [] coverTree728 = true := by
  tree_decide

/-- The cell tree of the base pair 517, words [17, 42]. -/
noncomputable def coverTree729 : Cover.Tree Split :=
  .cert (certificate4150)

theorem tree26_5_ok : checkTree (spec 17 42) [] coverTree729 = true := by
  tree_decide

/-- The cell tree of the base pair 518, words [17, 43]. -/
noncomputable def coverTree730 : Cover.Tree Split :=
  .cert (certificate4151)

theorem tree26_6_ok : checkTree (spec 17 43) [] coverTree730 = true := by
  tree_decide

/-- The cell tree of the base pair 519, words [17, 44]. -/
noncomputable def coverTree731 : Cover.Tree Split :=
  .cert (certificate4152)

theorem tree26_7_ok : checkTree (spec 17 44) [] coverTree731 = true := by
  tree_decide

/-- The cell tree of the base pair 520, words [17, 47]. -/
noncomputable def coverTree732 : Cover.Tree Split :=
  .cert (certificate4153)

theorem tree26_8_ok : checkTree (spec 17 47) [] coverTree732 = true := by
  tree_decide

/-- The cell tree of the base pair 521, words [17, 48]. -/
noncomputable def coverTree733 : Cover.Tree Split :=
  .cert (certificate4154)

theorem tree26_9_ok : checkTree (spec 17 48) [] coverTree733 = true := by
  tree_decide

/-- The cell tree of the base pair 522, words [17, 49]. -/
noncomputable def coverTree734 : Cover.Tree Split :=
  .cert (certificate4155)

theorem tree26_10_ok : checkTree (spec 17 49) [] coverTree734 = true := by
  tree_decide

/-- The cell tree of the base pair 523, words [18, 19]. -/
noncomputable def coverTree735 : Cover.Tree Split :=
  .cert (certificate4156)

theorem tree26_11_ok : checkTree (spec 18 19) [] coverTree735 = true := by
  tree_decide

/-- The cell tree of the base pair 524, words [18, 20]. -/
noncomputable def coverTree736 : Cover.Tree Split :=
  .cert (certificate4157)

theorem tree26_12_ok : checkTree (spec 18 20) [] coverTree736 = true := by
  tree_decide

/-- The cell tree of the base pair 525, words [18, 21]. -/
noncomputable def coverTree737 : Cover.Tree Split :=
  .cert (certificate4158)

theorem tree26_13_ok : checkTree (spec 18 21) [] coverTree737 = true := by
  tree_decide

/-- The cell tree of the base pair 526, words [18, 22]. -/
noncomputable def coverTree738 : Cover.Tree Split :=
  .cert (certificate4159)

theorem tree26_14_ok : checkTree (spec 18 22) [] coverTree738 = true := by
  tree_decide

/-- The cell tree of the base pair 527, words [18, 23]. -/
noncomputable def coverTree739 : Cover.Tree Split :=
  .cert (certificate4160)

theorem tree26_15_ok : checkTree (spec 18 23) [] coverTree739 = true := by
  tree_decide

/-- The cell tree of the base pair 528, words [18, 24]. -/
noncomputable def coverTree740 : Cover.Tree Split :=
  .cert (certificate4161)

theorem tree26_16_ok : checkTree (spec 18 24) [] coverTree740 = true := by
  tree_decide

/-- The cell tree of the base pair 529, words [18, 26]. -/
noncomputable def coverTree741 : Cover.Tree Split :=
  .cert (certificate4162)

theorem tree26_17_ok : checkTree (spec 18 26) [] coverTree741 = true := by
  tree_decide

/-- The cell tree of the base pair 530, words [18, 27]. -/
noncomputable def coverTree742 : Cover.Tree Split :=
  .cert (certificate4163)

theorem tree26_18_ok : checkTree (spec 18 27) [] coverTree742 = true := by
  tree_decide

/-- The cell tree of the base pair 531, words [18, 28]. -/
noncomputable def coverTree743 : Cover.Tree Split :=
  .cert (certificate4164)

theorem tree26_19_ok : checkTree (spec 18 28) [] coverTree743 = true := by
  tree_decide

/-- The cell tree of the base pair 532, words [18, 29]. -/
noncomputable def coverTree744 : Cover.Tree Split :=
  .cert (certificate4165)

theorem tree26_20_ok : checkTree (spec 18 29) [] coverTree744 = true := by
  tree_decide

/-- The cell tree of the base pair 533, words [18, 31]. -/
noncomputable def coverTree745 : Cover.Tree Split :=
  .cert (certificate4166)

theorem tree26_21_ok : checkTree (spec 18 31) [] coverTree745 = true := by
  tree_decide

/-- The cell tree of the base pair 534, words [18, 32]. -/
noncomputable def coverTree746 : Cover.Tree Split :=
  .cert (certificate4167)

theorem tree26_22_ok : checkTree (spec 18 32) [] coverTree746 = true := by
  tree_decide

/-- The cell tree of the base pair 535, words [18, 35]. -/
noncomputable def coverTree747 : Cover.Tree Split :=
  .cert (certificate4168)

theorem tree26_23_ok : checkTree (spec 18 35) [] coverTree747 = true := by
  tree_decide

/-- The base pairs of chunk 26 with their trees. -/
noncomputable def chunk26 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((17, 36), coverTree724),
    ((17, 37), coverTree725),
    ((17, 38), coverTree726),
    ((17, 39), coverTree727),
    ((17, 40), coverTree728),
    ((17, 42), coverTree729),
    ((17, 43), coverTree730),
    ((17, 44), coverTree731),
    ((17, 47), coverTree732),
    ((17, 48), coverTree733),
    ((17, 49), coverTree734),
    ((18, 19), coverTree735),
    ((18, 20), coverTree736),
    ((18, 21), coverTree737),
    ((18, 22), coverTree738),
    ((18, 23), coverTree739),
    ((18, 24), coverTree740),
    ((18, 26), coverTree741),
    ((18, 27), coverTree742),
    ((18, 28), coverTree743),
    ((18, 29), coverTree744),
    ((18, 31), coverTree745),
    ((18, 32), coverTree746),
    ((18, 35), coverTree747)]

theorem chunk26_ok :
    chunk26.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, tree26_0_ok, tree26_1_ok, tree26_2_ok,
      tree26_3_ok, tree26_4_ok, tree26_5_ok, tree26_6_ok, tree26_7_ok, tree26_8_ok, tree26_9_ok,
      tree26_10_ok, tree26_11_ok, tree26_12_ok, tree26_13_ok, tree26_14_ok, tree26_15_ok,
      tree26_16_ok, tree26_17_ok, tree26_18_ok, tree26_19_ok, tree26_20_ok, tree26_21_ok,
      tree26_22_ok, tree26_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
