/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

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
noncomputable def tree26_0 : Cover.Tree Split :=
  .cert (certificate4145)

theorem tree26_0_ok : checkTree (spec 17 36) [] tree26_0 = true := by
  tree_decide

/-- The cell tree of the base pair 513, words [17, 37]. -/
noncomputable def tree26_1 : Cover.Tree Split :=
  .cert (certificate4146)

theorem tree26_1_ok : checkTree (spec 17 37) [] tree26_1 = true := by
  tree_decide

/-- The cell tree of the base pair 514, words [17, 38]. -/
noncomputable def tree26_2 : Cover.Tree Split :=
  .cert (certificate4147)

theorem tree26_2_ok : checkTree (spec 17 38) [] tree26_2 = true := by
  tree_decide

/-- The cell tree of the base pair 515, words [17, 39]. -/
noncomputable def tree26_3 : Cover.Tree Split :=
  .cert (certificate4148)

theorem tree26_3_ok : checkTree (spec 17 39) [] tree26_3 = true := by
  tree_decide

/-- The cell tree of the base pair 516, words [17, 40]. -/
noncomputable def tree26_4 : Cover.Tree Split :=
  .cert (certificate4149)

theorem tree26_4_ok : checkTree (spec 17 40) [] tree26_4 = true := by
  tree_decide

/-- The cell tree of the base pair 517, words [17, 42]. -/
noncomputable def tree26_5 : Cover.Tree Split :=
  .cert (certificate4150)

theorem tree26_5_ok : checkTree (spec 17 42) [] tree26_5 = true := by
  tree_decide

/-- The cell tree of the base pair 518, words [17, 43]. -/
noncomputable def tree26_6 : Cover.Tree Split :=
  .cert (certificate4151)

theorem tree26_6_ok : checkTree (spec 17 43) [] tree26_6 = true := by
  tree_decide

/-- The cell tree of the base pair 519, words [17, 44]. -/
noncomputable def tree26_7 : Cover.Tree Split :=
  .cert (certificate4152)

theorem tree26_7_ok : checkTree (spec 17 44) [] tree26_7 = true := by
  tree_decide

/-- The cell tree of the base pair 520, words [17, 47]. -/
noncomputable def tree26_8 : Cover.Tree Split :=
  .cert (certificate4153)

theorem tree26_8_ok : checkTree (spec 17 47) [] tree26_8 = true := by
  tree_decide

/-- The cell tree of the base pair 521, words [17, 48]. -/
noncomputable def tree26_9 : Cover.Tree Split :=
  .cert (certificate4154)

theorem tree26_9_ok : checkTree (spec 17 48) [] tree26_9 = true := by
  tree_decide

/-- The cell tree of the base pair 522, words [17, 49]. -/
noncomputable def tree26_10 : Cover.Tree Split :=
  .cert (certificate4155)

theorem tree26_10_ok : checkTree (spec 17 49) [] tree26_10 = true := by
  tree_decide

/-- The cell tree of the base pair 523, words [18, 19]. -/
noncomputable def tree26_11 : Cover.Tree Split :=
  .cert (certificate4156)

theorem tree26_11_ok : checkTree (spec 18 19) [] tree26_11 = true := by
  tree_decide

/-- The cell tree of the base pair 524, words [18, 20]. -/
noncomputable def tree26_12 : Cover.Tree Split :=
  .cert (certificate4157)

theorem tree26_12_ok : checkTree (spec 18 20) [] tree26_12 = true := by
  tree_decide

/-- The cell tree of the base pair 525, words [18, 21]. -/
noncomputable def tree26_13 : Cover.Tree Split :=
  .cert (certificate4158)

theorem tree26_13_ok : checkTree (spec 18 21) [] tree26_13 = true := by
  tree_decide

/-- The cell tree of the base pair 526, words [18, 22]. -/
noncomputable def tree26_14 : Cover.Tree Split :=
  .cert (certificate4159)

theorem tree26_14_ok : checkTree (spec 18 22) [] tree26_14 = true := by
  tree_decide

/-- The cell tree of the base pair 527, words [18, 23]. -/
noncomputable def tree26_15 : Cover.Tree Split :=
  .cert (certificate4160)

theorem tree26_15_ok : checkTree (spec 18 23) [] tree26_15 = true := by
  tree_decide

/-- The cell tree of the base pair 528, words [18, 24]. -/
noncomputable def tree26_16 : Cover.Tree Split :=
  .cert (certificate4161)

theorem tree26_16_ok : checkTree (spec 18 24) [] tree26_16 = true := by
  tree_decide

/-- The cell tree of the base pair 529, words [18, 26]. -/
noncomputable def tree26_17 : Cover.Tree Split :=
  .cert (certificate4162)

theorem tree26_17_ok : checkTree (spec 18 26) [] tree26_17 = true := by
  tree_decide

/-- The cell tree of the base pair 530, words [18, 27]. -/
noncomputable def tree26_18 : Cover.Tree Split :=
  .cert (certificate4163)

theorem tree26_18_ok : checkTree (spec 18 27) [] tree26_18 = true := by
  tree_decide

/-- The cell tree of the base pair 531, words [18, 28]. -/
noncomputable def tree26_19 : Cover.Tree Split :=
  .cert (certificate4164)

theorem tree26_19_ok : checkTree (spec 18 28) [] tree26_19 = true := by
  tree_decide

/-- The cell tree of the base pair 532, words [18, 29]. -/
noncomputable def tree26_20 : Cover.Tree Split :=
  .cert (certificate4165)

theorem tree26_20_ok : checkTree (spec 18 29) [] tree26_20 = true := by
  tree_decide

/-- The cell tree of the base pair 533, words [18, 31]. -/
noncomputable def tree26_21 : Cover.Tree Split :=
  .cert (certificate4166)

theorem tree26_21_ok : checkTree (spec 18 31) [] tree26_21 = true := by
  tree_decide

/-- The cell tree of the base pair 534, words [18, 32]. -/
noncomputable def tree26_22 : Cover.Tree Split :=
  .cert (certificate4167)

theorem tree26_22_ok : checkTree (spec 18 32) [] tree26_22 = true := by
  tree_decide

/-- The cell tree of the base pair 535, words [18, 35]. -/
noncomputable def tree26_23 : Cover.Tree Split :=
  .cert (certificate4168)

theorem tree26_23_ok : checkTree (spec 18 35) [] tree26_23 = true := by
  tree_decide

/-- The base pairs of chunk 26 with their trees. -/
noncomputable def chunk26 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((17, 36), tree26_0),
    ((17, 37), tree26_1),
    ((17, 38), tree26_2),
    ((17, 39), tree26_3),
    ((17, 40), tree26_4),
    ((17, 42), tree26_5),
    ((17, 43), tree26_6),
    ((17, 44), tree26_7),
    ((17, 47), tree26_8),
    ((17, 48), tree26_9),
    ((17, 49), tree26_10),
    ((18, 19), tree26_11),
    ((18, 20), tree26_12),
    ((18, 21), tree26_13),
    ((18, 22), tree26_14),
    ((18, 23), tree26_15),
    ((18, 24), tree26_16),
    ((18, 26), tree26_17),
    ((18, 27), tree26_18),
    ((18, 28), tree26_19),
    ((18, 29), tree26_20),
    ((18, 31), tree26_21),
    ((18, 32), tree26_22),
    ((18, 35), tree26_23)]

theorem chunk26_ok :
    chunk26.all (fun p => checkTree (spec p.1.1 p.1.2) [] p.2) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, tree26_0_ok, tree26_1_ok, tree26_2_ok,
      tree26_3_ok, tree26_4_ok, tree26_5_ok, tree26_6_ok, tree26_7_ok, tree26_8_ok, tree26_9_ok,
      tree26_10_ok, tree26_11_ok, tree26_12_ok, tree26_13_ok, tree26_14_ok, tree26_15_ok,
      tree26_16_ok, tree26_17_ok, tree26_18_ok, tree26_19_ok, tree26_20_ok, tree26_21_ok,
      tree26_22_ok, tree26_23_ok, Bool.and_true]

end Heilbronn.Nine.SixBoundarySingleTop.Trees
