/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block18

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 1

The cell trees of 31 base cases (2381 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 22, words [0, 40] (163 terms). -/
noncomputable def tree22 : Cover.Tree Split :=
  .cert (certificate3103)

theorem tree22_ok : checkTree (spec 0 40) [] tree22 = true := by
  tree_decide

/-- The cell tree of the base case 23, words [0, 41] (192 terms). -/
noncomputable def tree23 : Cover.Tree Split :=
  .cert (certificate3104)

theorem tree23_ok : checkTree (spec 0 41) [] tree23 = true := by
  tree_decide

/-- The cell tree of the base case 24, words [1, 3] (30 terms). -/
noncomputable def tree24 : Cover.Tree Split :=
  .cert (certificate3105)

theorem tree24_ok : checkTree (spec 1 3) [] tree24 = true := by
  tree_decide

/-- The cell tree of the base case 25, words [1, 4] (3 terms). -/
noncomputable def tree25 : Cover.Tree Split :=
  .cert (certificate3106)

theorem tree25_ok : checkTree (spec 1 4) [] tree25 = true := by
  tree_decide

/-- The cell tree of the base case 26, words [1, 6] (9 terms). -/
noncomputable def tree26 : Cover.Tree Split :=
  .cert (certificate3107)

theorem tree26_ok : checkTree (spec 1 6) [] tree26 = true := by
  tree_decide

/-- The cell tree of the base case 27, words [1, 7] (3 terms). -/
noncomputable def tree27 : Cover.Tree Split :=
  .cert (certificate3108)

theorem tree27_ok : checkTree (spec 1 7) [] tree27 = true := by
  tree_decide

/-- The cell tree of the base case 28, words [1, 9] (29 terms). -/
noncomputable def tree28 : Cover.Tree Split :=
  .cert (certificate3109)

theorem tree28_ok : checkTree (spec 1 9) [] tree28 = true := by
  tree_decide

/-- The cell tree of the base case 29, words [1, 11] (211 terms). -/
noncomputable def tree29 : Cover.Tree Split :=
  .cert (certificate3110)

theorem tree29_ok : checkTree (spec 1 11) [] tree29 = true := by
  tree_decide

/-- The cell tree of the base case 30, words [1, 12] (183 terms). -/
noncomputable def tree30 : Cover.Tree Split :=
  .cert (certificate3111)

theorem tree30_ok : checkTree (spec 1 12) [] tree30 = true := by
  tree_decide

/-- The cell tree of the base case 31, words [1, 13] (204 terms). -/
noncomputable def tree31 : Cover.Tree Split :=
  .cert (certificate3112)

theorem tree31_ok : checkTree (spec 1 13) [] tree31 = true := by
  tree_decide

/-- The cell tree of the base case 32, words [1, 14] (3 terms). -/
noncomputable def tree32 : Cover.Tree Split :=
  .cert (certificate3113)

theorem tree32_ok : checkTree (spec 1 14) [] tree32 = true := by
  tree_decide

/-- The cell tree of the base case 33, words [1, 15] (3 terms). -/
noncomputable def tree33 : Cover.Tree Split :=
  .cert (certificate3114)

theorem tree33_ok : checkTree (spec 1 15) [] tree33 = true := by
  tree_decide

/-- The cell tree of the base case 34, words [1, 17] (9 terms). -/
noncomputable def tree34 : Cover.Tree Split :=
  .cert (certificate3115)

theorem tree34_ok : checkTree (spec 1 17) [] tree34 = true := by
  tree_decide

/-- The cell tree of the base case 35, words [1, 18] (9 terms). -/
noncomputable def tree35 : Cover.Tree Split :=
  .cert (certificate3116)

theorem tree35_ok : checkTree (spec 1 18) [] tree35 = true := by
  tree_decide

/-- The cell tree of the base case 36, words [1, 19] (9 terms). -/
noncomputable def tree36 : Cover.Tree Split :=
  .cert (certificate3117)

theorem tree36_ok : checkTree (spec 1 19) [] tree36 = true := by
  tree_decide

/-- The cell tree of the base case 37, words [1, 20] (3 terms). -/
noncomputable def tree37 : Cover.Tree Split :=
  .cert (certificate3118)

theorem tree37_ok : checkTree (spec 1 20) [] tree37 = true := by
  tree_decide

/-- The cell tree of the base case 38, words [1, 21] (3 terms). -/
noncomputable def tree38 : Cover.Tree Split :=
  .cert (certificate3119)

theorem tree38_ok : checkTree (spec 1 21) [] tree38 = true := by
  tree_decide

/-- The cell tree of the base case 39, words [1, 23] (114 terms). -/
noncomputable def tree39 : Cover.Tree Split :=
  .cert (certificate3120)

theorem tree39_ok : checkTree (spec 1 23) [] tree39 = true := by
  tree_decide

/-- The cell tree of the base case 40, words [1, 24] (49 terms). -/
noncomputable def tree40 : Cover.Tree Split :=
  .cert (certificate3121)

theorem tree40_ok : checkTree (spec 1 24) [] tree40 = true := by
  tree_decide

/-- The cell tree of the base case 41, words [1, 26] (42 terms). -/
noncomputable def tree41 : Cover.Tree Split :=
  .cert (certificate3122)

theorem tree41_ok : checkTree (spec 1 26) [] tree41 = true := by
  tree_decide

/-- The cell tree of the base case 42, words [1, 27] (161 terms). -/
noncomputable def tree42 : Cover.Tree Split :=
  .cert (certificate3123)

theorem tree42_ok : checkTree (spec 1 27) [] tree42 = true := by
  tree_decide

/-- The cell tree of the base case 43, words [1, 28] (43 terms). -/
noncomputable def tree43 : Cover.Tree Split :=
  .cert (certificate3124)

theorem tree43_ok : checkTree (spec 1 28) [] tree43 = true := by
  tree_decide

/-- The cell tree of the base case 44, words [1, 29] (78 terms). -/
noncomputable def tree44 : Cover.Tree Split :=
  .cert (certificate3125)

theorem tree44_ok : checkTree (spec 1 29) [] tree44 = true := by
  tree_decide

/-- The cell tree of the base case 45, words [1, 30] (156 terms). -/
noncomputable def tree45 : Cover.Tree Split :=
  .cert (certificate3126)

theorem tree45_ok : checkTree (spec 1 30) [] tree45 = true := by
  tree_decide

/-- The cell tree of the base case 46, words [1, 31] (3 terms). -/
noncomputable def tree46 : Cover.Tree Split :=
  .cert (certificate3127)

theorem tree46_ok : checkTree (spec 1 31) [] tree46 = true := by
  tree_decide

/-- The cell tree of the base case 47, words [1, 32] (3 terms). -/
noncomputable def tree47 : Cover.Tree Split :=
  .cert (certificate3128)

theorem tree47_ok : checkTree (spec 1 32) [] tree47 = true := by
  tree_decide

/-- The cell tree of the base case 48, words [1, 33] (3 terms). -/
noncomputable def tree48 : Cover.Tree Split :=
  .cert (certificate3129)

theorem tree48_ok : checkTree (spec 1 33) [] tree48 = true := by
  tree_decide

/-- The cell tree of the base case 49, words [1, 35] (131 terms). -/
noncomputable def tree49 : Cover.Tree Split :=
  .cert (certificate3130)

theorem tree49_ok : checkTree (spec 1 35) [] tree49 = true := by
  tree_decide

/-- The cell tree of the base case 50, words [1, 36] (187 terms). -/
noncomputable def tree50 : Cover.Tree Split :=
  .cert (certificate3131)

theorem tree50_ok : checkTree (spec 1 36) [] tree50 = true := by
  tree_decide

/-- The cell tree of the base case 51, words [1, 37] (168 terms). -/
noncomputable def tree51 : Cover.Tree Split :=
  .cert (certificate3132)

theorem tree51_ok : checkTree (spec 1 37) [] tree51 = true := by
  tree_decide

/-- The cell tree of the base case 52, words [1, 39] (177 terms). -/
noncomputable def tree52 : Cover.Tree Split :=
  .cert (certificate3133)

theorem tree52_ok : checkTree (spec 1 39) [] tree52 = true := by
  tree_decide

/-- The base cases of chunk 1 with their trees. -/
noncomputable def chunk1 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((0, 40), tree22),
    ((0, 41), tree23),
    ((1, 3), tree24),
    ((1, 4), tree25),
    ((1, 6), tree26),
    ((1, 7), tree27),
    ((1, 9), tree28),
    ((1, 11), tree29),
    ((1, 12), tree30),
    ((1, 13), tree31),
    ((1, 14), tree32),
    ((1, 15), tree33),
    ((1, 17), tree34),
    ((1, 18), tree35),
    ((1, 19), tree36),
    ((1, 20), tree37),
    ((1, 21), tree38),
    ((1, 23), tree39),
    ((1, 24), tree40),
    ((1, 26), tree41),
    ((1, 27), tree42),
    ((1, 28), tree43),
    ((1, 29), tree44),
    ((1, 30), tree45),
    ((1, 31), tree46),
    ((1, 32), tree47),
    ((1, 33), tree48),
    ((1, 35), tree49),
    ((1, 36), tree50),
    ((1, 37), tree51),
    ((1, 39), tree52)]

theorem chunk1_ok : ∀ x ∈ chunk1, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree22_ok, tree23_ok, tree24_ok, tree25_ok, tree26_ok, tree27_ok, tree28_ok, tree29_ok,
      tree30_ok, tree31_ok, tree32_ok, tree33_ok, tree34_ok, tree35_ok, tree36_ok, tree37_ok,
      tree38_ok, tree39_ok, tree40_ok, tree41_ok, tree42_ok, tree43_ok, tree44_ok, tree45_ok,
      tree46_ok, tree47_ok, tree48_ok, tree49_ok, tree50_ok, tree51_ok, tree52_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
