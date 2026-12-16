/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block19

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 9

The cell trees of 38 base cases (2310 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 246, words [13, 31] (143 terms). -/
noncomputable def tree246 : Cover.Tree Split :=
  .cert (certificate3327)

theorem tree246_ok : checkTree (spec 13 31) [] tree246 = true := by
  tree_decide

/-- The cell tree of the base case 247, words [13, 33] (34 terms). -/
noncomputable def tree247 : Cover.Tree Split :=
  .cert (certificate3328)

theorem tree247_ok : checkTree (spec 13 33) [] tree247 = true := by
  tree_decide

/-- The cell tree of the base case 248, words [13, 35] (133 terms). -/
noncomputable def tree248 : Cover.Tree Split :=
  .cert (certificate3329)

theorem tree248_ok : checkTree (spec 13 35) [] tree248 = true := by
  tree_decide

/-- The cell tree of the base case 249, words [13, 37] (34 terms). -/
noncomputable def tree249 : Cover.Tree Split :=
  .cert (certificate3330)

theorem tree249_ok : checkTree (spec 13 37) [] tree249 = true := by
  tree_decide

/-- The cell tree of the base case 250, words [13, 39] (104 terms). -/
noncomputable def tree250 : Cover.Tree Split :=
  .cert (certificate3331)

theorem tree250_ok : checkTree (spec 13 39) [] tree250 = true := by
  tree_decide

/-- The cell tree of the base case 251, words [13, 41] (34 terms). -/
noncomputable def tree251 : Cover.Tree Split :=
  .cert (certificate3332)

theorem tree251_ok : checkTree (spec 13 41) [] tree251 = true := by
  tree_decide

/-- The cell tree of the base case 252, words [14, 26] (51 terms). -/
noncomputable def tree252 : Cover.Tree Split :=
  .cert (certificate3333)

theorem tree252_ok : checkTree (spec 14 26) [] tree252 = true := by
  tree_decide

/-- The cell tree of the base case 253, words [14, 28] (6 terms). -/
noncomputable def tree253 : Cover.Tree Split :=
  .cert (certificate3334)

theorem tree253_ok : checkTree (spec 14 28) [] tree253 = true := by
  tree_decide

/-- The cell tree of the base case 254, words [14, 31] (3 terms). -/
noncomputable def tree254 : Cover.Tree Split :=
  .cert (certificate3335)

theorem tree254_ok : checkTree (spec 14 31) [] tree254 = true := by
  tree_decide

/-- The cell tree of the base case 255, words [14, 35] (6 terms). -/
noncomputable def tree255 : Cover.Tree Split :=
  .cert (certificate3336)

theorem tree255_ok : checkTree (spec 14 35) [] tree255 = true := by
  tree_decide

/-- The cell tree of the base case 256, words [14, 39] (6 terms). -/
noncomputable def tree256 : Cover.Tree Split :=
  .cert (certificate3337)

theorem tree256_ok : checkTree (spec 14 39) [] tree256 = true := by
  tree_decide

/-- The cell tree of the base case 257, words [15, 26] (122 terms). -/
noncomputable def tree257 : Cover.Tree Split :=
  .cert (certificate3338)

theorem tree257_ok : checkTree (spec 15 26) [] tree257 = true := by
  tree_decide

/-- The cell tree of the base case 258, words [15, 28] (111 terms). -/
noncomputable def tree258 : Cover.Tree Split :=
  .cert (certificate3339)

theorem tree258_ok : checkTree (spec 15 28) [] tree258 = true := by
  tree_decide

/-- The cell tree of the base case 259, words [15, 31] (3 terms). -/
noncomputable def tree259 : Cover.Tree Split :=
  .cert (certificate3340)

theorem tree259_ok : checkTree (spec 15 31) [] tree259 = true := by
  tree_decide

/-- The cell tree of the base case 260, words [15, 35] (12 terms). -/
noncomputable def tree260 : Cover.Tree Split :=
  .cert (certificate3341)

theorem tree260_ok : checkTree (spec 15 35) [] tree260 = true := by
  tree_decide

/-- The cell tree of the base case 261, words [15, 39] (12 terms). -/
noncomputable def tree261 : Cover.Tree Split :=
  .cert (certificate3342)

theorem tree261_ok : checkTree (spec 15 39) [] tree261 = true := by
  tree_decide

/-- The cell tree of the base case 262, words [16, 6] (109 terms). -/
noncomputable def tree262 : Cover.Tree Split :=
  .cert (certificate3343)

theorem tree262_ok : checkTree (spec 16 6) [] tree262 = true := by
  tree_decide

/-- The cell tree of the base case 263, words [16, 7] (3 terms). -/
noncomputable def tree263 : Cover.Tree Split :=
  .cert (certificate3344)

theorem tree263_ok : checkTree (spec 16 7) [] tree263 = true := by
  tree_decide

/-- The cell tree of the base case 264, words [16, 9] (102 terms). -/
noncomputable def tree264 : Cover.Tree Split :=
  .cert (certificate3345)

theorem tree264_ok : checkTree (spec 16 9) [] tree264 = true := by
  tree_decide

/-- The cell tree of the base case 265, words [16, 17] (4 terms). -/
noncomputable def tree265 : Cover.Tree Split :=
  .cert (certificate3346)

theorem tree265_ok : checkTree (spec 16 17) [] tree265 = true := by
  tree_decide

/-- The cell tree of the base case 266, words [16, 18] (4 terms). -/
noncomputable def tree266 : Cover.Tree Split :=
  .cert (certificate3347)

theorem tree266_ok : checkTree (spec 16 18) [] tree266 = true := by
  tree_decide

/-- The cell tree of the base case 267, words [16, 19] (4 terms). -/
noncomputable def tree267 : Cover.Tree Split :=
  .cert (certificate3348)

theorem tree267_ok : checkTree (spec 16 19) [] tree267 = true := by
  tree_decide

/-- The cell tree of the base case 268, words [16, 20] (3 terms). -/
noncomputable def tree268 : Cover.Tree Split :=
  .cert (certificate3349)

theorem tree268_ok : checkTree (spec 16 20) [] tree268 = true := by
  tree_decide

/-- The cell tree of the base case 269, words [16, 21] (3 terms). -/
noncomputable def tree269 : Cover.Tree Split :=
  .cert (certificate3350)

theorem tree269_ok : checkTree (spec 16 21) [] tree269 = true := by
  tree_decide

/-- The cell tree of the base case 270, words [16, 23] (4 terms). -/
noncomputable def tree270 : Cover.Tree Split :=
  .cert (certificate3351)

theorem tree270_ok : checkTree (spec 16 23) [] tree270 = true := by
  tree_decide

/-- The cell tree of the base case 271, words [16, 24] (4 terms). -/
noncomputable def tree271 : Cover.Tree Split :=
  .cert (certificate3352)

theorem tree271_ok : checkTree (spec 16 24) [] tree271 = true := by
  tree_decide

/-- The cell tree of the base case 272, words [16, 26] (70 terms). -/
noncomputable def tree272 : Cover.Tree Split :=
  .cert (certificate3353)

theorem tree272_ok : checkTree (spec 16 26) [] tree272 = true := by
  tree_decide

/-- The cell tree of the base case 273, words [16, 27] (187 terms). -/
noncomputable def tree273 : Cover.Tree Split :=
  .cert (certificate3354)

theorem tree273_ok : checkTree (spec 16 27) [] tree273 = true := by
  tree_decide

/-- The cell tree of the base case 274, words [16, 28] (70 terms). -/
noncomputable def tree274 : Cover.Tree Split :=
  .cert (certificate3355)

theorem tree274_ok : checkTree (spec 16 28) [] tree274 = true := by
  tree_decide

/-- The cell tree of the base case 275, words [16, 29] (190 terms). -/
noncomputable def tree275 : Cover.Tree Split :=
  .cert (certificate3356)

theorem tree275_ok : checkTree (spec 16 29) [] tree275 = true := by
  tree_decide

/-- The cell tree of the base case 276, words [16, 30] (213 terms). -/
noncomputable def tree276 : Cover.Tree Split :=
  .cert (certificate3357)

theorem tree276_ok : checkTree (spec 16 30) [] tree276 = true := by
  tree_decide

/-- The cell tree of the base case 277, words [16, 31] (3 terms). -/
noncomputable def tree277 : Cover.Tree Split :=
  .cert (certificate3358)

theorem tree277_ok : checkTree (spec 16 31) [] tree277 = true := by
  tree_decide

/-- The cell tree of the base case 278, words [16, 32] (3 terms). -/
noncomputable def tree278 : Cover.Tree Split :=
  .cert (certificate3359)

theorem tree278_ok : checkTree (spec 16 32) [] tree278 = true := by
  tree_decide

/-- The cell tree of the base case 279, words [16, 33] (3 terms). -/
noncomputable def tree279 : Cover.Tree Split :=
  .cert (certificate3360)

theorem tree279_ok : checkTree (spec 16 33) [] tree279 = true := by
  tree_decide

/-- The cell tree of the base case 280, words [16, 35] (70 terms). -/
noncomputable def tree280 : Cover.Tree Split :=
  .cert (certificate3361)

theorem tree280_ok : checkTree (spec 16 35) [] tree280 = true := by
  tree_decide

/-- The cell tree of the base case 281, words [16, 36] (191 terms). -/
noncomputable def tree281 : Cover.Tree Split :=
  .cert (certificate3362)

theorem tree281_ok : checkTree (spec 16 36) [] tree281 = true := by
  tree_decide

/-- The cell tree of the base case 282, words [16, 37] (186 terms). -/
noncomputable def tree282 : Cover.Tree Split :=
  .cert (certificate3363)

theorem tree282_ok : checkTree (spec 16 37) [] tree282 = true := by
  tree_decide

/-- The cell tree of the base case 283, words [16, 39] (70 terms). -/
noncomputable def tree283 : Cover.Tree Split :=
  .cert (certificate3364)

theorem tree283_ok : checkTree (spec 16 39) [] tree283 = true := by
  tree_decide

/-- The base cases of chunk 9 with their trees. -/
noncomputable def chunk9 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((13, 31), tree246),
    ((13, 33), tree247),
    ((13, 35), tree248),
    ((13, 37), tree249),
    ((13, 39), tree250),
    ((13, 41), tree251),
    ((14, 26), tree252),
    ((14, 28), tree253),
    ((14, 31), tree254),
    ((14, 35), tree255),
    ((14, 39), tree256),
    ((15, 26), tree257),
    ((15, 28), tree258),
    ((15, 31), tree259),
    ((15, 35), tree260),
    ((15, 39), tree261),
    ((16, 6), tree262),
    ((16, 7), tree263),
    ((16, 9), tree264),
    ((16, 17), tree265),
    ((16, 18), tree266),
    ((16, 19), tree267),
    ((16, 20), tree268),
    ((16, 21), tree269),
    ((16, 23), tree270),
    ((16, 24), tree271),
    ((16, 26), tree272),
    ((16, 27), tree273),
    ((16, 28), tree274),
    ((16, 29), tree275),
    ((16, 30), tree276),
    ((16, 31), tree277),
    ((16, 32), tree278),
    ((16, 33), tree279),
    ((16, 35), tree280),
    ((16, 36), tree281),
    ((16, 37), tree282),
    ((16, 39), tree283)]

theorem chunk9_ok : ∀ x ∈ chunk9, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree246_ok, tree247_ok, tree248_ok, tree249_ok, tree250_ok, tree251_ok, tree252_ok,
      tree253_ok, tree254_ok, tree255_ok, tree256_ok, tree257_ok, tree258_ok, tree259_ok,
      tree260_ok, tree261_ok, tree262_ok, tree263_ok, tree264_ok, tree265_ok, tree266_ok,
      tree267_ok, tree268_ok, tree269_ok, tree270_ok, tree271_ok, tree272_ok, tree273_ok,
      tree274_ok, tree275_ok, tree276_ok, tree277_ok, tree278_ok, tree279_ok, tree280_ok,
      tree281_ok, tree282_ok, tree283_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
