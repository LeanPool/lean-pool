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

/-! # Single-side cover, chunk 8

The cell trees of 37 base cases (2390 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 209, words [10, 31] (111 terms). -/
noncomputable def tree209 : Cover.Tree Split :=
  .cert (certificate3290)

theorem tree209_ok : checkTree (spec 10 31) [] tree209 = true := by
  tree_decide

/-- The cell tree of the base case 210, words [10, 32] (153 terms). -/
noncomputable def tree210 : Cover.Tree Split :=
  .cert (certificate3291)

theorem tree210_ok : checkTree (spec 10 32) [] tree210 = true := by
  tree_decide

/-- The cell tree of the base case 211, words [10, 33] (175 terms). -/
noncomputable def tree211 : Cover.Tree Split :=
  .cert (certificate3292)

theorem tree211_ok : checkTree (spec 10 33) [] tree211 = true := by
  tree_decide

/-- The cell tree of the base case 212, words [10, 35] (44 terms). -/
noncomputable def tree212 : Cover.Tree Split :=
  .cert (certificate3293)

theorem tree212_ok : checkTree (spec 10 35) [] tree212 = true := by
  tree_decide

/-- The cell tree of the base case 213, words [10, 36] (19 terms). -/
noncomputable def tree213 : Cover.Tree Split :=
  .cert (certificate3294)

theorem tree213_ok : checkTree (spec 10 36) [] tree213 = true := by
  tree_decide

/-- The cell tree of the base case 214, words [10, 37] (19 terms). -/
noncomputable def tree214 : Cover.Tree Split :=
  .cert (certificate3295)

theorem tree214_ok : checkTree (spec 10 37) [] tree214 = true := by
  tree_decide

/-- The cell tree of the base case 215, words [10, 39] (65 terms). -/
noncomputable def tree215 : Cover.Tree Split :=
  .cert (certificate3296)

theorem tree215_ok : checkTree (spec 10 39) [] tree215 = true := by
  tree_decide

/-- The cell tree of the base case 216, words [10, 40] (135 terms). -/
noncomputable def tree216 : Cover.Tree Split :=
  .cert (certificate3297)

theorem tree216_ok : checkTree (spec 10 40) [] tree216 = true := by
  tree_decide

/-- The cell tree of the base case 217, words [10, 41] (128 terms). -/
noncomputable def tree217 : Cover.Tree Split :=
  .cert (certificate3298)

theorem tree217_ok : checkTree (spec 10 41) [] tree217 = true := by
  tree_decide

/-- The cell tree of the base case 218, words [11, 20] (4 terms). -/
noncomputable def tree218 : Cover.Tree Split :=
  .cert (certificate3299)

theorem tree218_ok : checkTree (spec 11 20) [] tree218 = true := by
  tree_decide

/-- The cell tree of the base case 219, words [11, 21] (4 terms). -/
noncomputable def tree219 : Cover.Tree Split :=
  .cert (certificate3300)

theorem tree219_ok : checkTree (spec 11 21) [] tree219 = true := by
  tree_decide

/-- The cell tree of the base case 220, words [11, 23] (4 terms). -/
noncomputable def tree220 : Cover.Tree Split :=
  .cert (certificate3301)

theorem tree220_ok : checkTree (spec 11 23) [] tree220 = true := by
  tree_decide

/-- The cell tree of the base case 221, words [11, 24] (4 terms). -/
noncomputable def tree221 : Cover.Tree Split :=
  .cert (certificate3302)

theorem tree221_ok : checkTree (spec 11 24) [] tree221 = true := by
  tree_decide

/-- The cell tree of the base case 222, words [11, 31] (116 terms). -/
noncomputable def tree222 : Cover.Tree Split :=
  .cert (certificate3303)

theorem tree222_ok : checkTree (spec 11 31) [] tree222 = true := by
  tree_decide

/-- The cell tree of the base case 223, words [11, 32] (7 terms). -/
noncomputable def tree223 : Cover.Tree Split :=
  .cert (certificate3304)

theorem tree223_ok : checkTree (spec 11 32) [] tree223 = true := by
  tree_decide

/-- The cell tree of the base case 224, words [11, 33] (189 terms). -/
noncomputable def tree224 : Cover.Tree Split :=
  .cert (certificate3305)

theorem tree224_ok : checkTree (spec 11 33) [] tree224 = true := by
  tree_decide

/-- The cell tree of the base case 225, words [11, 35] (82 terms). -/
noncomputable def tree225 : Cover.Tree Split :=
  .cert (certificate3306)

theorem tree225_ok : checkTree (spec 11 35) [] tree225 = true := by
  tree_decide

/-- The cell tree of the base case 226, words [11, 36] (7 terms). -/
noncomputable def tree226 : Cover.Tree Split :=
  .cert (certificate3307)

theorem tree226_ok : checkTree (spec 11 36) [] tree226 = true := by
  tree_decide

/-- The cell tree of the base case 227, words [11, 37] (197 terms). -/
noncomputable def tree227 : Cover.Tree Split :=
  .cert (certificate3308)

theorem tree227_ok : checkTree (spec 11 37) [] tree227 = true := by
  tree_decide

/-- The cell tree of the base case 228, words [11, 39] (81 terms). -/
noncomputable def tree228 : Cover.Tree Split :=
  .cert (certificate3309)

theorem tree228_ok : checkTree (spec 11 39) [] tree228 = true := by
  tree_decide

/-- The cell tree of the base case 229, words [11, 40] (7 terms). -/
noncomputable def tree229 : Cover.Tree Split :=
  .cert (certificate3310)

theorem tree229_ok : checkTree (spec 11 40) [] tree229 = true := by
  tree_decide

/-- The cell tree of the base case 230, words [11, 41] (180 terms). -/
noncomputable def tree230 : Cover.Tree Split :=
  .cert (certificate3311)

theorem tree230_ok : checkTree (spec 11 41) [] tree230 = true := by
  tree_decide

/-- The cell tree of the base case 231, words [12, 20] (4 terms). -/
noncomputable def tree231 : Cover.Tree Split :=
  .cert (certificate3312)

theorem tree231_ok : checkTree (spec 12 20) [] tree231 = true := by
  tree_decide

/-- The cell tree of the base case 232, words [12, 21] (4 terms). -/
noncomputable def tree232 : Cover.Tree Split :=
  .cert (certificate3313)

theorem tree232_ok : checkTree (spec 12 21) [] tree232 = true := by
  tree_decide

/-- The cell tree of the base case 233, words [12, 23] (4 terms). -/
noncomputable def tree233 : Cover.Tree Split :=
  .cert (certificate3314)

theorem tree233_ok : checkTree (spec 12 23) [] tree233 = true := by
  tree_decide

/-- The cell tree of the base case 234, words [12, 24] (4 terms). -/
noncomputable def tree234 : Cover.Tree Split :=
  .cert (certificate3315)

theorem tree234_ok : checkTree (spec 12 24) [] tree234 = true := by
  tree_decide

/-- The cell tree of the base case 235, words [12, 31] (6 terms). -/
noncomputable def tree235 : Cover.Tree Split :=
  .cert (certificate3316)

theorem tree235_ok : checkTree (spec 12 31) [] tree235 = true := by
  tree_decide

/-- The cell tree of the base case 236, words [12, 32] (6 terms). -/
noncomputable def tree236 : Cover.Tree Split :=
  .cert (certificate3317)

theorem tree236_ok : checkTree (spec 12 32) [] tree236 = true := by
  tree_decide

/-- The cell tree of the base case 237, words [12, 33] (199 terms). -/
noncomputable def tree237 : Cover.Tree Split :=
  .cert (certificate3318)

theorem tree237_ok : checkTree (spec 12 33) [] tree237 = true := by
  tree_decide

/-- The cell tree of the base case 238, words [12, 35] (6 terms). -/
noncomputable def tree238 : Cover.Tree Split :=
  .cert (certificate3319)

theorem tree238_ok : checkTree (spec 12 35) [] tree238 = true := by
  tree_decide

/-- The cell tree of the base case 239, words [12, 36] (6 terms). -/
noncomputable def tree239 : Cover.Tree Split :=
  .cert (certificate3320)

theorem tree239_ok : checkTree (spec 12 36) [] tree239 = true := by
  tree_decide

/-- The cell tree of the base case 240, words [12, 37] (191 terms). -/
noncomputable def tree240 : Cover.Tree Split :=
  .cert (certificate3321)

theorem tree240_ok : checkTree (spec 12 37) [] tree240 = true := by
  tree_decide

/-- The cell tree of the base case 241, words [12, 39] (6 terms). -/
noncomputable def tree241 : Cover.Tree Split :=
  .cert (certificate3322)

theorem tree241_ok : checkTree (spec 12 39) [] tree241 = true := by
  tree_decide

/-- The cell tree of the base case 242, words [12, 40] (6 terms). -/
noncomputable def tree242 : Cover.Tree Split :=
  .cert (certificate3323)

theorem tree242_ok : checkTree (spec 12 40) [] tree242 = true := by
  tree_decide

/-- The cell tree of the base case 243, words [12, 41] (209 terms). -/
noncomputable def tree243 : Cover.Tree Split :=
  .cert (certificate3324)

theorem tree243_ok : checkTree (spec 12 41) [] tree243 = true := by
  tree_decide

/-- The cell tree of the base case 244, words [13, 21] (4 terms). -/
noncomputable def tree244 : Cover.Tree Split :=
  .cert (certificate3325)

theorem tree244_ok : checkTree (spec 13 21) [] tree244 = true := by
  tree_decide

/-- The cell tree of the base case 245, words [13, 24] (4 terms). -/
noncomputable def tree245 : Cover.Tree Split :=
  .cert (certificate3326)

theorem tree245_ok : checkTree (spec 13 24) [] tree245 = true := by
  tree_decide

/-- The base cases of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((10, 31), tree209),
    ((10, 32), tree210),
    ((10, 33), tree211),
    ((10, 35), tree212),
    ((10, 36), tree213),
    ((10, 37), tree214),
    ((10, 39), tree215),
    ((10, 40), tree216),
    ((10, 41), tree217),
    ((11, 20), tree218),
    ((11, 21), tree219),
    ((11, 23), tree220),
    ((11, 24), tree221),
    ((11, 31), tree222),
    ((11, 32), tree223),
    ((11, 33), tree224),
    ((11, 35), tree225),
    ((11, 36), tree226),
    ((11, 37), tree227),
    ((11, 39), tree228),
    ((11, 40), tree229),
    ((11, 41), tree230),
    ((12, 20), tree231),
    ((12, 21), tree232),
    ((12, 23), tree233),
    ((12, 24), tree234),
    ((12, 31), tree235),
    ((12, 32), tree236),
    ((12, 33), tree237),
    ((12, 35), tree238),
    ((12, 36), tree239),
    ((12, 37), tree240),
    ((12, 39), tree241),
    ((12, 40), tree242),
    ((12, 41), tree243),
    ((13, 21), tree244),
    ((13, 24), tree245)]

theorem chunk8_ok : ∀ x ∈ chunk8, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree209_ok, tree210_ok, tree211_ok, tree212_ok, tree213_ok, tree214_ok, tree215_ok,
      tree216_ok, tree217_ok, tree218_ok, tree219_ok, tree220_ok, tree221_ok, tree222_ok,
      tree223_ok, tree224_ok, tree225_ok, tree226_ok, tree227_ok, tree228_ok, tree229_ok,
      tree230_ok, tree231_ok, tree232_ok, tree233_ok, tree234_ok, tree235_ok, tree236_ok,
      tree237_ok, tree238_ok, tree239_ok, tree240_ok, tree241_ok, tree242_ok, tree243_ok,
      tree244_ok, tree245_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
