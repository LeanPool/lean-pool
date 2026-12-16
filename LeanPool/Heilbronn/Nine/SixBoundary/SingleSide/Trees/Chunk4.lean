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

/-! # Single-side cover, chunk 4

The cell trees of 20 base cases (2392 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 104, words [5, 17] (202 terms). -/
noncomputable def tree104 : Cover.Tree Split :=
  .cert (certificate3185)

theorem tree104_ok : checkTree (spec 5 17) [] tree104 = true := by
  tree_decide

/-- The cell tree of the base case 105, words [5, 18] (200 terms). -/
noncomputable def tree105 : Cover.Tree Split :=
  .cert (certificate3186)

theorem tree105_ok : checkTree (spec 5 18) [] tree105 = true := by
  tree_decide

/-- The cell tree of the base case 106, words [5, 19] (169 terms). -/
noncomputable def tree106 : Cover.Tree Split :=
  .cert (certificate3187)

theorem tree106_ok : checkTree (spec 5 19) [] tree106 = true := by
  tree_decide

/-- The cell tree of the base case 107, words [5, 20] (3 terms). -/
noncomputable def tree107 : Cover.Tree Split :=
  .cert (certificate3188)

theorem tree107_ok : checkTree (spec 5 20) [] tree107 = true := by
  tree_decide

/-- The cell tree of the base case 108, words [5, 21] (3 terms). -/
noncomputable def tree108 : Cover.Tree Split :=
  .cert (certificate3189)

theorem tree108_ok : checkTree (spec 5 21) [] tree108 = true := by
  tree_decide

/-- The cell tree of the base case 109, words [5, 23] (181 terms). -/
noncomputable def tree109 : Cover.Tree Split :=
  .cert (certificate3190)

theorem tree109_ok : checkTree (spec 5 23) [] tree109 = true := by
  tree_decide

/-- The cell tree of the base case 110, words [5, 24] (168 terms). -/
noncomputable def tree110 : Cover.Tree Split :=
  .cert (certificate3191)

theorem tree110_ok : checkTree (spec 5 24) [] tree110 = true := by
  tree_decide

/-- The cell tree of the base case 111, words [5, 26] (81 terms). -/
noncomputable def tree111 : Cover.Tree Split :=
  .cert (certificate3192)

theorem tree111_ok : checkTree (spec 5 26) [] tree111 = true := by
  tree_decide

/-- The cell tree of the base case 112, words [5, 27] (153 terms). -/
noncomputable def tree112 : Cover.Tree Split :=
  .cert (certificate3193)

theorem tree112_ok : checkTree (spec 5 27) [] tree112 = true := by
  tree_decide

/-- The cell tree of the base case 113, words [5, 28] (81 terms). -/
noncomputable def tree113 : Cover.Tree Split :=
  .cert (certificate3194)

theorem tree113_ok : checkTree (spec 5 28) [] tree113 = true := by
  tree_decide

/-- The cell tree of the base case 114, words [5, 29] (213 terms). -/
noncomputable def tree114 : Cover.Tree Split :=
  .cert (certificate3195)

theorem tree114_ok : checkTree (spec 5 29) [] tree114 = true := by
  tree_decide

/-- The cell tree of the base case 115, words [5, 30] (203 terms). -/
noncomputable def tree115 : Cover.Tree Split :=
  .cert (certificate3196)

theorem tree115_ok : checkTree (spec 5 30) [] tree115 = true := by
  tree_decide

/-- The cell tree of the base case 116, words [5, 31] (3 terms). -/
noncomputable def tree116 : Cover.Tree Split :=
  .cert (certificate3197)

theorem tree116_ok : checkTree (spec 5 31) [] tree116 = true := by
  tree_decide

/-- The cell tree of the base case 117, words [5, 32] (3 terms). -/
noncomputable def tree117 : Cover.Tree Split :=
  .cert (certificate3198)

theorem tree117_ok : checkTree (spec 5 32) [] tree117 = true := by
  tree_decide

/-- The cell tree of the base case 118, words [5, 33] (3 terms). -/
noncomputable def tree118 : Cover.Tree Split :=
  .cert (certificate3199)

theorem tree118_ok : checkTree (spec 5 33) [] tree118 = true := by
  tree_decide

/-- The cell tree of the base case 119, words [5, 35] (81 terms). -/
noncomputable def tree119 : Cover.Tree Split :=
  .cert (certificate3200)

theorem tree119_ok : checkTree (spec 5 35) [] tree119 = true := by
  tree_decide

/-- The cell tree of the base case 120, words [5, 36] (189 terms). -/
noncomputable def tree120 : Cover.Tree Split :=
  .cert (certificate3201)

theorem tree120_ok : checkTree (spec 5 36) [] tree120 = true := by
  tree_decide

/-- The cell tree of the base case 121, words [5, 37] (203 terms). -/
noncomputable def tree121 : Cover.Tree Split :=
  .cert (certificate3202)

theorem tree121_ok : checkTree (spec 5 37) [] tree121 = true := by
  tree_decide

/-- The cell tree of the base case 122, words [5, 39] (81 terms). -/
noncomputable def tree122 : Cover.Tree Split :=
  .cert (certificate3203)

theorem tree122_ok : checkTree (spec 5 39) [] tree122 = true := by
  tree_decide

/-- The cell tree of the base case 123, words [5, 40] (172 terms). -/
noncomputable def tree123 : Cover.Tree Split :=
  .cert (certificate3204)

theorem tree123_ok : checkTree (spec 5 40) [] tree123 = true := by
  tree_decide

/-- The base cases of chunk 4 with their trees. -/
noncomputable def chunk4 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((5, 17), tree104),
    ((5, 18), tree105),
    ((5, 19), tree106),
    ((5, 20), tree107),
    ((5, 21), tree108),
    ((5, 23), tree109),
    ((5, 24), tree110),
    ((5, 26), tree111),
    ((5, 27), tree112),
    ((5, 28), tree113),
    ((5, 29), tree114),
    ((5, 30), tree115),
    ((5, 31), tree116),
    ((5, 32), tree117),
    ((5, 33), tree118),
    ((5, 35), tree119),
    ((5, 36), tree120),
    ((5, 37), tree121),
    ((5, 39), tree122),
    ((5, 40), tree123)]

theorem chunk4_ok : ∀ x ∈ chunk4, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree104_ok, tree105_ok, tree106_ok, tree107_ok, tree108_ok, tree109_ok, tree110_ok,
      tree111_ok, tree112_ok, tree113_ok, tree114_ok, tree115_ok, tree116_ok, tree117_ok,
      tree118_ok, tree119_ok, tree120_ok, tree121_ok, tree122_ok, tree123_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
