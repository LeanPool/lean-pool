/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block20

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleSide.Model
public import LeanPool.Heilbronn.Common.DataReader

/-! # Single-side cover, chunk 17

The cell trees of 12 base cases (1995 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 520, words [42, 19] (192 terms). -/
noncomputable def tree520 : Cover.Tree Split :=
  .cert (certificate3604)

theorem tree520_ok : checkTree (spec 42 19) [] tree520 = true := by
  tree_decide

/-- The cell tree of the base case 521, words [42, 20] (215 terms). -/
noncomputable def tree521 : Cover.Tree Split :=
  .cert (certificate3605)

theorem tree521_ok : checkTree (spec 42 20) [] tree521 = true := by
  tree_decide

/-- The cell tree of the base case 522, words [42, 21] (192 terms). -/
noncomputable def tree522 : Cover.Tree Split :=
  .cert (certificate3606)

theorem tree522_ok : checkTree (spec 42 21) [] tree522 = true := by
  tree_decide

/-- The cell tree of the base case 523, words [42, 23] (169 terms). -/
noncomputable def tree523 : Cover.Tree Split :=
  .cert (certificate3607)

theorem tree523_ok : checkTree (spec 42 23) [] tree523 = true := by
  tree_decide

/-- The cell tree of the base case 524, words [42, 24] (110 terms). -/
noncomputable def tree524 : Cover.Tree Split :=
  .cert (certificate3608)

theorem tree524_ok : checkTree (spec 42 24) [] tree524 = true := by
  tree_decide

/-- The cell tree of the base case 525, words [42, 26] (72 terms). -/
noncomputable def tree525 : Cover.Tree Split :=
  .cert (certificate3609)

theorem tree525_ok : checkTree (spec 42 26) [] tree525 = true := by
  tree_decide

/-- The cell tree of the base case 526, words [42, 27] (201 terms). -/
noncomputable def tree526 : Cover.Tree Split :=
  .cert (certificate3610)

theorem tree526_ok : checkTree (spec 42 27) [] tree526 = true := by
  tree_decide

/-- The cell tree of the base case 527, words [42, 28] (47 terms). -/
noncomputable def tree527 : Cover.Tree Split :=
  .cert (certificate3611)

theorem tree527_ok : checkTree (spec 42 28) [] tree527 = true := by
  tree_decide

/-- The cell tree of the base case 528, words [42, 29] (176 terms). -/
noncomputable def tree528 : Cover.Tree Split :=
  .cert (certificate3612)

theorem tree528_ok : checkTree (spec 42 29) [] tree528 = true := by
  tree_decide

/-- The cell tree of the base case 529, words [42, 30] (117 terms). -/
noncomputable def tree529 : Cover.Tree Split :=
  .cert (certificate3613)

theorem tree529_ok : checkTree (spec 42 30) [] tree529 = true := by
  tree_decide

/-- The cell tree of the base case 530, words [42, 31] (118 terms). -/
noncomputable def tree530 : Cover.Tree Split :=
  .cert (certificate3614)

theorem tree530_ok : checkTree (spec 42 31) [] tree530 = true := by
  tree_decide

/-- The cell tree of the base case 531, words [42, 32] (386 terms). -/
noncomputable def tree531 : Cover.Tree Split :=
  .node (.tri 4 7 8) [.cert (certificate3615),
    .cert (certificate3616)]

theorem tree531_ok : checkTree (spec 42 32) [] tree531 = true := by
  tree_decide

/-- The base cases of chunk 17 with their trees. -/
noncomputable def chunk17 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((42, 19), tree520),
    ((42, 20), tree521),
    ((42, 21), tree522),
    ((42, 23), tree523),
    ((42, 24), tree524),
    ((42, 26), tree525),
    ((42, 27), tree526),
    ((42, 28), tree527),
    ((42, 29), tree528),
    ((42, 30), tree529),
    ((42, 31), tree530),
    ((42, 32), tree531)]

theorem chunk17_ok : ∀ x ∈ chunk17, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk17, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree520_ok, tree521_ok, tree522_ok, tree523_ok, tree524_ok, tree525_ok, tree526_ok,
      tree527_ok, tree528_ok, tree529_ok, tree530_ok, tree531_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
