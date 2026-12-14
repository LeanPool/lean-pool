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

/-! # Single-side cover, chunk 18

The cell trees of 4 base cases (940 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 532, words [42, 33] (681 terms). -/
noncomputable def tree532 : Cover.Tree Split :=
  .node (.tri 3 7 8) [.node (.tri 4 7 8) [.cert (certificate3617),
      .cert (certificate3619)],
    .node (.tri 4 7 8) [.cert (certificate3618),
      .cert (certificate3620)]]

theorem tree532_ok : checkTree (spec 42 33) [] tree532 = true := by
  tree_decide

/-- The cell tree of the base case 533, words [42, 35] (128 terms). -/
noncomputable def tree533 : Cover.Tree Split :=
  .cert (certificate3621)

theorem tree533_ok : checkTree (spec 42 35) [] tree533 = true := by
  tree_decide

/-- The cell tree of the base case 534, words [42, 36] (67 terms). -/
noncomputable def tree534 : Cover.Tree Split :=
  .cert (certificate3622)

theorem tree534_ok : checkTree (spec 42 36) [] tree534 = true := by
  tree_decide

/-- The cell tree of the base case 535, words [42, 37] (64 terms). -/
noncomputable def tree535 : Cover.Tree Split :=
  .cert (certificate3623)

theorem tree535_ok : checkTree (spec 42 37) [] tree535 = true := by
  tree_decide

/-- The base cases of chunk 18 with their trees. -/
noncomputable def chunk18 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((42, 33), tree532),
    ((42, 35), tree533),
    ((42, 36), tree534),
    ((42, 37), tree535)]

theorem chunk18_ok : ∀ x ∈ chunk18, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk18, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree532_ok, tree533_ok, tree534_ok, tree535_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
