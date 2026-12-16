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

/-! # Single-side cover, chunk 16

The cell trees of 12 base cases (2408 certificate terms), each checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySingleSide.Trees

open Heilbronn.CertificateData

open Cover Model

/-- The cell tree of the base case 508, words [42, 3] (243 terms). -/
noncomputable def tree508 : Cover.Tree Split :=
  .cert (certificate3591)

theorem tree508_ok : checkTree (spec 42 3) [] tree508 = true := by
  tree_decide

/-- The cell tree of the base case 509, words [42, 4] (189 terms). -/
noncomputable def tree509 : Cover.Tree Split :=
  .cert (certificate3592)

theorem tree509_ok : checkTree (spec 42 4) [] tree509 = true := by
  tree_decide

/-- The cell tree of the base case 510, words [42, 6] (207 terms). -/
noncomputable def tree510 : Cover.Tree Split :=
  .cert (certificate3593)

theorem tree510_ok : checkTree (spec 42 6) [] tree510 = true := by
  tree_decide

/-- The cell tree of the base case 511, words [42, 7] (227 terms). -/
noncomputable def tree511 : Cover.Tree Split :=
  .cert (certificate3594)

theorem tree511_ok : checkTree (spec 42 7) [] tree511 = true := by
  tree_decide

/-- The cell tree of the base case 512, words [42, 9] (140 terms). -/
noncomputable def tree512 : Cover.Tree Split :=
  .cert (certificate3595)

theorem tree512_ok : checkTree (spec 42 9) [] tree512 = true := by
  tree_decide

/-- The cell tree of the base case 513, words [42, 11] (141 terms). -/
noncomputable def tree513 : Cover.Tree Split :=
  .cert (certificate3596)

theorem tree513_ok : checkTree (spec 42 11) [] tree513 = true := by
  tree_decide

/-- The cell tree of the base case 514, words [42, 12] (167 terms). -/
noncomputable def tree514 : Cover.Tree Split :=
  .cert (certificate3597)

theorem tree514_ok : checkTree (spec 42 12) [] tree514 = true := by
  tree_decide

/-- The cell tree of the base case 515, words [42, 13] (181 terms). -/
noncomputable def tree515 : Cover.Tree Split :=
  .cert (certificate3598)

theorem tree515_ok : checkTree (spec 42 13) [] tree515 = true := by
  tree_decide

/-- The cell tree of the base case 516, words [42, 14] (188 terms). -/
noncomputable def tree516 : Cover.Tree Split :=
  .cert (certificate3599)

theorem tree516_ok : checkTree (spec 42 14) [] tree516 = true := by
  tree_decide

/-- The cell tree of the base case 517, words [42, 15] (402 terms). -/
noncomputable def tree517 : Cover.Tree Split :=
  .node (.tri 3 7 8) [.cert (certificate3600),
    .cert (certificate3601)]

theorem tree517_ok : checkTree (spec 42 15) [] tree517 = true := by
  tree_decide

/-- The cell tree of the base case 518, words [42, 17] (190 terms). -/
noncomputable def tree518 : Cover.Tree Split :=
  .cert (certificate3602)

theorem tree518_ok : checkTree (spec 42 17) [] tree518 = true := by
  tree_decide

/-- The cell tree of the base case 519, words [42, 18] (133 terms). -/
noncomputable def tree519 : Cover.Tree Split :=
  .cert (certificate3603)

theorem tree519_ok : checkTree (spec 42 18) [] tree519 = true := by
  tree_decide

/-- The base cases of chunk 16 with their trees. -/
noncomputable def chunk16 : List ((ℕ × ℕ) × Cover.Tree Split) :=
  [((42, 3), tree508),
    ((42, 4), tree509),
    ((42, 6), tree510),
    ((42, 7), tree511),
    ((42, 9), tree512),
    ((42, 11), tree513),
    ((42, 12), tree514),
    ((42, 13), tree515),
    ((42, 14), tree516),
    ((42, 15), tree517),
    ((42, 17), tree518),
    ((42, 18), tree519)]

theorem chunk16_ok : ∀ x ∈ chunk16, checkTree (spec x.1.1 x.1.2) [] x.2 = true := by
  simp only [chunk16, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨tree508_ok, tree509_ok, tree510_ok, tree511_ok, tree512_ok, tree513_ok, tree514_ok,
      tree515_ok, tree516_ok, tree517_ok, tree518_ok, tree519_ok⟩

end Heilbronn.Nine.SixBoundarySingleSide.Trees
