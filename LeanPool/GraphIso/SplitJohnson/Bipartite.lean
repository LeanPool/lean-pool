/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/

module

public import LeanPool.GraphIso.SplitJohnson.BipartiteValid
public import LeanPool.GraphIso.SplitJohnson.BipartiteCount
public import LeanPool.GraphIso.SplitJohnson.BipartiteRelabel

/- Relocated from the upstream GraphIso module tree for Lean Pool. -/

/-!
# A fixed-threshold adaptation of bipartite Split-or-Johnson

Helfgott's Proposition 5.7 assumes `|V₂| < β|V₁|` with `2/3 ≤ β < 1` and caps twin-class
sizes at `2|V₁|/3`. It supplies one output in polynomial time and a subgroup of
quasipolynomial index under which that output is canonical.
[Helfgott, Proposition 5.7](https://arxiv.org/pdf/1710.04574v1#page=26).

In the Lean adaptation, `V₂` consists of nonempty, pairwise disjoint cells. A fixed natural
threshold `t` satisfies `|V₂| ≤ t`, `|V₁| + 2 ≤ 2t`, `t < |V₁|`, and twin classes have size
at most `t`. It proves the choice tree `bsoj t V₁ V₂ A` is live and bounds its path count by
`2^{128 (⌈log₂ t⌉ + 2)²}`. Each reachable leaf is a colored `t`-partition of `V₁` or a Johnson
scheme embedded in `V₁` on more than `t` points. The choice tree is equivariant under
relabelling by `bipartite_split_or_johnson_relabel`.
-/

@[expose] public section

namespace GraphIso.SplitJohnson

open Finset Pointwise GraphIso.Coherent

variable {α : Type*} [DecidableEq α]

/-- **Fixed-threshold choice-tree adaptation of Helfgott's Proposition 5.7.** With the second
side and twin classes bounded by `t`, the tree is live, has the displayed path bound, and
certifies the output at each reachable leaf. -/
theorem bipartite_split_or_johnson {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (hcells : ∀ s ∈ V₂, s.Nonempty)
    (hdisj : ∀ s ∈ V₂, ∀ s' ∈ V₂, s ≠ s' → Disjoint s s') (hv : V₂.card ≤ t)
    (h₁ : V₁.card + 2 ≤ 2 * t) (h₂ : t < V₁.card)
    (htw : ∀ x ∈ V₁, (twinCls V₁ V₂ A x).card ≤ t) :
    (bsoj t V₁ V₂ A).Live ∧ (bsoj t V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 t + 2) ^ 2) ∧
      (bsoj t V₁ V₂ A).AllLeaves (ValidOut V₁ t) := by
  have h : BInv t V₁ V₂ A := ⟨hcells, hdisj, hv, h₁, h₂, htw⟩
  exact ⟨(bsoj_valid h).1, bsoj_count_le hv (by omega), (bsoj_valid h).2⟩

end GraphIso.SplitJohnson
