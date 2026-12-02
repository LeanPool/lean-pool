/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform bounds from local bounds on a compact set

A neighborhood bound at each parameter can be made uniform on a compact parameter set when it
persists after decreasing its positive real constant and increasing its natural-number
threshold. The interiors of the local validity sets form a directed open cover indexed by
`(δ, N)`, so compactness (`IsCompact.elim_directed_cover`) yields one uniform pair `(δ, N)`.
This is the compactness step in the gap argument of arXiv:1010.3732, Appendix A; its gap form is
`IsCompact.exists_uniform_isGapped`.

Moved from TNLean, `TNLean/Algebra/CompactGapBounds.lean` at commit `414a18fb88`, with no change
to the statement.

## Main results

* `IsCompact.exists_uniform_pos_nat_bounds` — a positive constant and a threshold, valid locally
  at every point of a compact set, chosen uniformly.
* `Filter.eventually_forall_le_of_tendsto_all_selections`: uniform upper bounds from convergence
  along all selections.
-/

@[expose] public section

section CompactUniformBounds

open scoped Topology

namespace IsCompact

/-- A positive constant and a natural-number threshold, valid locally at
every point of a compact set, can be chosen uniformly when the assertion is
monotone under weakening these bounds. Source: arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_pos_nat_bounds {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (P : ℝ → ℕ → X → Prop)
    (hδ : ∀ {δ δ' : ℝ} {N : ℕ} {x : X}, δ ≤ δ' → P δ' N x → P δ N x)
    (hN : ∀ {δ : ℝ} {N N' : ℕ} {x : X}, N ≤ N' → P δ N x → P δ N' x)
    (hlocal : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∃ N : ℕ, ∀ᶠ y in 𝓝 x, P δ N y) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ x ∈ S, P δ N x := by
  let U : { δ : ℝ // 0 < δ } × ℕ → Set X := fun p ↦ interior {y | P p.1.1 p.2 y}
  have : Nonempty ({ δ : ℝ // 0 < δ } × ℕ) := ⟨(⟨1, zero_lt_one⟩, 0)⟩
  have hcover : S ⊆ ⋃ p, U p := fun x hx ↦ by
    obtain ⟨δ, hδpos, N, hnear⟩ := hlocal x hx
    exact Set.mem_iUnion.mpr ⟨(⟨δ, hδpos⟩, N), mem_interior_iff_mem_nhds.mpr hnear⟩
  have hdir : Directed (· ⊆ ·) U := fun ⟨⟨δ₁, h₁⟩, N₁⟩ ⟨⟨δ₂, h₂⟩, N₂⟩ ↦
    ⟨(⟨min δ₁ δ₂, lt_min h₁ h₂⟩, max N₁ N₂),
      interior_mono fun _ hy ↦ hN (le_max_left _ _) (hδ (min_le_left _ _) hy),
      interior_mono fun _ hy ↦ hN (le_max_right _ _) (hδ (min_le_right _ _) hy)⟩
  obtain ⟨⟨⟨δ, hδpos⟩, N⟩, hsub⟩ :=
    hS.elim_directed_cover U (fun _ ↦ isOpen_interior) hcover hdir
  exact ⟨δ, hδpos, N, fun x hx ↦ interior_subset (hsub hx)⟩

end IsCompact

end CompactUniformBounds

section UniformSelectionBounds

/-!
## Uniform upper bounds from convergence along all selections

Suppose a real-valued family \(e_i(x)\) tends to zero along every choice
\(x_i\) of its auxiliary parameter. Then, for every positive tolerance,
all auxiliary parameters satisfy the upper bound eventually. The index
filter is arbitrary and the nonempty parameter space has no topology.

This elementary selection argument turns limits with an arbitrarily varying auxiliary
parameter into one common bound. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma commutation (ii), lines 2442--2531; only the uniformization implication is proved here.

Moved from TNLean, `TNLean/Algebra/UniformSelectionBounds.lean` at commit `49b78ed821`
(Apache-2.0). Changes: docstrings only.
-/

namespace Filter

/-- Convergence to zero along every choice of the auxiliary parameter gives
an eventual uniform upper bound. Neither countability of the parameter space
nor nonnegativity of the family is required. Source: the uniform projection
comparison in Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (ii),
lines 2442--2531; this is the elementary selection implication used there. -/
theorem eventually_forall_le_of_tendsto_all_selections
    {ι X : Type*} [Nonempty X] {f : Filter ι}
    (e : ι → X → ℝ)
    (h : ∀ x : ι → X, Tendsto (fun i => e i (x i)) f (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in f, ∀ x, e i x ≤ ε := by
  classical
  have hChoice : ∀ i, ∃ x, e i x ≤ ε → ∀ y, e i y ≤ ε := by
    intro i
    by_cases hi : ∀ y, e i y ≤ ε
    · exact ⟨Classical.arbitrary X, fun _ => hi⟩
    · rcases not_forall.mp hi with ⟨x, hx⟩
      exact ⟨x, fun hle => (hx hle).elim⟩
  choose x hx using hChoice
  exact ((h x).eventually (Iio_mem_nhds hε)).mono fun i hi => hx i hi.le

end Filter

end UniformSelectionBounds
