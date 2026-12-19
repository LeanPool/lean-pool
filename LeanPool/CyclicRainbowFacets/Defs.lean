/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

/-! # Moment-curve facets, Gale facets, and rainbow colorings

The research note cited below is Le, *Unique rainbow facets in cyclic-polytope triangulations
of the simplex*.
-/

@[expose] public section

namespace KSS2301

/-- The `D`-dimensional moment curve `γ_D : ℝ → ℝ^D`, `t ↦ (t, t², …, t^D)`
(Le, Research Note, Section 1). -/
def momentCurve (D : ℕ) (t : ℝ) : Fin D → ℝ :=
  fun k ↦ t ^ (k.val + 1)

/-- A `D`-element vertex subset `F ⊆ Fin n` is a facet of the `D`-dimensional cyclic polytope
`conv {γ_D(t₀), …, γ_D(t_{n-1})} ⊂ ℝ^D` (`t₀ < t₁ < … < t_{n-1}`, `1 ≤ D < n`) if there exists a
supporting affine hyperplane `a₀ + ∑_{k=0}^{D-1} a_k x_k = 0` vanishing on `γ_D(t_i)` for all
`i ∈ F` and strictly positive on `γ_D(t_j)` for all `j ∉ F` (Le, Research Note, Lemma 2).
For strictly ordered parameters, `gale_of_cyclic` derives Gale evenness from this condition. -/
def IsCyclicFacet {n : ℕ} (D : ℕ) (t : Fin n → ℝ) (F : Finset (Fin n)) : Prop :=
  F.card = D ∧
  ∃ (a₀ : ℝ) (a : Fin D → ℝ),
    (∀ i ∈ F, a₀ + ∑ k : Fin D, a k * momentCurve D (t i) k = 0) ∧
    (∀ j ∉ F, 0 < a₀ + ∑ k : Fin D, a k * momentCurve D (t j) k)

/-- A `D`-element set `F` satisfies Gale's evenness criterion if the number of elements of `F`
between any two vertices outside `F` is even. Gale's *Neighborly and Cyclic Polytopes*, Theorem 3,
proves the facet criterion in even dimension. Ziegler's *Lectures on Polytopes*, Theorem 0.7,
gives the criterion in all dimensions `D ≥ 2`. For `D = 1`, the condition picks out the two
endpoints of the interval. -/
def IsGaleFacet {n : ℕ} (D : ℕ) (F : Finset (Fin n)) : Prop :=
  F.card = D ∧
  ∀ x y : Fin n, x ∉ F → y ∉ F → x < y →
    Even ((F.filter (fun z ↦ x < z ∧ z < y)).card)

instance instDecidableIsGaleFacet {n : ℕ} (D : ℕ) (F : Finset (Fin n)) :
    Decidable (IsGaleFacet D F) := by
  unfold IsGaleFacet
  infer_instance

/-- A `(d + 1)`-vertex simplex `F` is rainbow under `col : Fin n → Fin (d + 1)` if its `d + 1`
vertices receive pairwise distinct labels (`arXiv:2301.03420v3`, Section 1, p. 2). -/
def IsRainbow {n d : ℕ} (col : Fin n → Fin (d + 1)) (F : Finset (Fin n)) : Prop :=
  F.card = d + 1 ∧ Set.InjOn col (F : Set (Fin n))

/-- Conjecture 5.2 of Kaiser, Stehlík, and Škrekovski (*Combinatorica* 44(5):1041–1051, 2024;
`arXiv:2301.03420v3`, Section 5, PDF p. 11): Problem 1.2 has an affirmative answer whenever `K` is
a triangulation of `Δ^d` associated with a cyclic polytope `P` (obtained from `∂P` by removing a
facet `τ` and projecting `∂P \ {τ}` into `conv(V(τ)) ≅ Δ^d`).

Ambient dimension indexing note: by Section 2 (p. 5) and Proof of Theorem 1.4 (p. 10, where
removing facet `σ₀` from the `4`-polytope `H₈` yields a triangulation of `Δ³`), `conv(V(τ))` is a
`d`-simplex `Δ^d` (`|V(τ)| = d + 1`) when `P` is a `(d + 1)`-dimensional cyclic polytope
`C(n, d + 1)` (`1 ≤ d`, `d + 2 ≤ n`; equivalently, a `D`-dimensional cyclic polytope `C(n, D)` with
`2 ≤ D < n` triangulates `Δ^{D - 1}`). Every vertex `u ∉ τ` of `C(n, d + 1)` projects strictly into
the interior of `conv(V(τ))`, so for any vertex enumeration `v : Fin (d + 1) → Fin n` of `τ`, a
Sperner labelling of `K` is a map `col : Fin n → Fin (d + 1)` satisfying `∀ k, col (v k) = k`. -/
def CyclicSpernerConjecture : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → d + 2 ≤ n →
    ∀ (t : Fin n → ℝ), StrictMono t →
      ∀ (τ σ : Finset (Fin n)),
        IsCyclicFacet (d + 1) t τ →
        IsCyclicFacet (d + 1) t σ →
        σ ≠ τ →
        ∀ (v : Fin (d + 1) → Fin n),
          Function.Injective v →
          Finset.univ.image v = τ →
          ∃ col : Fin n → Fin (d + 1),
            (∀ k : Fin (d + 1), col (v k) = k) ∧
            IsRainbow col σ ∧
            ∀ ρ : Finset (Fin n),
              IsCyclicFacet (d + 1) t ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow col ρ

end KSS2301

end
