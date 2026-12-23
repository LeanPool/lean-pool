/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Foundations
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergySolutions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximatingSequence
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.RellichCompactness
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.TruncationCompactness
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientConvergence
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LimitOfTruncations
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductIdentity
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTermLimits
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LipschitzTests
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergyTermLimit
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.StabilityReduction
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.CapacityCutoffs
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ConcentrationTests
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ConcentrationLimits
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Concentration
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.NearCarrierEnergy
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.StripTests
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.BoccardoMuratTest
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.AwayCarrierEnergy
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergyLimsup
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.StrongConvergence

/-!
# Existence of DMOP tail solutions

The approximating energy solutions concentrate at the polar carriers and
their truncations converge strongly. These two limits give the product
identity and hence a zero-Dirichlet tail solution.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- For `n ≥ 2`, a bounded open `Ω`, `1 < p ≤ n`, every finite signed measure `μ` on `Ω` with
capacitary decomposition `(μd, μp, μm)` and every coercive, strictly monotone Carathéodory field
with `|a(x, z)| ≤ Λ (k₀(x) + |z|^{p-1})`, `0 ≤ k₀ ∈ Lᵖ'(Ω)`, admits `u, G, U` satisfying the
zero-Dirichlet tail predicate for that triple. -/
theorem exists_isTail {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm) :
    ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsTail hn Ω hΩ p hp a μd μp μm u G U :=
  DE1_exists_isTail_of_termLimits hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
    fun f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 σ u G U hσ hu hG hU hmom =>
      ⟨id, strictMono_id,
        DE1_concentration_of_approx hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
          f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 σ u G U hσ hu hG hU hmom,
        DE1_trunc_strong_of_approx hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
          f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 σ u G U hσ hu hG hU hmom⟩

end PLaplace.DMOP

end
