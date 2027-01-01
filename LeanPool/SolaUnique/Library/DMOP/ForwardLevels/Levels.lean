/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Products.Full
public import LeanPool.SolaUnique.Library.DMOP.Products.Bands
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Variation
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.MeasureTests
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ProductIdentity
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampLimits
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.SideIdentities
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ExactLevel
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ProductLevels

/-!
# From tails or products to exact levels

Combine the tail and product implications to obtain the exact level
formulation under the DMOP field hypotheses.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- Under the DMOP field hypotheses, either the tail formulation (Definition 2.13) or the product
formulation (Definition 2.25) for the capacitary decomposition of `μ` gives the level formulation
(Definition 2.29) with the same `u, G, U`: level identities at every height `k > 0` and both
narrow limits. -/
theorem isLevel_of_isTail_or_isProduct {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (h : IsTail hn Ω hΩ p hp a μd μp μm u G U ∨ IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    IsLevel hn Ω hΩ p hp a μd μp μm u G U := by
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z :=
    hfield.mono fun x hx z => (hx.2.1 z).1
  have hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U :=
    h.elim (fun hT => isProduct_of_isTail hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm
      hd hT) id
  exact DL1_isLevel_of_isProduct hn Ω hΩ p hp a ν Λ k₀ ha hν hk₀ hfield μ μd μp μm hd hP
    (DL1_qe_finite hν hcoer hP)

end PLaplace.DMOP
