/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsLiftedSolution
public import LeanPool.SolaUnique.Paper.Existence.Lift
import LeanPool.SolaUnique.Paper.Existence.Shifted
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity

/-! # Thm1: Existence -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm1#existence`: solving the shifted problem
for the energy lift gives a lifted solution, which has trace `g` in the absolute
renormalized formulation. -/
theorem thm1.existence {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ u := by
  obtain ⟨u₀, ⟨htrace, henergy⟩, _⟩ :=
    (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hgrowth ℒ g).2
  let a₀ := fun x z => a x (WithLp.ofLp (u₀.grad x) + z) - a x (WithLp.ofLp (u₀.grad x))
  have hshift : IsEnergyLiftShift a u₀ a₀ := by
    intro D₀ hD₀
    filter_upwards [hD₀] with x hx z
    simp only [a₀, hx]
  obtain ⟨_, hshifted⟩ := lem_shifted p hp Λ
  obtain ⟨_, _, ⟨v, hv⟩, _⟩ :=
    hshifted Ω hΩb hΩc hΩL hpn ν hν hνΛ a ha hgrowth g ℒ μ u₀ htrace henergy a₀ hshift
  have habsolute :=
    ((prop_lift Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ).2
      u₀ htrace henergy a₀ hshift v hv).1
  refine ⟨fun x => u₀.value x + v x, habsolute, u₀, htrace, henergy, ?_⟩
  simpa only [a₀, add_sub_cancel_left] using hv

end PLaplace.Paper

end
