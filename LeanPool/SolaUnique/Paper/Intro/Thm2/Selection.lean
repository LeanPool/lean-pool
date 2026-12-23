/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm2.Existence
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Uniqueness
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-! # Thm2: Selection -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- Changing the representative of the selected value preserves both convergence claims. -/
private theorem selects_congr_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {U : ℕ → SobolevSpace Ω p}
    {u v : (Fin n → ℝ) → ℝ} (huv : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    (hu : Selects Ω hΩb p hp hpn a U u) : Selects Ω hΩb p hp hpn a U v := by
  obtain ⟨G, hSob, hflux⟩ := hu
  refine ⟨G, ?_, hflux⟩
  intro s hs hsStar
  obtain ⟨hmem, hconv, hconv_grad⟩ := hSob s hs hsStar
  refine ⟨⟨(memLp_congr_ae huv).1 hmem.1, hmem.2.1,
    hasWeakGradient_congr_ae hmem.2.2 huv Filter.EventuallyEq.rfl⟩,
    ?_, hconv_grad⟩
  convert hconv using 1
  funext j
  apply eLpNorm_congr_ae
  filter_upwards [huv] with x hx
  rw [hx]

/-- `thm2#selection`: every strict energy
approximation for the original field selects the normalized Neumann solution. -/
theorem thm2.selection {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hbal : IsNeumannBalanced Ω hΩb p μ ℒ)
    (uStar : (Fin n → ℝ) → ℝ)
    (huStar : IsNormalizedAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ uStar) :
    ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U →
      Selects Ω hΩb p hp hpn a U uStar := by
  intro μs ℒs U hU
  obtain ⟨u, hu, hselect⟩ := thm2.existence Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
    hA hhom hrate μ ℒ hbal
  have heu := thm2.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
    μ ℒ hbal uStar huStar u hu
  exact selects_congr_value heu (hselect μs ℒs U hU)

end PLaplace.Paper

end
