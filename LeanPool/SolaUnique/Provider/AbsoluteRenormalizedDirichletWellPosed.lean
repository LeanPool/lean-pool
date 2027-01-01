/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm1.ApproximationsExist
public import LeanPool.SolaUnique.Paper.Intro.Thm1.ClassEquality
public import LeanPool.SolaUnique.Paper.Intro.Thm1.Selection

/-! # Provider: Absolute Renormalized Dirichlet Well Posed -/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Provider

/-- `thm1`: the signed Dirichlet problem. -/
theorem absoluteRenormalized_dirichlet_wellPosed {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v ↔
        IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ v) ∧
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
        Selects Ω hΩb p hp hpn a U u) ∧
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
        (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
          tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g
          (fun j => (volume.comap
            (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f j x))
          (fun _ => ℒ) (fun _ => g) U := by
  obtain ⟨u, hu, _⟩ := Paper.thm1.existence Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA
      hhom hrate μ g ℒ
  obtain ⟨uStar, _, hunique⟩ := Paper.thm1.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha
      hgrowth hA hhom hrate μ g ℒ
  refine ⟨u, hu, fun v hv => (hunique v hv).trans (hunique u hu).symm, ?_, ?_, ?_⟩
  · exact Paper.thm1.class_equality Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom
      hrate μ g ℒ
  · exact Paper.thm1.selection Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ
      g ℒ u hu
  · exact Paper.thm1.approximations_exist Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA
      hhom hrate μ g ℒ

end PLaplace.Provider

end
