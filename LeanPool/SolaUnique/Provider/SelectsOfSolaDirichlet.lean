/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm3.SolaIdentification
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Provider: Selects Of Sola Dirichlet -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Provider

/-- Theorem `thm3` (SOLA for the homogeneous Dirichlet problem). -/
theorem selects_of_sola_dirichlet {n : ℕ}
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
    (ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ)
    (hf : ∀ j, MemLp (f j) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfbd : ∃ M : NNReal, ∀ j,
      eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (M : ENNReal))
    (hfconv : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * f j x) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a
      ((volume.comap (Subtype.val :
        ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
          (fun x => f j (x : Fin n → ℝ))) 0 0 (U j)) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have happ : Paper.IsSolaApproximation Ω p hp hpn μ f :=
    ⟨fun j => (hf j).mono_exponent le_top, hfbd, hfconv⟩
  obtain ⟨u, hu, _, hselect, _⟩ := Paper.thm3.density_reduction Ω hΩb hΩc hΩL p hp hpn
    ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ f happ U hU
  have huDMOP := (Paper.thm3.sola_identification Ω hΩb hΩc hΩL p hp hpn
    ν Λ hν hνΛ a A ha hgrowth hA hhom hrate ha0 μ u hu).1
  obtain ⟨_, hequiv, _, _, huniq⟩ := (Paper.thm1.homogeneous_dmop Ω hΩb hΩc hΩL p hp hpn
    ν Λ hν hνΛ a A ha hgrowth hA hhom hrate ha0).2 μ
  refine ⟨u, hu, ?_, hselect⟩
  intro v hv
  exact (huniq v ((hequiv v).mp hv)).trans (huniq u huDMOP).symm

end PLaplace.Provider

end
