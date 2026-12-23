/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm1.Uniqueness
import LeanPool.SolaUnique.Library.Common.WeakGradient

/-! # Thm1: Selection -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem selects_congr_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : ℕ → SobolevSpace Ω p} {u v : (Fin n → ℝ) → ℝ}
    (h : Selects Ω hΩb p hp hpn a U u)
    (heq : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v) :
    Selects Ω hΩb p hp hpn a U v := by
  obtain ⟨G, hs, hq⟩ := h
  refine ⟨G, ?_, hq⟩
  intro s hs₁ hsStar
  obtain ⟨⟨hval, hgrad, hweak⟩, hvalLimit, hgradLimit⟩ := hs s hs₁ hsStar
  refine ⟨⟨MemLp.ae_eq heq hval, hgrad, hasWeakGradient_congr_ae hweak heq .rfl⟩, ?_, hgradLimit⟩
  convert hvalLimit using 1
  funext j
  exact eLpNorm_congr_ae (heq.symm.mono fun x hx => congrArg ((U j).value x - ·) hx)

/-- `thm1#selection`: every strict energy
approximation selects the absolute renormalized solution with trace `g`. -/
theorem thm1.selection {n : ℕ}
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
    ∀ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u →
      ∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
        Selects Ω hΩb p hp hpn a U u := by
  obtain ⟨uStar, hselect, hunique⟩ :=
    thm1.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ g ℒ
  intro u hu μs ℒs gs U hstrict
  exact selects_congr_value (hselect μs ℒs gs U hstrict) (hunique u hu).symm

end PLaplace.Paper

end
