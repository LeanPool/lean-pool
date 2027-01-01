/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop
import LeanPool.SolaUnique.Paper.Prelim.Centerlem
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Thm1: Uniqueness -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm1#uniqueness`: every absolute renormalized
Dirichlet solution agrees almost everywhere with the selection `uStar` of Proposition
`mainprop`. The selection property identifies the witness furnished by that proposition. -/
theorem thm1.uniqueness {n : ℕ}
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
    ∃ uStar : (Fin n → ℝ) → ℝ,
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
        Selects Ω hΩb p hp hpn a U uStar) ∧
      ∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uStar := by
  obtain ⟨ν₁, Λ₁, C_P, _, _, _, hC_P, ν₂, Λ₂, _, _, hcenter⟩ :=
    centerlem p hp ν Λ hν hνΛ
  obtain ⟨b, P, hproperties, _, hunit⟩ :=
    hcenter hpn Ω hΩb hΩc hΩL a ha hgrowth (fun _ => 1) aemeasurable_const
      (fun _ _ => le_rfl)
  obtain ⟨_, hP, hdecomp⟩ :=
    hproperties (fun _ => 0) aemeasurable_const (fun _ _ => by simp [len_zero])
  obtain ⟨hPbound, hcentered⟩ := hunit (fun _ _ => rfl)
  obtain ⟨modulus, hωbounded, hωmono, hωnonneg, hωrate, hωDini⟩ := hrate
  obtain ⟨hb, _, _, _, hbrate⟩ :=
    hcentered A hA hhom modulus hωbounded hωmono hωnonneg hωrate hωDini
  have heq : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = b (fun _ => 0) x z + P (fun _ => 0) x z := by
    filter_upwards [hdecomp] with x hx z
    simpa only [zero_add] using (hx z 0 0).1
  obtain ⟨hDirichlet, _⟩ :=
    mainprop Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom
      ⟨modulus, hωbounded, hωmono, hωnonneg, hωrate, hωDini⟩
      (b (fun _ => 0)) (P (fun _ => 0)) ν₂ Λ₂ C_P heq hb hP hC_P hPbound hbrate
  obtain ⟨uStar, hselect, _, _, hunique⟩ := hDirichlet μ ℒ g
  exact ⟨uStar, hselect, hunique⟩

end PLaplace.Paper

end
