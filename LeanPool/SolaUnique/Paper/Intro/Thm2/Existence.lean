/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm2.CenteredSolution
public import LeanPool.SolaUnique.Paper.Uniqueness.Transferlem
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Thm2: Existence -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm2#existence`: for balanced Neumann data,
the selection `uStar` is an absolute renormalized solution for the original field
and has zero mean. -/
theorem thm2.existence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (hbal : IsNeumannBalanced Ω hΩb p μ ℒ) :
    ∃ uStar : (Fin n → ℝ) → ℝ,
      IsNormalizedAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ uStar ∧
      IsNeumannLoadSelection Ω hΩb hΩL p hp hpn a μ ℒ uStar := by
  obtain ⟨_, _, C_P, _, _, _, hC_P, ν₂, Λ₂, _, _, hcentering⟩ :=
    centerlem p hp ν Λ hν hνΛ
  obtain ⟨centeredFields, perturbations, hsc, _, hrec⟩ := hcentering hpn Ω hΩb hΩc hΩL a ha hgrowth
    (fun _ => 1) aemeasurable_const (fun _ _ => le_rfl)
  let ξ : (Fin n → ℝ) → (Fin n → ℝ) := fun _ => 0
  have hξ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ 1 := by simp [ξ, len_zero]
  obtain ⟨_, hPf, hsc⟩ := hsc ξ aemeasurable_const hξ
  obtain ⟨hPfbd, hrec⟩ := hrec (fun _ _ => rfl)
  obtain ⟨hb, hbrate⟩ : SatisfiesCenteredStructure Ω p hp hpn ν₂ Λ₂ (centeredFields ξ) ∧
      IsCenteredFieldWithRecessionRate Ω p hp hpn (centeredFields ξ) := by
    obtain ⟨rate, hωbounded, hωmono, hωnonneg, hωrate, hωdini⟩ := hrate
    obtain ⟨hb, _, _, _, hbrate⟩ := hrec A hA hhom rate hωbounded hωmono hωnonneg hωrate hωdini
    exact ⟨hb, hbrate⟩
  have hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = centeredFields ξ x z + perturbations ξ x z := by
    filter_upwards [hsc] with x hx z
    simpa only [ξ, zero_add] using (hx z 0 0).1
  obtain ⟨uStar, G, Pu, hselect, hG, hPu, _, hcenter⟩ :=
    thm2.centered_solution Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
      (centeredFields ξ) (perturbations ξ) ν₂ Λ₂ C_P hsc1 hb hPf hC_P hPfbd hbrate μ ℒ hbal
  have htransfer := (transferlem Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
    (centeredFields ξ) (perturbations ξ) ν₂ Λ₂ C_P hsc1 hb hPf hC_P hPfbd hbrate).2 μ ℒ uStar G
        hG Pu fun φ => (hPu φ).2
  exact ⟨uStar, ⟨htransfer.mpr hcenter.1, hcenter.2⟩, hselect⟩

end PLaplace.Paper

end
