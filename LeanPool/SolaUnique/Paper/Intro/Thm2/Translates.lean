/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Uniqueness

/-! # Thm2: Translates -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `thm2#translates`: subtracting the mean of any
Neumann solution gives `uStar` almost everywhere, and every constant translate of `uStar`
is a solution. -/
theorem thm2.translates {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (∀ v : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v →
      (fun x => v x - (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (Ω : Set (Fin n → ℝ)), v y) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uStar) ∧
    (∀ c : ℝ, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ
      (fun x => uStar x + c)) := by
  constructor
  · intro v hv
    let m := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), v x
    have hv_int := defsol.neumann_normalized.integrable hv
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hvol : 0 < volume.real (Ω : Set (Fin n → ℝ)) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩc.nonempty).ne' hΩb.measure_lt_top.ne
    have hz : (∫ x in (Ω : Set (Fin n → ℝ)), (v x - m)) = 0 := by
      rw [integral_sub hv_int (integrable_const m), setIntegral_const, smul_eq_mul]
      dsimp [m]
      rw [mul_inv_cancel_left₀ hvol.ne', sub_self]
    have hsol : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ
        (fun x => v x - m) := by
      simpa only [sub_eq_add_neg] using
        (lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth μ ℒ v hv).2.2.2.2 (-m)
    exact thm2.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
      μ ℒ hbal uStar huStar _ ⟨hsol, hz⟩
  · exact (lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth μ ℒ
      uStar huStar.1).2.2.2.2

end PLaplace.Paper

end
