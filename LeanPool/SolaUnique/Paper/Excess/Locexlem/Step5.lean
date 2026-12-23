/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step1
public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step2
public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step3
public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step4

/-!
# locexlem#step5. Concentration, singularity and null sets
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

variable {d : Data p Q} {N A : Set Q} {μ : Measure Q} {f : Bool → Q → ℝ}

private theorem null_of_zero (H : Setup d N μ A f) (b : Bool) (E : Set Q)
    (hz : ∀ x ∈ E, x ∉ A → f b x = 0) : d.β b E = 0 := by
  rw [← H.rn b, ← compl_mem_ae_iff]
  apply (ae_withDensity_iff (H.meas b).ennreal_ofReal).mpr
  filter_upwards [show Aᶜ ∈ ae μ from compl_mem_ae_iff.mpr H.null] with x hx hne
  exact fun he => hne (by rw [hz x he hx, ENNReal.ofReal_zero])

private theorem zero_on (H : Setup d N μ A f) (E : Set Q)
    (hz : ∀ x ∈ E, x ∉ A → f true x = 0 ∧ f false x = 0) :
    d.β true E = 0 ∧ d.β false E = 0 :=
  ⟨null_of_zero H true E fun x hx ha => (hz x hx ha).1,
   null_of_zero H false E fun x hx ha => (hz x hx ha).2⟩

/-- `locexlem#step5`. The very same polar Borel N from
Step 1 carries both measures. Their densities separate the signs, and the zero-fraction
condition forces both measures to vanish on E. -/
theorem step5 (H : Setup d N μ A f) :
    (d.β true Nᶜ = 0 ∧ d.β false Nᶜ = 0) ∧ d.β true ⟂ₘ d.β false ∧
    ∀ E : Set Q, MeasurableSet E → (∀ x ∈ E, ZeroFraction d x) →
      d.β true E = 0 ∧ d.β false E = 0 := by
  refine ⟨zero_on H Nᶜ (fun x hx => step2 H x hx), ?_, ?_⟩
  · let S := {x | 0 < f false x}
    refine ⟨S, measurableSet_lt measurable_const (H.meas false),
      null_of_zero H true S ?_, null_of_zero H false Sᶜ ?_⟩
    · intro x hx ha
      by_cases hn : x ∈ N
      · have hm := (step3 H x hn ha).1
        exact le_antisymm ((min_le_iff.mp hm.le).resolve_right (not_le.mpr hx)) (H.nn _ _)
      · exact (step2 H x hn ha).1
    · intro x hx _
      exact le_antisymm (le_of_not_gt hx) (H.nn _ _)
  · intro E hE hz
    refine zero_on H E fun x hx ha => ?_
    by_cases hn : x ∈ N
    · exact (step4 H E hE hz x hx hn ha).2
    · exact step2 H x hn ha

end PLaplace.Paper.locexlem

end

end
