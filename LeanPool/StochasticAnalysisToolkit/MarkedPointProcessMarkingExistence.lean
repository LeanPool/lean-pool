/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMarking
import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence

/-!
# Existence of Poisson points on a general mark space

Mark a Poisson process with independent marks to construct a process of unit intensity for
any nonzero finite reference measure, without a standard Borel assumption on the marks.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-- **Poisson points with marks in any measurable space.** For a finite measure `ν ≠ 0` there is a
marked point process of intensity `1` with respect to `ν`, on every `[0, τ]`. -/
theorem exists_hasPredictableIntensity_one (ν : Measure E) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ (P : Measure ((ℕ → ℝ≥0∞ × Unit) × (ℕ → E))) (𝓕 : Filtration ℝ≥0∞ inferInstance)
      (T : ℕ → (ℕ → ℝ≥0∞ × Unit) × (ℕ → E) → ℝ≥0∞) (Z : ℕ → (ℕ → ℝ≥0∞ × Unit) × (ℕ → E) → E),
      IsProbabilityMeasure P ∧
        ∀ τ, 0 ≤ τ → HasPredictableIntensity P 𝓕 T Z ν (fun _ => 1) τ := by
  let m : ℝ≥0 := (ν univ).toNNReal
  have hm : (m : ℝ≥0∞) = ν univ := ENNReal.coe_toNNReal (measure_ne_top ν _)
  have hm0 : ν univ ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.1 h)
  let ρ : Measure E := (ν univ)⁻¹ • ν
  have hρ : IsProbabilityMeasure ρ :=
    ⟨by simp [ρ, ENNReal.inv_mul_cancel hm0 (measure_ne_top ν _)]⟩
  have e : ((m • Measure.dirac ()).prod ρ).map Prod.snd = ν := by
    rw [Measure.map_snd_prod, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one, hm, smul_smul, ENNReal.mul_inv_cancel hm0 (measure_ne_top ν _), one_smul]
  obtain ⟨P, 𝓕, T, Z, lam, hP, H, -, hl, -⟩ := exists_hasPredictableIntensity
    (m • Measure.dirac ()) (y := fun _ _ => 1) (fun _ => measurable_const) (ε := 1) (C := 1)
    one_pos (fun _ _ => le_rfl) fun _ _ => le_rfl
  have hl' : lam = fun _ => 1 := funext fun x => le_antisymm (hl x).2 (hl x).1
  subst hl'
  exact ⟨P.prod (Measure.infinitePi fun _ => ρ), _, _, _, inferInstance, fun τ hτ =>
    e ▸ ((H τ hτ).marking ρ).map_mark (lam := fun _ => 1) measurable_snd
      (@measurable_const _ _ _ (predictableMark _) _)⟩

end ProbabilityTheory.MarkedPointProcess
