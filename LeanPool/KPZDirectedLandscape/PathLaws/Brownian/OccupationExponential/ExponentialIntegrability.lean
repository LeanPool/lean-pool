/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.BlockIteration

/-! Guarded real-exponential interfaces for [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A finite nonnegative exponential expectation gives ordinary
integrability and the same real bound. This is the guarded real interface
used in [BI-4.2], [BI-4.3], [BI-4.6], and [BI-4.8]. -/
theorem integrable_real_exponential_of_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X P) (hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤)
    (α : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (hb : (∫⁻ ω, EReal.exp (((α : ℝ≥0∞) * X ω).toEReal) ∂P) ≤ ENNReal.ofReal C) :
    Integrable (fun ω => Real.exp ((α : ℝ) * (X ω).toReal)) P ∧
      (∫ ω, Real.exp ((α : ℝ) * (X ω).toReal) ∂P) ≤ C := by
  have hm : AEMeasurable (fun ω => Real.exp ((α : ℝ) * (X ω).toReal)) P :=
    Real.measurable_exp.comp_aemeasurable (hX.ennreal_toReal.const_mul (α : ℝ))
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ Real.exp ((α : ℝ) * (X ω).toReal) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  have heq : (fun ω => EReal.exp (((α : ℝ≥0∞) * X ω).toEReal)) =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp ((α : ℝ) * (X ω).toReal)) := by
    filter_upwards [hfin] with ω hω
    have hp : (α : ℝ≥0∞) * X ω ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hω
    calc
      _ = ENNReal.ofReal (Real.exp (((α : ℝ≥0∞) * X ω).toReal)) :=
        congrArg EReal.exp (EReal.coe_ennreal_toReal hp).symm
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hi : Integrable (fun ω => Real.exp ((α : ℝ) * (X ω).toReal)) P := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
    exact ((lintegral_congr_ae heq.symm).trans_le hb).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hnonneg]
  exact (lintegral_congr_ae heq.symm).trans_le hb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- Conditioning at block endpoints gives a finite exponential moment
uniformly over all mass-one potentials and starts. The real exponential
has an integrable integrand. This is `C(T,α)` in [BI-4.2], applied to
Brownian bridge halves in [BI-4.3] and to Gibbs weights in [BI-4.6], [BI-4.8]. -/
theorem _root_.PathLaws.brownian_potentialOccupationExponential_le_provider
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (α : ℝ≥0) :
    (∀ᵐ ω ∂P,
      potentialOccupation V (fun u => d + B u ω 0) ≠ ⊤) ∧
    (∫⁻ ω, potentialOccupationExponential α V (fun u => d + B u ω 0) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T α) ∧
    Integrable (fun ω => Real.exp
      ((α : ℝ) * (potentialOccupation V (fun u => d + B u ω 0)).toReal)) P ∧
    (∫ ω, Real.exp
      ((α : ℝ) * (potentialOccupation V (fun u => d + B u ω 0)).toReal) ∂P) ≤
      occupationExponentialBound T α := by
  have hfin := (PathLaws.brownian_potentialOccupation_first_moment_provider hB V hV hmass d).2.mono
    (fun _ h => h.2)
  have hm := (brownian_ordered_moment_le hB V hV hmass d 1).1
  have heq : (fun ω => orderedPotentialOccupation V (fun u => d + B u ω 0) 1) =ᵐ[P]
      fun ω => potentialOccupation V (fun u => d + B u ω 0) := by
    filter_upwards [(PathLaws.brownian_potentialOccupation_factorial_moments_provider hB V hV hmass
      d 1).1] with ω hω
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] using hω.symm
  have hb := brownian_exponential_blocks hB V hV hmass d α
  have hC : 0 ≤ occupationExponentialBound T α := by unfold occupationExponentialBound; positivity
  have hr := integrable_real_exponential_of_lintegral_le _ (hm.congr heq) hfin α _ hC hb
  exact ⟨hfin, hb, hr.1, hr.2⟩


end PathLaws.OccupationExponential
