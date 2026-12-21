/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.FactorialMoment
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The exponential-series step of [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- At every finite nonnegative argument the extended exponential equals
its nonnegative power series, as used in [BI-4.2]. -/
theorem exp_toEReal_eq_tsum {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    EReal.exp x.toEReal = ∑' n : ℕ, x ^ n / (n.factorial : ℝ≥0∞) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp x.toReal
  rw [← Real.exp_eq_exp_ℝ] at hs
  calc
    _ = ENNReal.ofReal (Real.exp x.toReal) :=
      congrArg EReal.exp (EReal.coe_ennreal_toReal hx).symm
    _ = ∑' n : ℕ, ENNReal.ofReal (x.toReal ^ n / (n.factorial : ℝ)) := by
      rw [← hs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable
    _ = _ := by
      apply tsum_congr
      intro n
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < n.factorial),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
        ENNReal.ofReal_natCast]

/-- Factorial moments give a short-block exponential expectation at most
two when the geometric-series ratio is at most one half. This is the
series summation in [BI-4.2]. -/
theorem exponential_le_two_of_factorial_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X P) (hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤)
    (α : ℝ≥0) (M : ℝ≥0∞)
    (hmom : ∀ n : ℕ, (∫⁻ ω, X ω ^ n ∂P) ≤ (n.factorial : ℝ≥0∞) * M ^ n)
    (hsmall : (α : ℝ≥0∞) * M ≤ 2⁻¹) :
    (∫⁻ ω, EReal.exp (((α : ℝ≥0∞) * X ω).toEReal) ∂P) ≤ 2 := by
  have hseries : (fun ω => EReal.exp (((α : ℝ≥0∞) * X ω).toEReal)) =ᵐ[P]
      fun ω => ∑' n : ℕ, ((α : ℝ≥0∞) * X ω) ^ n / (n.factorial : ℝ≥0∞) := by
    filter_upwards [hfin] with ω hω
    exact exp_toEReal_eq_tsum (ENNReal.mul_ne_top (by finiteness) hω)
  -- Tonelli exchanges the nonnegative series with expectation.
  rw [lintegral_congr_ae hseries, lintegral_tsum
    (fun n => ((hX.const_mul (α : ℝ≥0∞)).pow_const n).div_const _)]
  calc
    _ ≤ ∑' n : ℕ, ((α : ℝ≥0∞) * M) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ = ((α : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞)) * ∫⁻ ω, X ω ^ n ∂P := by
          calc
            _ = ∫⁻ ω, ((α : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞)) * X ω ^ n ∂P := by
              apply lintegral_congr
              intro ω
              simp only [mul_pow, div_eq_mul_inv]
              ac_rfl
            _ = _ := lintegral_const_mul'' _ (hX.pow_const n)
        _ ≤ ((α : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞)) *
            ((n.factorial : ℝ≥0∞) * M ^ n) :=
          mul_le_mul le_rfl (hmom n) (by positivity) (by positivity)
        _ = _ := by
          have hn0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          have hnt : (n.factorial : ℝ≥0∞) ≠ ⊤ := by finiteness
          rw [div_eq_mul_inv]
          calc
            _ = ((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) *
                ((α : ℝ≥0∞) ^ n * M ^ n) := by ac_rfl
            _ = _ := by rw [ENNReal.inv_mul_cancel hn0 hnt, one_mul, ← mul_pow]
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
      ENNReal.tsum_le_tsum fun n => pow_le_pow_left' hsmall n
    _ = 2 := ENNReal.tsum_geometric_two

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- The exponential series and factorial moments bound one short block
by two whenever `α sqrt(T/π) ≤ 1/2`, uniformly over the start and potential.
This is the short-block estimate in [BI-4.2]. -/
theorem _root_.PathLaws.brownian_potentialOccupationExponential_short_block_provider
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1)
    (d : ℝ) (α : ℝ≥0)
    (hsmall : (α : ℝ) * Real.sqrt ((T : ℝ) / Real.pi) ≤ 1 / 2) :
    (∫⁻ ω, potentialOccupationExponential α V (fun u => d + B u ω 0) ∂P) ≤
      2 := by
  -- Order one gives measurability; the first moment gives finiteness.
  have horder := (brownian_ordered_moment_le hB V hV hmass d 1).1
  have heq := (PathLaws.brownian_potentialOccupation_factorial_moments_provider hB V hV hmass d 1).1
  have heq1 : (fun ω => potentialOccupation V (fun u => d + B u ω 0)) =ᵐ[P]
      (fun ω => orderedPotentialOccupation V (fun u => d + B u ω 0) 1) := by
    filter_upwards [heq] with ω hω
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] using hω
  have hm : AEMeasurable (fun ω => potentialOccupation V (fun u => d + B u ω 0)) P :=
    horder.congr heq1.symm
  have hfin := (PathLaws.brownian_potentialOccupation_first_moment_provider hB V hV hmass d).2.mono
    (fun _ h => h.2)
  have hratio : (α : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (α : ℝ)) α.2]
    exact (ENNReal.ofReal_le_ofReal hsmall).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos,
      one_div])
  exact exponential_le_two_of_factorial_moments _ hm hfin α _
    (fun n => (PathLaws.brownian_potentialOccupation_factorial_moments_provider hB V hV hmass d
      n).2.2) hratio


end PathLaws.OccupationExponential
