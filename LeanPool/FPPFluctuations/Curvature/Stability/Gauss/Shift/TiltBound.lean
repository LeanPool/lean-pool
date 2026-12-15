/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Shift.Tilt

/-! A variance-scaled bound for Gaussian tilt derivatives. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem gaussShift_hasLaw_standardize {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {s : ℝ≥0} (hs : s ≠ 0) (hZ : HasLaw Z (gaussianReal 0 s) μ) :
    HasLaw (fun ω => Z ω / Real.sqrt s) (gaussianReal 0 1) μ := by
  have hv : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hv' : (NNReal.mk ((Real.sqrt (s : ℝ))⁻¹ ^ 2) (sq_nonneg _)) * s = 1 := by
    apply NNReal.coe_injective
    change (Real.sqrt (s : ℝ))⁻¹ ^ 2 * s = 1
    rw [inv_pow, Real.sq_sqrt s.coe_nonneg, inv_mul_cancel₀ hv]
  simpa only [hv', mul_zero, div_eq_mul_inv] using
    gaussianReal_mul_const hZ (Real.sqrt (s : ℝ))⁻¹

theorem exists_abs_iteratedDeriv_integral_mul_exp_gaussian_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ) (s : ℝ≥0), s ≠ 0 → HasLaw Z (gaussianReal 0 s) μ →
      ∀ f : Ω → ℝ, MemLp f 2 μ →
      |iteratedDeriv j (fun b => ∫ ω, f ω * Real.exp (b * Z ω - b ^ 2 * s / 2) ∂μ) 0| ≤
        C * (s : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  let H : ℝ → ℝ := fun x => Polynomial.aeval x (Polynomial.hermite j)
  let C₀ := Real.sqrt (∫ x, H x ^ 2 ∂gaussianReal 0 1)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro Ω _ μ _ Z s hs hZ f hf
  let g : Ω → ℝ := fun ω => H (Z ω / Real.sqrt s)
  have hstd := gaussShift_hasLaw_standardize hs hZ
  have hg : MemLp g 2 μ := hstd.memLp_comp (memLp_hermite_gaussianReal 1 j)
  have hsq : (∫ ω, g ω ^ 2 ∂μ) = ∫ x, H x ^ 2 ∂gaussianReal 0 1 :=
    hstd.integral_comp (f := fun x => H x ^ 2) (by dsimp [H]; fun_prop)
  have htwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hcs : |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * C₀ := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg htwo
      (f := fun ω => |f ω|) (g := fun ω => |g ω|)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hf.norm) (by simpa [Real.norm_eq_abs] using hg.norm)
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [abs_mul, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, hsq, C₀] using hh
  let t : ℝ := (s : ℝ) ^ ((j : ℝ) / 2)
  have ht : 0 ≤ t := Real.rpow_nonneg s.coe_nonneg _
  rw [iteratedDeriv_integral_mul_exp_gaussian μ Z s hs hZ f hf j]
  change |∫ ω, f ω * (t * g ω) ∂μ| ≤ (C₀ + 1) * t * Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  simp_rw [mul_left_comm (f _) t, integral_const_mul, abs_mul, abs_of_nonneg ht]
  calc
    _ ≤ t * (Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * C₀) := mul_le_mul_of_nonneg_left hcs ht
    _ = C₀ * t * Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end FPPCurvature
