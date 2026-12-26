/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Native Gaussian entropy of one signed Euler increment

For positive common variance, the density ratio of the two native Gaussian
laws has an affine logarithm. The Gaussian first moment gives its exact
integral. In the scalar signed Euler step the common variance is 2hM.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C201.AppendixB.Path

/-- The native log likelihood of two Gaussian laws with the same positive
variance is affine in the step position. The equality is almost everywhere
for the numerator law. -/
theorem gaussianReal_llr_sameVariance (m n : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    llr (gaussianReal m s) (gaussianReal n s) =ᵐ[gaussianReal m s] fun y ↦
      (m - n) / (s : ℝ) * (y - (m + n) / 2) := by
  have hm := gaussianReal_absolutelyContinuous m hs
  have hn := gaussianReal_absolutelyContinuous n hs
  have hmn := hm.trans (gaussianReal_absolutelyContinuous' n hs)
  have hsReal : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hsPos : 0 < (s : ℝ) := lt_of_le_of_ne s.val_nonneg hsReal.symm
  have hscale : (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  filter_upwards [hmn.ae_le (Measure.rnDeriv_eq_div hm hn),
    hm.ae_le (rnDeriv_gaussianReal m s), hm.ae_le (rnDeriv_gaussianReal n s)] with y hratio
    hm_pdf hn_pdf
  rw [llr, hratio, hm_pdf, hn_pdf, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos m s y hs).ne' (gaussianPDFReal_pos n s y hs).ne']
  simp only [gaussianPDFReal, Real.log_mul hscale (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hsReal]
  ring

/-- Exact native KL divergence of two real Gaussian laws with the same
positive variance. -/
theorem gaussianReal_klDiv_sameVariance (m n : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    InformationTheory.klDiv (gaussianReal m s) (gaussianReal n s) =
      ENNReal.ofReal ((m - n) ^ 2 / (2 * (s : ℝ))) := by
  have h_ac :=
    (gaussianReal_absolutelyContinuous m hs).trans (gaussianReal_absolutelyContinuous' n hs)
  have h_llr := gaussianReal_llr_sameVariance m n hs
  have h_mem : MemLp (id : ℝ → ℝ) (1 : ℝ≥0∞) (gaussianReal m s) := by
    rw [← ENNReal.coe_one]
    exact memLp_id_gaussianReal 1
  have h_id : Integrable (fun y : ℝ ↦ y) (gaussianReal m s) := by
    change Integrable (id : ℝ → ℝ) (gaussianReal m s)
    exact memLp_one_iff_integrable.mp h_mem
  have h_centered : Integrable (fun y : ℝ ↦ y - (m + n) / 2) (gaussianReal m s) :=
    h_id.sub (integrable_const _)
  have h_int : Integrable (llr (gaussianReal m s) (gaussianReal n s)) (gaussianReal m s) :=
    (integrable_congr h_llr).2 (h_centered.const_mul _)
  have hsReal : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_int, integral_congr_ae h_llr,
    integral_const_mul, integral_sub h_id (integrable_const _)]
  simp only [integral_id_gaussianReal, integral_const, probReal_univ, one_smul,
    add_sub_cancel_right]
  congr 1
  field_simp [hsReal]
  ring

/-- Exact forward-versus-minus entropy of the scalar Euler transition at
one common preceding state and positive time step, with mobility M. -/
theorem nativeSignedEuler_scalar_gaussian_klDiv (x beta v : ℝ) (h M : ℝ≥0) (hh : 0 < h)
    (hM : 0 < M) :
    InformationTheory.klDiv (gaussianReal (x + (h : ℝ) * (beta + v)) (2 * h * M))
        (gaussianReal (x + (h : ℝ) * (beta - v)) (2 * h * M)) =
      ENNReal.ofReal ((h : ℝ) * v ^ 2 / (M : ℝ)) := by
  have hVariance : (2 * h * M : ℝ≥0) ≠ 0 := (mul_pos (mul_pos (by norm_num) hh) hM).ne'
  rw [gaussianReal_klDiv_sameVariance _ _ hVariance]
  push_cast
  congr 1
  have hhReal : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hMReal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hhReal, hMReal]
  ring

end C201.AppendixB.Path
