/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.MeanSquare

/-!
# The grid estimate with arbitrary signed coefficients

Taking the real part identifies the square of an exponential sum with
a quadratic form. A symmetric positive majorant and the unit interval
bound give a Schur estimate for all real coefficients.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {S : Finset ι} {x : ι → ℝ} {m : ℕ} {Y M : ℝ}

/-- Grid synthesis with real weights. -/
def gramKernel (m : ℕ) (x : ι → ℝ) (W : ℕ × ℕ → ℝ) (i j : ι) : ℝ :=
  ∑ z ∈ grid m, W z * (osc (time z) (Real.log (x i) - Real.log (x j))).re

/-- Energy of the Fourier transform at a single frequency. -/
def energy (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) : ℝ :=
  ‖series S (fun i => (f i : ℂ)) (Real.log ∘ x) (time z)‖ ^ 2

theorem energy_nonneg (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) :
    0 ≤ energy S x f z := sq_nonneg _

theorem energy_eq (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) :
    energy S x f z =
      ∑ i ∈ S, ∑ j ∈ S, (osc (time z) (Real.log (x i) - Real.log (x j))).re * (f i * f j) := by
  have h := congrArg Complex.re (series_product S S (fun i => (f i : ℂ))
    (fun i => (f i : ℂ)) (Real.log ∘ x) (Real.log ∘ x) (time z))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_re] at h
  rw [energy, h]
  simp only [Complex.re_sum, conj_ofReal, Function.comp_apply, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_identity (S : Finset ι) (m : ℕ) (x f : ι → ℝ) (W : ℕ × ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, gramKernel m x W i j * (f i * f j)) =
      ∑ z ∈ grid m, W z * energy S x f z := by
  simp_rw [gramKernel, sum_mul, energy_eq, mul_sum]
  rw [sum_comm (s := grid m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => mul_assoc _ _ _

theorem sum_energy_eq (S : Finset ι) (m : ℕ) (x f : ι → ℝ) :
    ∑ z ∈ grid m, energy S x f z =
      ∑ i ∈ S, ∑ j ∈ S, fejer m (Real.log (x i) - Real.log (x j)) * (f i * f j) := by
  have h := gram_identity S m x f (fun _ => 1)
  simp only [one_mul, gramKernel, ← Complex.re_sum, grid_sum_osc, ofReal_re] at h
  exact h.symm

theorem schur_form (S : Finset ι) (K H : ι → ι → ℝ) (f : ι → ℝ) {B : ℝ}
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j ∧ K i j ≤ H i j)
    (hsym : ∀ i j, H j i = H i j)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, H i j ≤ B) :
    ∑ i ∈ S, ∑ j ∈ S, K i j * (f i * f j) ≤ B * ∑ i ∈ S, f i ^ 2 := by
  have hA : ∑ i ∈ S, ∑ j ∈ S, H i j * f i ^ 2 ≤ B * ∑ i ∈ S, f i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (H i j * f i ^ 2 + H j i * f j ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [hsym i j]
      obtain ⟨h₀, h₁⟩ := hK i hi j hj
      nlinarith [mul_nonneg h₀ (sq_nonneg (f i - f j)),
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f i)),
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f j))]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [two_mul]
      exact add_le_add hA (sum_comm.trans_le hA)

theorem sum_energy_le (hY : 0 < Y) (hm : Y ≤ (m : ℝ)) (hS : Configuration S x Y M)
    (f : ι → ℝ) :
    ∑ z ∈ grid m, energy S x f z ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * ∑ i ∈ S, f i ^ 2 := by
  rw [sum_energy_eq]
  refine schur_form S _ (fun i j => (5121 * (m : ℝ)) ^ 2 * tailWeight (x i - x j)) f
    (fun i hi j hj => ⟨fejer_nonneg _ _,
      kernel_decay_on_scale hY hm (hS.scale i hi) (hS.scale j hj)⟩) ?_ ?_
  · intro i j
    dsimp only [tailWeight]
    rw [abs_sub_comm]
  · intro i hi
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hS.density.sum_tail (x i)) (by positivity)

end Chowla.PrimeTwist.Spectrum
