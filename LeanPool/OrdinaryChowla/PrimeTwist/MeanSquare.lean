/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Density

/-!
# Mean square on the difference grid

The same nonnegative kernel used to detect close pairs gives the mean
square estimate. Positions can repeat subject to the unit interval bound.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ}

/-- A finite exponential sum with complex coefficients. -/
def series (S : Finset ι) (w : ι → ℂ) (f : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, w i * osc t (f i)

theorem series_product (S : Finset ι) (T : Finset κ) (w : ι → ℂ) (v : κ → ℂ)
    (f : ι → ℝ) (g : κ → ℝ) (t : ℝ) :
    series S w f t * conj (series T v g t) =
      ∑ i ∈ S, ∑ j ∈ T, w i * conj (v j) * osc t (f i - g j) := by
  rw [series, series, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, osc_sub]
  ring

theorem grid_series (m : ℕ) (S : Finset ι) (T : Finset κ) (w : ι → ℂ) (v : κ → ℂ)
    (f : ι → ℝ) (g : κ → ℝ) :
    (∑ z ∈ grid m, series S w f (time z) * conj (series T v g (time z))) =
      ∑ i ∈ S, ∑ j ∈ T, w i * conj (v j) * (fejer m (f i - g j) : ℂ) := by
  simp_rw [series_product]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, grid_sum_osc]

theorem norm_series_le {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (f : ι → ℝ) (t : ℝ) : ‖series S w f t‖ ≤ S.card := by
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul, norm_osc, mul_one]
      exact hw i hi
    _ = _ := by simp

theorem grid_norm_sq_le (m : ℕ) {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (f : ι → ℝ) :
    ∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, fejer m (f i - f j) := by
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _)
    ((mul_le_of_le_one_right (norm_nonneg _) (hw j hj)).trans (hw i hi))

variable {x : ι → ℝ} {y : κ → ℝ} {Y M : ℝ} {m : ℕ}

/-- A configuration with ambient scale and a unit interval count. -/
structure Configuration (S : Finset ι) (x : ι → ℝ) (Y M : ℝ) : Prop where
  scale : ∀ i ∈ S, Y / 10 ≤ x i ∧ x i ≤ 10 * Y
  density : LocalBound S x M

theorem mean_square (hY : 0 < Y) (hm : Y ≤ (m : ℝ)) (hS : Configuration S x Y M)
    {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S w (Real.log ∘ x) (time z)‖ ^ 2 ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * S.card := by
  refine (grid_norm_sq_le m hw _).trans ?_
  rw [mul_comm _ (S.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ j ∈ S, (5121 * (m : ℝ)) ^ 2 * tailWeight (x i - x j) :=
      sum_le_sum fun j hj => kernel_decay_on_scale hY hm (hS.scale i hi) (hS.scale j hj)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hS.density.sum_tail (x i)) (by positivity)

theorem mean_product (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    {w : ι → ℂ} {v : κ → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (hv : ∀ j ∈ T, ‖v j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S w (Real.log ∘ x) (time z)‖ *
      ‖series T v (Real.log ∘ y) (time z)‖ ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card) := by
  have hM := hS.density.nonneg
  set A := (5121 * (m : ℝ)) ^ 2 * (4 * M)
  have hA : 0 ≤ A := by positivity
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  calc
    _ ≤ Real.sqrt (A * S.card) * Real.sqrt (A * T.card) :=
      mul_le_mul (Real.sqrt_le_sqrt (mean_square hY hm hS hw))
        (Real.sqrt_le_sqrt (mean_square hY hm hT hv)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity),
        show A * S.card * (A * T.card) = A ^ 2 * ((S.card : ℝ) * T.card) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hA]

end Chowla.PrimeTwist.Spectrum
