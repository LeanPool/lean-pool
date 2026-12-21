/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mellin smoothing and exact finite adjoint -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

/-- Interpolation in logarithmic coordinates. -/
def smooth (m : ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ range m, v j * (fejer m (x - node m j) : ℂ)) / (m : ℂ) ^ 2

variable {m : ℕ} {v : ℕ → ℂ} {x Q : ℝ}

theorem smooth_norm (m : ℕ) (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) (x : ℝ) :
    ‖smooth m v x‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm, smooth]
  rw [smooth, norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul, ← kernel_sum m x]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _) (hv j hj)

theorem smooth_close (hm : 0 < m) (hQ : 1 ≤ Q) (hx : |x - 128 * π| ≤ 16)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1)
    (he : ∀ j ∈ range m, (m : ℝ) * |x - node m j| < Q → v j = b) :
    ‖b - smooth m v x‖ ≤ 67108864 / Q := by
  have hq : 0 < Q := by linarith
  let F := fun j => (b - v j) * (fejer m (x - node m j) : ℂ)
  have heq : b - smooth m v x = (∑ j ∈ range m, F j) / (m : ℂ) ^ 2 := by
    dsimp only [F]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, kernel_sum,
      Complex.ofReal_pow, Complex.ofReal_natCast, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2
        (Nat.cast_ne_zero.mpr hm.ne'))]
    rfl
  let R := (range m).filter (fun j => Q ≤ (m : ℝ) * |x - node m j|)
  have hr : (∑ j ∈ R, F j) = ∑ j ∈ range m, F j := by
    refine sum_subset (filter_subset _ _) fun j hj h' => ?_
    have hl : (m : ℝ) * |x - node m j| < Q := lt_of_not_ge fun h =>
      h' (mem_filter.mpr ⟨hj, h⟩)
    simp [F, he j hj hl]
  rw [heq, ← hr, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ R, 2 * fejer m (x - node m j) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      dsimp only [F]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans <| by linarith [hv j (mem_filter.mp hj).1])
        (fejer_nonneg _ _)
    _ ≤ 2 * (33554432 * (m : ℝ) ^ 2 / Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (far_mass hQ hx m) (by norm_num)
    _ = _ := by ring

variable {ι : Type*}

theorem norm_sum_product_sq_le (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n * b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2) * (∑ n ∈ S, ‖b n‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun n => a n * b n)) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- The discrete interpolation identity only uses the first `m` harmonics. -/
theorem adjoint (m : ℕ) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (v : ℕ → ℂ) :
    (∑ n ∈ S, a n * smooth m v (f n)) =
      (∑ z ∈ grid m, series S a f (time z) *
        conj (series (range m) (fun j => conj (v j)) (node m) (time z))) / (m : ℂ) ^ 2 := by
  rw [grid_series, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [smooth, ← mul_div_assoc, mul_sum, mul_assoc, starRingEnd_self_apply]

theorem adjoint_bound (hm : 0 < m) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (h : ∑ z ∈ grid m, ‖series S a f (time z)‖ ^ 2 ≤ m * E ^ 2) :
    ‖∑ n ∈ S, a n * smooth m v (f n)‖ ≤ E := by
  rw [adjoint, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have hc := coeff_energy m (fun j => conj (v j)) (by
    intro j hj; rw [Complex.norm_conj]; exact hv j hj)
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sum_product_sq_le (grid m) (fun z => series S a f (time z))
    (fun z => conj (series (range m) (fun j => conj (v j)) (node m) (time z)))).trans ?_
  simp_rw [Complex.norm_conj]
  refine (mul_le_mul h hc (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Chowla.Mellin
