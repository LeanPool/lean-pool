/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestVerticalBounds
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LocalMajorDenseSliceNiltest

/-! # Native Local Pivot Vertical Partners -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exp_scaled_norm_le_one {b : ℝ} {z : ℂ} (hz : ‖z‖ ≤ Real.exp b) :
    ‖(Real.exp (-b) : ℂ) * z‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-b) * Real.exp b := mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem finite_double_normalization {X : Type*} (S : Finset X) (f g : X → ℂ) (b : ℝ)
    (hcorr : Real.exp (-b) ≤ ‖𝔼 x ∈ S, f x * g x‖) :
    Real.exp (-(3 * b)) ≤ ‖𝔼 x ∈ S,
      ((Real.exp (-b) : ℂ) * f x) * ((Real.exp (-b) : ℂ) * g x)‖ := by
  have hmean : (𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * ((Real.exp (-b) : ℂ) * g x)) =
      ((Real.exp (-b) : ℂ) * (Real.exp (-b) : ℂ)) * (𝔼 x ∈ S, f x * g x) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [hmean, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(3 * b)) = (Real.exp (-b) * Real.exp (-b)) * Real.exp (-b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcorr (by positivity)

theorem finite_remove_normalization {X : Type*} (S : Finset X) (f g : X → ℂ)
    {b rho : ℝ} (hb : 0 ≤ b)
    (hcorr : rho ≤ ‖𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * g x‖) :
    rho ≤ ‖𝔼 x ∈ S, f x * g x‖ := by
  have hmean : (𝔼 x ∈ S, ((Real.exp (-b) : ℂ) * f x) * g x) =
      (Real.exp (-b) : ℂ) * (𝔼 x ∈ S, f x * g x) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hcorr
  exact hcorr.trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr hb)))

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

private theorem norm_expect_scaled_product {T : Type*} (S : Finset T)
    (c : ℝ) (hc : 0 ≤ c) (f g : T → ℂ) :
    ‖𝔼 t ∈ S, ((c : ℂ) * f t) * g t‖ = c * ‖𝔼 t ∈ S, f t * g t‖ := by
  have he : (𝔼 t ∈ S, ((c : ℂ) * f t) * g t) =
      (c : ℂ) * (𝔼 t ∈ S, f t * g t) := by
    simp only [mul_assoc, Finset.mul_expect]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]

end Erdos3

end

end OAI
