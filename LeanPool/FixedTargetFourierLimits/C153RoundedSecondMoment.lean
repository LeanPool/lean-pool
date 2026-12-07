/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153NearestInteger
public import LeanPool.FixedTargetFourierLimits.C153PoissonRounding

/-! # Second moment of the centered prepared-clock error -/

@[expose] public section

open scoped NNReal ProbabilityTheory
open ProbabilityTheory MeasureTheory

namespace C153.PoissonRounding

/-- The signed integer rounding error in Eq. (13) at a count (k). -/
def roundedCount (m l k : ℕ) : ℤ :=
  nearest m ((k : ℤ) - l)

/-- The squared rounding error is dominated by four times the square of the centered count
divided by the square of the odd clock length. -/
theorem roundedCount_sq_le (m l k : ℕ) :
    (roundedCount m l k : ℝ)^2 ≤ 4 / (2 * (m : ℝ) + 1)^2 * ((k : ℝ) - l)^2 := by
  have hq : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hAbs :
      |(roundedCount m l k : ℝ)| ≤ 2 * |(k : ℝ) - l| / (2 * (m : ℝ) + 1) := by
    simpa only [roundedCount, Int.cast_sub, Int.cast_natCast] using
      nearest_abs_le m ((k : ℤ) - l)
  have hSqr := pow_le_pow_left₀ (abs_nonneg (roundedCount m l k : ℝ)) hAbs (2 : ℕ)
  rw [sq_abs, div_pow, mul_pow, sq_abs] at hSqr
  convert hSqr using 1
  ring

private theorem mass_rounded_sq_le (m l k : ℕ) :
    mass l k * (roundedCount m l k : ℝ)^2 ≤
      (4 / (2 * (m : ℝ) + 1)^2) * (mass l k * ((k : ℝ) - l)^2) := by
  have h := mul_le_mul_of_nonneg_left (roundedCount_sq_le m l k) (mass_nonneg l k)
  simpa only [mul_left_comm] using h

/-- The rounded count has a finite second moment under the integer-mean Poisson law. -/
theorem rounded_square_summable (m l : ℕ) :
    Summable (fun k : ℕ ↦ mass l k * (roundedCount m l k : ℝ)^2) := by
  have hSum := (hasSum_centered_sq (l : ℝ≥0)).mul_left (4 / (2 * (m : ℝ) + 1)^2)
  exact hSum.summable.of_norm_bounded fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mass_nonneg l k) (sq_nonneg _))]
    exact mass_rounded_sq_le m l k

/-- Square integrability on the exact Poisson measure. -/
theorem rounded_square_integrable (m l : ℕ) :
    Integrable (fun k ↦ (roundedCount m l k : ℝ)^2) (Po((l : ℝ≥0))) := by
  rw [integrable_poissonMeasure_iff]
  change Summable (fun k ↦ mass l k * ‖(roundedCount m l k : ℝ)^2‖)
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
  exact rounded_square_summable m l

/-- Appendix E's actual second-moment bound, with all odd clock lengths in the form `2m+1`.
The law is the native Poisson law of rate `n(2m+1)`. -/
theorem rounded_variance_le (n m : ℕ) :
    (∫ k, (roundedCount m (n * (2*m+1)) k : ℝ)^2 ∂Po((n * (2*m+1) : ℕ))) ≤
      4 * (n : ℝ) / (2 * (m : ℝ) + 1) := by
  let l := n * (2*m+1)
  let r : ℝ≥0 := l
  let a : ℝ := 4 / (2 * (m : ℝ) + 1)^2
  have hDom : ∀ k : ℕ, mass r k * (roundedCount m l k : ℝ)^2 ≤
      a * (mass r k * ((k : ℝ) - r)^2) := mass_rounded_sq_le m l
  have hSum := (hasSum_centered_sq r).mul_left a
  have hRoundedSum := rounded_square_summable m l
  have hLe := hRoundedSum.tsum_le_tsum hDom hSum.summable
  rw [hSum.tsum_eq] at hLe
  change (∫ k, (roundedCount m l k : ℝ)^2 ∂Po(r)) ≤ _
  rw [integral_poissonMeasure]
  change (∑' k, mass r k * (roundedCount m l k : ℝ)^2) ≤ _
  refine hLe.trans_eq ?_
  have hq : 0 < 2 * (m : ℝ) + 1 := by positivity
  dsimp [a, r, l]
  push_cast
  field_simp

end C153.PoissonRounding
