/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153RoundedBias

/-! # Actual Poisson rounding moments for the C153 prepared clock
The signed offset is the literal number of clock wraps minus the target
number of steps. These are the two unconditional moment bounds used in §4.2.
-/

@[expose] public section

open scoped NNReal ProbabilityTheory
open ProbabilityTheory MeasureTheory

namespace C153.PoissonRounding

/-- The literal signed displacement from the target count after (k) clock ticks. -/
def clockOffset (q n k : ℕ) : ℤ :=
  (((k + (q-1)/2)/q : ℕ) : ℤ) - n

/-- The signed centered rounding equals the ring's natural wrap count minus target steps. -/
theorem roundedCount_eq_clockOffset (m n k : ℕ) :
    roundedCount m (n*(2*m+1)) k = clockOffset (2*m+1) n k := by
  have hHalf : (2*m+1-1)/2 = m := by omega
  unfold roundedCount nearest clockOffset
  rw [hHalf, Int.natCast_ediv, Int.natCast_add]
  push_cast
  have hnum : (k : ℤ) - (n : ℤ)*(2 * (m : ℤ) + 1) + m =
      (k : ℤ) + m - (n : ℤ)*(2 * (m : ℤ) + 1) := by ring
  rw [hnum, Int.sub_mul_ediv_right _ _ (by omega)]

/-- Integrability of the literal signed prepared-clock displacement. -/
theorem clockOffset_integrable (q n : ℕ) (hq : Odd q) :
    Integrable (fun k ↦ (clockOffset q n k : ℝ)) (Po((n*q : ℕ))) := by
  obtain ⟨m, hm⟩ := hq
  have he : q = 2*m+1 := by omega
  subst q
  simp only [← roundedCount_eq_clockOffset]
  exact rounded_mean_integrable m (n*(2*m+1))

/-- Square integrability of the literal signed prepared-clock displacement. -/
theorem clockOffset_square_integrable (q n : ℕ) (hq : Odd q) :
    Integrable (fun k ↦ (clockOffset q n k : ℝ)^2) (Po((n*q : ℕ))) := by
  obtain ⟨m, hm⟩ := hq
  have he : q = 2*m+1 := by omega
  subst q
  simp only [← roundedCount_eq_clockOffset]
  exact rounded_square_integrable m (n*(2*m+1))

private theorem clockOffset_variance (q n : ℕ) (hq : Odd q) :
    (∫ k, (clockOffset q n k : ℝ)^2 ∂Po((n*q : ℕ))) ≤ 4 * (n : ℝ) / (q : ℝ) := by
  obtain ⟨m, hm⟩ := hq
  have he : q = 2*m+1 := by omega
  subst q
  have hCast : ((2*m+1 : ℕ) : ℝ) = 2*(m : ℝ)+1 := by push_cast; rfl
  rw [hCast]
  simpa only [← roundedCount_eq_clockOffset m n] using rounded_variance_le n m

private theorem clockOffset_bias (q n : ℕ) (hq : Odd q) (hn : 0 < n) :
    |∫ k, (clockOffset q n k : ℝ) ∂Po((n*q : ℕ))| ≤ 86 / (9 * (q : ℝ)) := by
  obtain ⟨m, hm⟩ := hq
  have he : q = 2*m+1 := by omega
  subst q
  have hl : 0 < n*(2*m+1) := Nat.mul_pos hn (by omega)
  have hCast : ((2*m+1 : ℕ) : ℝ) = 2*(m : ℝ)+1 := by push_cast; rfl
  rw [hCast]
  simp only [← roundedCount_eq_clockOffset m n]
  refine (rounded_bias_integer_mean_le m (n*(2*m+1)) hl).trans ?_
  have hq : 0 < 2 * (m : ℝ)+1 := by positivity
  apply (div_le_div_iff₀ (by positivity : 0 < 3*(2*(m : ℝ)+1))
    (by positivity : 0 < 9*(2*(m : ℝ)+1))).2
  linarith

/-- The two Appendix E moments for the precise prepared-clock displacement, with the
manuscript's constants and law. -/
theorem preparedClock_moments (q n : ℕ) (hq : Odd q) (hn : 0 < n) :
    let r : ℝ≥0 := (n*q : ℕ)
    |∫ k, (clockOffset q n k : ℝ) ∂Po(r)| ≤ 86 / (9 * (q : ℝ)) ∧
      (∫ k, (clockOffset q n k : ℝ)^2 ∂Po(r)) ≤ 4 * (n : ℝ) / (q : ℝ) :=
  ⟨clockOffset_bias q n hq hn, clockOffset_variance q n hq⟩

end C153.PoissonRounding
