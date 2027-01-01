/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Centered

/-! # Slow-time control of one nonzero regulator mode -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex
noncomputable section

/-- One-step defect of a scalar mode relative to the root `z`. -/
def frequencyDifference (z : ℂ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  u (n + 1) - z * u n

/-- Scalar centered recurrence with temporal roots `z`, `w` and driving source `f`. -/
def DrivenMode (z w : ℂ) (u f : ℕ → ℂ) : Prop :=
  ∀ n, u (n + 2) = (z + w) * u (n + 1) - u n + f n

theorem frequency_difference_step {z w : ℂ} {u f : ℕ → ℂ}
    (roots : z * w = 1) (evolution : DrivenMode z w u f) (n : ℕ) :
    frequencyDifference z u (n + 1) = w * frequencyDifference z u n + f n := by
  unfold frequencyDifference
  linear_combination evolution n + u n * roots

theorem frequency_difference_bound {z w : ℂ} {u f : ℕ → ℂ}
    (roots : z * w = 1) (hw : ‖w‖ = 1) (evolution : DrivenMode z w u f)
    {R : ℝ} (hf : ∀ n, ‖f n‖ ≤ R) (n : ℕ) :
    ‖frequencyDifference z u n‖ ≤ ‖frequencyDifference z u 0‖ + n * R := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [frequency_difference_step roots evolution n]
      calc
        _ ≤ ‖w * frequencyDifference z u n‖ + ‖f n‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, hw, one_mul, Nat.cast_succ, add_mul, one_mul]
          exact (add_le_add ih (hf n)).trans_eq (by ring)

theorem mode_gap_bound {z w : ℂ} {u f : ℕ → ℂ}
    (roots : z * w = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (evolution : DrivenMode z w u f) {R : ℝ} (hf : ∀ n, ‖f n‖ ≤ R) (n : ℕ) :
    ‖z - w‖ * ‖u n‖ ≤
      ‖frequencyDifference z u 0‖ + ‖frequencyDifference w u 0‖ + 2 * n * R := by
  have hswap : DrivenMode w z u f := by
    intro k
    simpa only [add_comm w z] using evolution k
  have hp := frequency_difference_bound roots hw evolution hf n
  have hm := frequency_difference_bound (mul_comm w z ▸ roots) hz hswap hf n
  have he : (z - w) * u n = frequencyDifference w u n - frequencyDifference z u n := by
    unfold frequencyDifference
    ring
  rw [← norm_mul, he]
  calc
    _ ≤ ‖frequencyDifference w u n‖ + ‖frequencyDifference z u n‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [hp, hm]

/-- Residuals of order h squared times epsilon to the sixth accumulate to
order epsilon cubed on the slow time interval if the modal roots stay
separated by a constant times h epsilon. -/
theorem slow_mode_error {z w : ℂ} {u f : ℕ → ℂ}
    (roots : z * w = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (evolution : DrivenMode z w u f) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    {h eps gap M T : ℝ} (hh : 0 < h) (he : 0 < eps) (hg : 0 < gap) (hM : 0 ≤ M)
    (hgap : h * eps * gap ≤ ‖z - w‖)
    (hf : ∀ n, ‖f n‖ ≤ h ^ 2 * eps ^ 6 * M)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖u n‖ / eps ^ 2 ≤ 2 * T * M / gap * eps := by
  have hb := mode_gap_bound roots hz hw evolution hf n
  have hnorm : h * eps * gap * ‖u n‖ ≤ 2 * n * (h ^ 2 * eps ^ 6 * M) := by
    have hfirst := mul_le_mul_of_nonneg_right hgap (norm_nonneg (u n))
    exact hfirst.trans (by simpa [frequencyDifference, hu0, hu1] using hb)
  have ht' := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 2 * h * eps ^ 4 * M by positivity)
  have hcombined : h * eps * gap * ‖u n‖ ≤ 2 * h * eps ^ 4 * M * T := by
    linarith only [hnorm, ht']
  have hs : 0 < h * eps := mul_pos hh he
  have hdiv : gap * ‖u n‖ ≤ 2 * eps ^ 3 * M * T := by
    apply le_of_mul_le_mul_left _ hs
    convert hcombined using 1 <;> ring
  apply (div_le_iff₀ (sq_pos_of_pos he)).2
  rw [show 2 * T * M / gap * eps * eps ^ 2 = (2 * eps ^ 3 * M * T) / gap by ring]
  exact (le_div_iff₀ hg).2 (by simpa [mul_comm] using hdiv)

/-- Subtract a time-dependent quasistatic response from a driven interior
mode. Its second time difference is part of the new forcing, along with the
mismatch of the actual source. -/
theorem quasistatic_error_mode {z w k : ℂ} (trace : z + w = 2 - k)
    {u q source mismatch : ℕ → ℂ} (evolution : DrivenMode z w u source)
    (loading : ∀ n, source n = k * q (n + 1) + mismatch n) :
    DrivenMode z w (fun n => u n - q n)
      (fun n => mismatch n - (q (n + 2) - 2 * q (n + 1) + q n)) := by
  intro n
  dsimp only
  linear_combination evolution n + loading n + trace * q (n + 1)

end
end C19SchrodingerPoisson
