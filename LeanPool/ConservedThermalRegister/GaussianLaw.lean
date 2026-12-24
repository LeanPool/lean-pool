/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.FourierFloor

/-! # The physical shifted discrete Gaussian and its native register rate -/

@[expose] public section

namespace C200.Entropy.Pulse
noncomputable section
open Real

/-- Unnormalized Boltzmann weight at integer k for inverse width a and real gate u. -/
def gWeight (a u : ℝ) (k : ℤ) : ℝ :=
  exp (-a * ((k : ℝ) - u) ^ 2)

/--
Partition-normalized discrete Gaussian on all integers, with no finite-support approximation.
-/
def gLaw (a u : ℝ) (k : ℤ) : ℝ :=
  gWeight a u k / (∑' j : ℤ, gWeight a u j)

/-- Every absolute polynomial moment of the shifted positive-temperature Gaussian is finite.
-/
theorem gaussian_summable_moment {a : ℝ} (pa : 0 < a) (u : ℝ) (r : ℕ) :
    Summable (fun k : ℤ => |(k : ℝ)| ^ r * gWeight a u k) :=
  by
  have s : Summable (fun k : ℤ => |(k : ℝ)| ^ r * exp (-(a / 2) * |(k : ℝ)|)) := by
    apply Summable.of_nat_of_neg <;>
      simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] using
        summable_pow_mul_exp_neg_nat_mul r (half_pos pa)
  have bound (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 :=
    by
    by_cases hk : k = 0
    · simp [hk]
    · have h : (1 : ℤ) ≤ |k| := by cases abs_cases k <;> omega
      have h' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h
      nlinarith [sq_abs (k : ℝ), mul_nonneg (abs_nonneg (k : ℝ)) (sub_nonneg.mpr h')]
  apply
    Summable.of_nonneg_of_le (f := fun k : ℤ =>
      |(k : ℝ)| ^ r * exp (-(a / 2) * |(k : ℝ)|) * exp (a * u ^ 2))
  · intro k; dsimp [gWeight]; positivity
  · intro k; rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have H : -((k : ℝ) - u) ^ 2 ≤ -|(k : ℝ)| / 2 + u ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) - 2 * u), bound k]
    nlinarith [mul_le_mul_of_nonneg_left H pa.le]
  · exact s.mul_right _

theorem gaussian_weight_sum {a : ℝ} (pa : 0 < a) (u : ℝ) : Summable (gWeight a u) := by
  simpa using gaussian_summable_moment pa u 0

theorem gaussian_partition_pos {a : ℝ} (pa : 0 < a) (u : ℝ) : 0 < ∑' k : ℤ, gWeight a u k :=
  (gaussian_weight_sum pa u).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem gaussian_normalized {a : ℝ} (pa : 0 < a) (u : ℝ) : HasSum (gLaw a u) 1 := by
  unfold gLaw;
  simpa only [div_self (gaussian_partition_pos pa u).ne'] using
    (gaussian_weight_sum pa u).hasSum.div_const (∑' k : ℤ, gWeight a u k)

theorem gaussian_first {a : ℝ} (pa : 0 < a) (u : ℝ) :
    Summable (fun k : ℤ => gLaw a u k * (|(k : ℝ)| + 1)) :=
  by
  have s :=
    ((gaussian_summable_moment pa u 1).add (gaussian_weight_sum pa u)).div_const
      (∑' k : ℤ, gWeight a u k)
  convert s using 1
  ext k; simp [gLaw]; ring

theorem gaussian_second {a : ℝ} (pa : 0 < a) (u : ℝ) :
    Summable (fun k : ℤ => gLaw a u k * (k : ℝ) ^ 2) :=
  by
  have s := (gaussian_summable_moment pa u 2).div_const (∑' k : ℤ, gWeight a u k)
  convert s using 1
  ext k; simp [gLaw, sq_abs]; ring

/-- Gaussian specialization: only zero-freeness of the actual one-site characteristic on
a fundamental interval is left, not an envelope, any moment, or any carry statement. -/
theorem gaussian_rate_of_nonvanishing {a : ℝ} (pa : 0 < a) (u : ℝ)
    (nz : ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) → infiniteMean (gLaw a u) t ≠ 0) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∃ K : ℕ, ∀ d : ℕ, K ≤ d → Code.H (registerLaw d (gLaw a u)) ≤ (d : ℝ) * (log 2 - δ) :=
  by
  have hp (k : ℤ) : 0 ≤ gLaw a u k := (div_pos (exp_pos _) (gaussian_partition_pos pa u)).le
  have hn := gaussian_normalized pa u
  obtain ⟨c, hc, floor⟩ := quadratic_floor hp hn (gaussian_second pa u).hasSum nz
  exact strict_native_rate hp hn (gaussian_first pa u).hasSum hc floor
end
end C200.Entropy.Pulse
