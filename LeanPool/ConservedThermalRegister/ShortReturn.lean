/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.PolynomialPulse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Uniform return choices without any Diophantine lower bound -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- Chord distance of the q-th rotation from identity. -/
noncomputable def chord (q : ℕ) : ℝ := ‖1 - root ^ q‖

/-- A best return up through R; move to the later index in case of equality. -/
noncomputable def best : ℕ → ℕ
  | 0 => 1
  | n + 1 => if chord (n + 1) ≤ chord (best n) then n + 1 else best n

theorem best_pos (R : ℕ) : 0 < best R := by
  induction R with
  | zero => decide
  | succ n h => rw [best]; split <;> omega

theorem best_le {R : ℕ} (hR : 0 < R) : best R ≤ R := by
  induction R with
  | zero => omega
  | succ n h =>
    rw [best]; split
    · exact le_rfl
    · cases n with
      | zero => decide
      | succ n => exact le_trans (h (by omega)) (by omega)

/-- Best return indices are monotone, even for exceptionally well approximable angles. -/
theorem best_mono : Monotone best := by
  apply monotone_nat_of_le_succ
  intro n
  conv_rhs => rw [best]
  split
  · cases n with
    | zero => decide
    | succ n => exact le_trans (best_le (by omega)) (by omega)
  · exact le_rfl

/-- The running minimizer's chord is no larger than any eligible returned chord. -/
theorem best_min {R j : ℕ} (hj : 0 < j) (hjR : j ≤ R) : chord (best R) ≤ chord j := by
  induction R with
  | zero => omega
  | succ n ih =>
    rw [best]; split
    · rename_i h
      by_cases e : j = n + 1
      · simp [e]
      · exact h.trans (ih (by omega))
    · rename_i h
      by_cases e : j = n + 1
      · exact e ▸ le_of_not_ge h
      · exact ih (by omega)

/-- Elementary Dirichlet upper bound for an actual rotation of the register root. -/
theorem exists_short_chord {R : ℕ} (hR : 0 < R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ R ∧ chord q ≤ 2 * Real.pi / ((R : ℝ) + 1) := by
  let θ := Complex.arg root
  let ξ := θ / (2 * Real.pi)
  obtain ⟨q, hq, hqr, herr⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hR
  let j : ℤ := round (q * ξ)
  let η := (q : ℝ) * θ - (j : ℝ) * (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have he : η = (2 * Real.pi) * ((q : ℝ) * ξ - (j : ℝ)) := by
    dsimp [η, ξ]; field_simp
  have hη : |η| ≤ 2 * Real.pi / ((R : ℝ) + 1) := by
    rw [he, abs_mul, abs_of_pos hp, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hp.le
    simpa only [one_div, j] using herr
  have er : Complex.exp ((θ : ℂ) * Complex.I) = root := by
    simpa [θ, root_norm] using Complex.norm_mul_exp_arg_mul_I root
  have ee : Complex.exp (Complex.I * (η : ℂ)) = root ^ q := by
    have h : Complex.I * (η : ℂ) = (q : ℂ) * ((θ : ℂ) * Complex.I) - (j : ℂ) * (2 * Real.pi *
      Complex.I) := by
      dsimp [η]; push_cast; ring
    rw [h, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_natCast_mul, er]
  refine ⟨q, hq, hqr, ?_⟩
  unfold chord
  rw [← ee, norm_sub_rev]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := η)).trans hη

/-- The monotone sequence of best return indices pays O(1/R), without continued fractions. -/
theorem best_chord {R : ℕ} (hR : 0 < R) : chord (best R) ≤ 2 * Real.pi / ((R : ℝ) + 1) := by
  obtain ⟨q, hq, hqr, he⟩ := exists_short_chord hR
  exact (best_min hq hqr).trans he

end C200.Entropy.Pulse
