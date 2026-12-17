/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CoreEnergy

/-! # One exact refinement step for the C200 localization induction -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

private theorem tail_le_amp (p : Polynomial ℤ) {L : ℕ} (hdeg : p.natDegree ≤ L)
    (j : ℕ) (hj : L ≤ j) : |phase p.coeff (j + 1)| ≤ amp p := by
  have h := polynomial_tail p (j + 1) (by omega)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  have hs := Real.sqrt_nonneg (15 : ℝ)
  have den : 1 ≤ 2 * root.im := by
    change 1 ≤ 2 * (Real.sqrt 15 / 4); nlinarith
  linarith [mul_le_mul_of_nonneg_right den (abs_nonneg (phase p.coeff (j + 1)))]

/-- An integral shift at or beyond the old core and at most q sites beyond it. -/
def shiftLength (L q : ℕ) : ℕ := q * (L / q + 1)

private theorem shift_bounds (L : ℕ) {q : ℕ} (hq : 0 < q) :
    L < shiftLength L q ∧ shiftLength L q ≤ L + q := by
  have a := Nat.mod_add_div L q
  have b := Nat.mod_lt L hq
  unfold shiftLength
  rw [Nat.mul_succ]; omega

/-- A refined localizing pulse, with no hidden Diophantine constants.
The degree, half-phase pivot, amplitude, core energy, and the new length are
controlled simultaneously for the same integer polynomial and actual register. -/
theorem refine_pulse {L R : ℕ} (hR : 0 < R) (p : Polynomial ℤ) (hdeg : p.natDegree ≤ L)
    (hp : p.coeff 0 = 1) :
    let q := best R
    let m := L / q + 1
    let r := shiftLength L q
    let p' := improve r p
    p'.coeff 0 = 1 ∧ p'.natDegree ≤ r + L ∧ L < r ∧ r + L ≤ 2 * L + q ∧
      amp p' ≤ ((m : ℝ) * (2 * Real.pi / ((R : ℝ) + 1))) * amp p ∧
      coreEnergy p' (r + L) ≤ 2 * coreEnergy p L + (q : ℝ) * (amp p) ^ 2 + (L : ℝ) * amp p := by
  let q := best R
  let m := L / q + 1
  let r := shiftLength L q
  have b := shift_bounds L (best_pos R)
  change L < r ∧ r ≤ L + q at b
  have hr : 0 < r := by omega
  have head : (improve r p).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero] at hp ⊢; simp [improve, Nat.ne_of_gt hr, hp]
  have a0 : 0 ≤ amp p := norm_nonneg _
  have hA : amp (improve r p) ≤ ((m : ℝ) * (2 * Real.pi / ((R : ℝ) + 1))) * amp p := by
    rw [improve_amplitude]
    exact mul_le_mul_of_nonneg_right ((multiple_return q m).trans
      (mul_le_mul_of_nonneg_left (best_chord hR) (Nat.cast_nonneg m))) a0
  let gap := r - L
  have hsum : L + gap = r := by dsimp [gap]; omega
  have hg : gap ≤ q := by dsimp [gap]; omega
  have e := splice_budget p L gap (amp p) a0 (tail_le_amp p hdeg)
  rw [hsum] at e
  have hcast : (gap : ℝ) ≤ q := by exact_mod_cast hg
  have hrL : r + L ≤ 2 * L + q := by omega
  refine ⟨head, (improve_degree r p).trans (Nat.add_le_add_left hdeg r), b.1, hrL, hA, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hcast (sq_nonneg (amp p))]

end C200.Entropy.Pulse
