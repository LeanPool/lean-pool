/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor coefficient cancellation and logarithmic remainder

Lean Pool adapted the upstream Taylor argument by narrowing the imports and simplifying
the arithmetic steps in the finite coefficients and remainder estimates.
-/

@[expose] public noncomputable section

namespace LangWaldschmidt

/-- The common multiplier in the logarithmic regrouping. -/
def logMultiplier : ℝ := 617795640

/-- The magnitude of the degree-sixteen logarithmic coefficient. -/
def leadingLogCoefficient : ℝ := 23 / 14745600

/-- The six nodes in the finite moment calculation. -/
def nodes : Fin 6 → ℝ := ![0, 3 / 20, 1 / 4, 5 / 8, 11 / 12, 1]

/-- The manuscript's logarithmic coefficients `c_y`, in the order of `nodes`. -/
def weights : Fin 6 → ℝ := ![47 / 495, 15625 / 66861, -143 / 216, -2048 / 17955, -729 / 14168,
  229 / 459]

/-- The odd logarithm on the interval `(-1, 1)`. -/
def oddLog (z : ℝ) : ℝ := 1 / 2 * Real.log ((1 + z) / (1 - z))

/-- The manuscript's `F(1 / u)` for `0 < u < 1`. Integer specialization uses `u = 60 / n`. -/
def scaledLog (u : ℝ) : ℝ :=
  (oddLog u - 2 * oddLog (u / 2)) / u +
    ∑ j : Fin 6, weights j * Real.log (1 - nodes j * u ^ 2)

private def oddTaylor (z : ℝ) : ℝ := ∑ k ∈ Finset.range 9, z ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

private def logTaylor (z : ℝ) : ℝ := ∑ k ∈ Finset.range 8, z ^ (k + 1) / ((k : ℝ) + 1)

lemma sum_weights : (∑ j : Fin 6, weights j) = 0 := by
  norm_num [Fin.sum_univ_succ, weights, Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma sum_abs_weights : (∑ j : Fin 6, |weights j|) ≤ 2 := by
  norm_num [Fin.sum_univ_succ, weights, Matrix.cons_val_zero, Matrix.cons_val_succ, abs_of_pos,
    abs_of_neg, abs_div]

lemma nodes_bounds (j : Fin 6) : 0 ≤ nodes j ∧ nodes j ≤ 1 := by
  fin_cases j <;> norm_num [nodes, Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma oddLog_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    |oddLog z - oddTaylor z| ≤ 2 * z ^ 19 := by
  have h := Real.sum_range_sub_log_div_le (x := z) (by rw [abs_of_nonneg hz]; linarith) 9
  have hsq : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  have hden : 0 < 1 - z ^ 2 := by linarith
  rw [abs_of_nonneg hz] at h
  change |oddLog z - oddTaylor z| ≤ z ^ 19 / (1 - z ^ 2) at h
  have hfactor : 0 ≤ 1 - 2 * z ^ 2 := by linarith
  exact h.trans ((div_le_iff₀ hden).2 (by
    nlinarith only [mul_nonneg (pow_nonneg hz 19) hfactor]))

private lemma log_bound {u y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |Real.log (1 - y * u ^ 2) + logTaylor (y * u ^ 2)| ≤ 2 * u ^ 18 := by
  let z := y * u ^ 2
  have hz : 0 ≤ z := mul_nonneg hy (sq_nonneg u)
  have hz' : z ≤ u ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hy'
  have hsq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  have hden : 0 < 1 - z := by linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := z) (by rw [abs_of_nonneg hz]; linarith) 8
  rw [abs_of_nonneg hz] at h
  have hp : z ^ 9 ≤ u ^ 18 := by
    calc
      z ^ 9 ≤ (u ^ 2) ^ 9 := by gcongr
      _ = u ^ 18 := by ring
  calc
    |Real.log (1 - y * u ^ 2) + logTaylor (y * u ^ 2)| = |(∑ k ∈ Finset.range 8, z ^ (k +
      1) / ((k : ℝ) + 1)) + Real.log (1 - z)| := by
      rw [add_comm]; rfl
    _ ≤ z ^ 9 / (1 - z) := h
    _ ≤ 2 * u ^ 18 := (div_le_iff₀ hden).2 (by
      have hfactor : 0 ≤ 1 - 2 * z := by linarith
      nlinarith only [hp, mul_nonneg (pow_nonneg hu 18) hfactor])

/-- The finite Taylor polynomials cancel in degrees below sixteen. -/
private lemma polynomial_cancellation (u : ℝ) :
    oddTaylor u - 2 * oddTaylor (u / 2) - u * (∑ j : Fin 6, weights j * logTaylor (nodes j *
      u ^ 2)) = -leadingLogCoefficient * u ^ 17 := by
  simp only [oddTaylor, logTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, nodes, weights, Matrix.cons_val_zero, Matrix.cons_val_succ,
      leadingLogCoefficient]
  norm_num
  ring

/-- The logarithmic remainder bound after cancellation of the first seven moments. -/
lemma scaledLog_bound {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 2) :
    |scaledLog u + leadingLogCoefficient * u ^ 16| ≤ 10 * u ^ 18 := by
  have h1 := oddLog_bound hu.le hu'
  have h2 := oddLog_bound (z := u / 2) (by positivity) (by linarith)
  have hpow : (u / 2) ^ 19 ≤ u ^ 19 := by
    gcongr
    linarith
  let E : ℝ := (oddLog u - oddTaylor u) - 2 * (oddLog (u / 2) - oddTaylor (u / 2))
  have hE : |E / u| ≤ 6 * u ^ 18 := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
    calc
      |E| ≤ |oddLog u - oddTaylor u| + |2 * (oddLog (u / 2) - oddTaylor (u / 2))| := abs_sub _ _
      _ ≤ 6 * u ^ 18 * u := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]; nlinarith
  let F : ℝ := ∑ j : Fin 6, weights j * (Real.log (1 - nodes j * u ^ 2) + logTaylor (nodes j *
    u ^ 2))
  have hF : |F| ≤ 4 * u ^ 18 := by
    calc
      |F| ≤ ∑ j : Fin 6, |weights j * (Real.log (1 - nodes j * u ^ 2) + logTaylor (nodes j *
        u ^ 2))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 6, |weights j| * (2 * u ^ 18) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        obtain ⟨hnonneg, hle⟩ := nodes_bounds j
        exact mul_le_mul_of_nonneg_left (log_bound hu.le hu' hnonneg hle) (abs_nonneg _)
      _ = (∑ j : Fin 6, |weights j|) * (2 * u ^ 18) := by rw [Finset.sum_mul]
      _ ≤ 4 * u ^ 18 := by
        exact (mul_le_mul_of_nonneg_right sum_abs_weights (by positivity)).trans_eq (by ring)
  have hEF : scaledLog u + leadingLogCoefficient * u ^ 16 = E / u + F := by
    simp only [scaledLog, E, F, mul_add, Finset.sum_add_distrib]
    field_simp [hu.ne']
    have h := polynomial_cancellation u
    simp only [mul_comm (nodes _) (u ^ 2)] at h
    linear_combination h
  rw [hEF]
  exact (abs_add_le _ _).trans (by linarith)

end LangWaldschmidt
