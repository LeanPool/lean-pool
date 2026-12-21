/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic

/-! # Brownian fredholm controls -/

@[expose] public section

open scoped Matrix BigOperators Topology
open Filter
open Matrix

namespace PathLaws

/-- Eliminate the propagation part of a finite discrete extended kernel using
`Matrix.det_mul` and the Weinstein–Aronszajn identity `Matrix.det_one_sub_mul_comm`. -/
theorem det_extendedKernel_reduce {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ)
    (W D : Matrix ι ι ℝ) (hW : det (1 + W * D) = 1) :
    det (1 - (A * B - W) * D) =
      det (1 - (B * D) * ((1 + W * D)⁻¹ * A)) := by
  let P : Matrix ι ι ℝ := 1 + W * D
  have hunit : IsUnit P.det := hW ▸ isUnit_one
  -- Factor out the invertible propagation matrix of determinant one.
  have hfactor :
      1 - (A * B - W) * D = P * (1 - (P⁻¹ * A) * (B * D)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left P A hunit, Matrix.sub_mul]
    unfold P
    rw [Matrix.mul_assoc A B D, sub_sub_eq_add_sub]
  -- Swap the two rectangular factors after eliminating the propagation determinant.
  rw [hfactor, Matrix.det_mul, show P.det = 1 from hW, one_mul,
    Matrix.det_one_sub_mul_comm]

/-- The entrywise Hadamard bound from the Gram spectrum
`Matrix.IsHermitian.det_eq_prod_eigenvalues` and `Real.geom_mean_le_arith_mean`. -/
theorem sq_det_le_pow_of_abs_entries_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    A.det ^ 2 ≤ ((n : ℝ) * C^2) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    -- The squared determinant is the product of the nonnegative Gram eigenvalues.
    let G := Aᴴ * A
    have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    let z := hG.isHermitian.eigenvalues
    have hz : ∀ i, 0 ≤ z i := hG.eigenvalues_nonneg
    have hdet : A.det ^ 2 = ∏ i, z i := by
      calc
        _ = G.det := by simp [G, Matrix.det_mul, pow_two]
        _ = _ := by simpa [z] using hG.isHermitian.det_eq_prod_eigenvalues
    -- Bound their arithmetic mean by bounding the trace entry by entry.
    have htrace : G.trace ≤ (n + 1 : ℝ) ^ 2 * C^2 := by
      unfold G
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_trivial, ← pow_two]
      calc
        _ ≤ ∑ _i : Fin (n+1), ∑ _j : Fin (n+1), C^2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_le_sq.mpr
            (by simpa [abs_of_nonneg hC] using hA j i)
        _ = _ := by simp [pow_two, mul_assoc]
    have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin (n+1) => 1) z
      (by simp) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_one]
        positivity) (fun i _ => hz i)
    have ham' : (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ (n + 1 : ℝ) * C^2 := by
      have hh : (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ G.trace / (n + 1 : ℝ) := by
        rw [hG.isHermitian.trace_eq_sum_eigenvalues]
        simpa [z] using ham
      refine hh.trans ((div_le_iff₀ (show (0 : ℝ) < n + 1 by positivity)).2 ?_)
      nlinarith only [htrace]
    rw [hdet]
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hz i) _) ham' (n+1)
    rw [← Real.rpow_mul_natCast (Finset.prod_nonneg fun i _ => hz i)] at hpow
    simpa [show (n + 1 : ℝ) ≠ 0 by positivity] using hpow

/-- Factor the row and column weights using `Matrix.det_diagonal` and apply
`sq_det_le_pow_of_abs_entries_le` to the resulting bounded matrix. -/
theorem abs_det_le_of_separable_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C * w i * w j) :
    |A.det| ≤ (Real.sqrt n * C) ^ n * ∏ i, w i ^ 2 := by
  -- Dividing by both factors leaves entries bounded by the same constant.
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j / (w i * w j)
  have h₀ (i j : Fin n) : |A₀ i j| ≤ C := by
    change |A i j / (w i * w j)| ≤ C
    rw [abs_div, abs_of_pos (mul_pos (hw i) (hw j)), div_le_iff₀ (mul_pos (hw i) (hw j))]
    simpa only [mul_assoc] using hA i j
  have hM : A = diagonal w * A₀ * diagonal w := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change A i j = w i * (A i j / (w i * w j)) * w j
    field_simp [(hw i).ne', (hw j).ne']
  have hd : |A₀.det| ≤ (Real.sqrt n * C) ^ n := by
    have hs := sq_det_le_pow_of_abs_entries_le A₀ hC h₀
    have heq : ((Real.sqrt n * C) ^ n) ^ 2 = ((n : ℝ) * C^2) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh : 0 ≤ (Real.sqrt n * C) ^ n := by positivity
    apply le_of_not_gt
    intro h
    have hlt := pow_lt_pow_left₀ h hh (show 2 ≠ 0 by decide)
    rw [heq, sq_abs] at hlt
    exact (not_lt_of_ge hs) hlt
  -- Restore the diagonal weights in the determinant.
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => (hw i).le)]
  have hp : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ => (hw i).le
  rw [show (∏ i, w i ^ 2) = (∏ i, w i) ^ 2 by rw [Finset.prod_pow]]
  calc
    _ ≤ (∏ i, w i) * (Real.sqrt n * C) ^ n * (∏ i, w i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hp) hp
    _ = _ := by ring

/-- The absolute Fredholm coefficient majorant is summable by
`summable_of_ratio_norm_eventually_le` and the exponential bound from `Real.add_one_le_exp`. -/
theorem summable_fredholm_hadamard (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun n : ℕ => (Real.sqrt n * C)^n / (n.factorial : ℝ)) := by
  -- Bound the change in the square-root power between successive dimensions.
  have hs (n : ℕ) (hn : 1 ≤ n) :
      (Real.sqrt (n + 1 : ℝ)) ^ n ≤ Real.exp (1 / 2) * (Real.sqrt n) ^ n := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he : (1 + (n : ℝ)⁻¹)^n ≤ Real.exp 1 := by
      calc
        _ ≤ (Real.exp (n : ℝ)⁻¹)^n := by
          apply pow_le_pow_left₀ (by positivity)
          simpa [add_comm] using Real.add_one_le_exp (n : ℝ)⁻¹
        _ = _ := by rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hn0.ne']
    have he' : (n + 1 : ℝ)^n ≤ Real.exp 1 * (n : ℝ)^n := by
      calc
        _ = (1 + (n : ℝ)⁻¹)^n * (n : ℝ)^n := by
          rw [← mul_pow]
          congr 1
          rw [add_mul, one_mul, inv_mul_cancel₀ hn0.ne', add_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
    have hleft : ((Real.sqrt (n + 1 : ℝ))^n)^2 = (n + 1 : ℝ)^n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hright : (Real.exp (1 / 2) * (Real.sqrt n)^n)^2 =
        Real.exp 1 * (n : ℝ)^n := by
      rw [mul_pow, ← Real.exp_natCast_mul, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt (by positivity)]
      norm_num
    apply le_of_not_gt
    intro hbad
    have := pow_lt_pow_left₀ hbad (by positivity) (show 2 ≠ 0 by decide)
    rw [hleft, hright] at this
    exact (not_lt_of_ge he') this
  -- The factorial gives a ratio bound tending to zero.
  have hsmall : Tendsto (fun n : ℕ => C * Real.exp (1 / 2) / Real.sqrt (n + 1 : ℝ))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    simpa [div_eq_mul_inv] using h.const_mul (C * Real.exp (1 / 2))
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hsmalln
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn0 : 0 < (n + 1 : ℝ) := by positivity
  have hsq : Real.sqrt (n + 1 : ℝ)^2 = n + 1 := Real.sq_sqrt hn0.le
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hratio :
      (Real.sqrt (↑(n + 1) : ℝ) * C) ^ (n + 1) / ↑(n + 1).factorial
        ≤ (C * Real.exp (1 / 2) / Real.sqrt (n + 1 : ℝ)) *
            ((Real.sqrt n * C)^n / n.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    rw [mul_pow]
    have hsp : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 hn0
    field_simp
    simp only [mul_pow, hsq]
    have hs0 := mul_le_mul_of_nonneg_right (hs n hn)
      (show 0 ≤ C^n * C * (n + 1 : ℝ) by positivity)
    nlinarith only [hs0]
  exact hratio.trans (mul_le_mul_of_nonneg_right hsmalln (by positivity))


end PathLaws
