/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.BDefs
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The deformed Dirichlet series `F_κ`

`F_κ(s) = Σ_{n≥1} e^{−(κ/4) log² n} n^{−s}` (`κ > 0`) converges absolutely for every `s`, is
entire, is positive on the real axis, and is almost periodic (Bohr shifts, milestone B6).
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace DBN

/-- The coefficients `c_n = e^{−(κ/4) log²(n+1)}`. -/
def cF (κ : ℝ) (n : ℕ) : ℝ := Real.exp (-(κ / 4) * Real.log ((n : ℝ) + 1) ^ 2)

lemma cF_pos (κ : ℝ) (n : ℕ) : 0 < cF κ n := Real.exp_pos _

lemma one_le_succ (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]

/-- `c_n (n+1)^X ≤ e^{(X+2)²/κ} (n+1)^{−2}`: decay faster than any power. -/
lemma cF_mul_rpow_le {κ : ℝ} (hκ : 0 < κ) (X : ℝ) (n : ℕ) :
    cF κ n * ((n : ℝ) + 1) ^ X ≤ Real.exp ((X + 2) ^ 2 / κ) * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
  set L := Real.log ((n : ℝ) + 1) with hL
  rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos, cF, ← hL, ← Real.exp_add,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have key : 0 ≤ (κ * L - 2 * (X + 2)) ^ 2 / (4 * κ) := by positivity
  have e : (κ * L - 2 * (X + 2)) ^ 2 / (4 * κ) =
      (κ / 4) * L ^ 2 - (X + 2) * L + (X + 2) ^ 2 / κ := by
    field_simp
    ring
  nlinarith

lemma summable_rpow_neg_two : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma summable_cF_mul_rpow {κ : ℝ} (hκ : 0 < κ) (X : ℝ) :
    Summable (fun n ↦ cF κ n * ((n : ℝ) + 1) ^ X) := by
  refine (summable_rpow_neg_two.mul_left (Real.exp ((X + 2) ^ 2 / κ))).of_nonneg_of_le
    (fun n ↦ ?_) (cF_mul_rpow_le hκ X)
  have : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
  exact mul_nonneg (cF_pos κ n).le (Real.rpow_nonneg this.le _)

/-- The `n`-th term of `F_κ`. -/
def fT (κ : ℝ) (n : ℕ) (s : ℂ) : ℂ := (cF κ n : ℂ) * ((n : ℂ) + 1) ^ (-s)

lemma Ft_eq_tsum (κ : ℝ) (s : ℂ) : Ft κ s = ∑' n, fT κ n s := rfl

lemma norm_fT (κ : ℝ) (n : ℕ) (s : ℂ) :
    ‖fT κ n s‖ = cF κ n * ((n : ℝ) + 1) ^ (-s.re) := by
  have h : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [fT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cF_pos κ n), h,
    norm_natCast_cpow_of_pos (Nat.succ_pos n), neg_re]
  push_cast
  ring_nf

/-- A bound for the terms on a half-plane `Re s ≥ σ₀`. -/
lemma norm_fT_le {κ : ℝ} (n : ℕ) {s : ℂ} {σ₀ : ℝ} (hs : σ₀ ≤ s.re) :
    ‖fT κ n s‖ ≤ cF κ n * ((n : ℝ) + 1) ^ (-σ₀) := by
  rw [norm_fT]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_succ n) (by linarith)) (cF_pos κ n).le

lemma summable_fT {κ : ℝ} (hκ : 0 < κ) (s : ℂ) : Summable (fun n ↦ fT κ n s) :=
  Summable.of_norm_bounded (summable_cF_mul_rpow hκ (-s.re)) (fun n ↦ norm_fT_le n le_rfl)

/-- **B7**: `F_κ` is entire. -/
theorem differentiable_Ft' {κ : ℝ} (hκ : 0 < κ) : Differentiable ℂ (Ft κ) := by
  intro s₀
  set U : Set ℂ := {s | s₀.re - 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun s ↦ ∑' n, fT κ n s) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_cF_mul_rpow hκ (-(s₀.re - 1)))
      (fun n ↦ ?_) hU (fun n s hs ↦ norm_fT_le n (le_of_lt hs))
    intro s _
    have h0 : ((n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by linarith [one_le_succ n]
      exact_mod_cast this.ne'
    exact ((differentiableAt_id.neg.const_cpow (Or.inl h0)).const_mul _).differentiableWithinAt
  exact (hd s₀ (by simp [U])).differentiableAt (hU.mem_nhds (by simp [U]))

/-- On the real axis `F_κ` is real and positive; in particular `F_κ(0) ≠ 0`. -/
theorem Ft_zero_ne_zero {κ : ℝ} (hκ : 0 < κ) : Ft κ 0 ≠ 0 := by
  have hterm : ∀ n, fT κ n 0 = ((cF κ n : ℝ) : ℂ) := by
    intro n
    simp [fT]
  have hsum : Summable (fun n ↦ cF κ n) := by
    simpa using summable_cF_mul_rpow hκ 0
  rw [Ft_eq_tsum]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  have : 0 < ∑' n, cF κ n := hsum.tsum_pos (fun n ↦ (cF_pos κ n).le) 0 (cF_pos κ 0)
  exact_mod_cast this.ne'

end DBN
