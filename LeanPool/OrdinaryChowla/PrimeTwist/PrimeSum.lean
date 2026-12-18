/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.TwistedEngine
public import LeanPool.OrdinaryChowla.PrimeTwist.PartialSummation
public import LeanPool.OrdinaryChowla.PrimeTwist.Uniform
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Nonvanishing

/-!
# Uniform twisted Dirichlet character sums over dyadic prime intervals

All moduli, imprimitive characters and real frequencies are allowed.
Only a principal character contributes a main term. The logarithmic loss
in the error is cubic, including when the endpoints are sharp.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

open Finset

variable {N : ℕ} [NeZero N]

/-- The archimedean character times a Dirichlet character. -/
def twistedChar (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ n * phase u n

/-- Uniform estimate for log-weighted prefixes, with an arbitrary upper envelope. -/
theorem norm_log_prime_sum (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x : ℝ) ≤ X) :
    ‖∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)‖ ≤
      (if χ = 1 then 2 * (X + 2) / (1 + |u|) else 0) +
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hI := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH hGRH χ hs)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hL := two_le_conductorLog (N := N) u (hx'.trans hxX)
  have hδ : 0 < (conductorLog N u X)⁻¹ := inv_pos.mpr (by linarith)
  have hδ₂ : (conductorLog N u X)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hS := norm_twisted_sum hI u hx hδ hδ₂
  let a := fun n : ℕ => χ n * (Λ n : ℂ)
  have heq : (∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, twist a u n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [twistedChar, twist, a, ArithmeticFunction.vonMangoldt_apply_prime
      (mem_filter.mp hn).2]
    ring
  rw [heq]
  refine (norm_prime_sum_le_full (coeff_twist hI.coeff_le u) hx).trans ?_
  refine (add_le_add hS le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ (conductorLog_prefix u hx' hxX)
  split_ifs with hχ
  · rw [norm_one, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Bound the square root and short logarithm after partial summation. -/
theorem dyadic_error_le {Q : ℝ} (hQ : 2 ≤ Q) (u : ℝ) (N : ℕ) [NeZero N] :
    2 * (9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 *
      Real.log (2 * Q + 6)) / Real.log Q ≤
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsqrt : Real.sqrt (2 * Q + 1) ≤ 2 * Real.sqrt Q := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by linarith),
      mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ hlog]
  calc
    _ ≤ 2 * (9000 * (2 * Real.sqrt Q) * (conductorLog N u (2 * Q)) ^ 3 *
        (4 * Real.log Q)) := by
      gcongr
      exact dyadic_log_le hQ
    _ = _ := by ring

/-- A sharp cutoff on any nonempty subinterval of the dyadic range. -/
theorem norm_twisted_prime_interval (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q)
    {a b : ℕ} (ha : Q ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * Q) :
    ‖∑ p ∈ Icc a b with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have ha' : 2 ≤ a := by exact_mod_cast hQ.trans ha
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  let B := (if χ = 1 then 2 * (2 * Q + 2) / (1 + |u|) else 0) +
    9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 * Real.log (2 * Q + 6)
  have hB : 0 ≤ B := by unfold B; split <;> positivity
  have h := norm_prime_sum_of_log (twistedChar χ u) (B := 2 * B) ha' hab (by
    intro n han hnb
    refine norm_prime_sum_interval (fun k => twistedChar χ u k * (Real.log k : ℂ)) ha' han ?_
    intro x hx hxn
    exact norm_log_prime_sum hGRH χ u hx
      (le_trans (by exact_mod_cast hxn.trans hnb : (x : ℝ) ≤ b) hb))
  refine h.trans ?_
  refine (div_le_div_of_nonneg_left
    (by positivity) hlog (Real.log_le_log (by linarith) ha)).trans ?_
  unfold B
  rw [mul_add, add_div]
  refine add_le_add ?_ (dyadic_error_le hQ u N)
  split_ifs with hχ
  · rw [← mul_div_assoc, div_div, mul_comm (1 + |u|) (Real.log Q)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Dyadic half-open interval with real endpoints. -/
theorem norm_twisted_prime_dyadic (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q) :
    ‖∑ p ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hab : ⌈Q⌉₊ < ⌈2 * Q⌉₊ :=
    Nat.lt_ceil.mpr ((Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)).trans (by linarith))
  have hb : ((⌈2 * Q⌉₊ - 1 : ℕ) : ℝ) ≤ 2 * Q :=
    (Nat.lt_ceil.mp (show ⌈2 * Q⌉₊ - 1 < ⌈2 * Q⌉₊ by omega)).le
  rw [show Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ = Icc ⌈Q⌉₊ (⌈2 * Q⌉₊ - 1) by ext; simp; omega]
  exact norm_twisted_prime_interval hGRH χ u hQ (Nat.le_ceil Q) (by omega) hb

end Chowla.PrimeTwist
