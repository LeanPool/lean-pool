/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Gaussian derivative bound -/

public section

namespace C187.PassB

open Polynomial

private noncomputable def unitGaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 4)

private lemma unitGaussian_deriv (x : ℝ) :
    HasDerivAt unitGaussian (-(1 / 2) * x * unitGaussian x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-(1 / 2) * x) x := by
    convert ((hasDerivAt_id' x).pow 2).neg.div_const 4 using 1
    ring
  change HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 4))
    (-(1 / 2) * x * Real.exp (-(x ^ 2) / 4)) x
  simpa only [mul_comm] using h.exp

private lemma iteratedDeriv_unitGaussian (n : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv n unitGaussian = fun x => p.eval x * unitGaussian x := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative + p * monomial 1 (-(1 / 2)), ?_⟩
    funext x
    rw [iteratedDeriv_succ, hp]
    have h : HasDerivAt (fun y => p.eval y * unitGaussian y)
        (p.derivative.eval x * unitGaussian x + p.eval x * (-(1 / 2) * x * unitGaussian x)) x :=
      (p.hasDerivAt x).mul (unitGaussian_deriv x)
    rw [h.deriv, eval_add, eval_mul, eval_monomial, pow_one]
    ring

private lemma monomial_le_exp (n : ℕ) (x : ℝ) :
    |x| ^ n ≤ ((8 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 8)) *
      Real.exp (x ^ 2 / 8) := by
  have hsmall : |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - (1 / 2)), sq_abs x]
  have he := Real.pow_div_factorial_le_exp ((1 + x ^ 2) / 8) (by positivity) n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have he' := (div_le_iff₀ hf).mp he
  calc
    _ ≤ (1 + x ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg _) hsmall _
    _ = (8 : ℝ) ^ n * ((1 + x ^ 2) / 8) ^ n := by rw [← mul_pow]; ring
    _ ≤ (8 : ℝ) ^ n * (Real.exp ((1 + x ^ 2) / 8) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by rw [add_div, Real.exp_add]; ring

private lemma polynomial_le_exp (p : ℝ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |p.eval x| ≤ C * Real.exp (x ^ 2 / 8) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Cp, hp, hCp⟩ := hp
    obtain ⟨Cq, hq, hCq⟩ := hq
    refine ⟨Cp + Cq, by positivity, fun x => ?_⟩
    rw [eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hCp x) (hCq x))
  | monomial n a =>
    let c := |a| * ((8 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 8))
    have hcn : 0 ≤ c := by dsimp [c]; positivity
    refine ⟨c + 1, by positivity, fun x => ?_⟩
    rw [eval_monomial, abs_mul, abs_pow]
    calc
      _ ≤ c * Real.exp (x ^ 2 / 8) := by
        dsimp [c]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (monomial_le_exp n x) (abs_nonneg a)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- The exact normalized one-axis Gaussian derivative has a widening
bound at every order, uniformly in its positive scale. -/
theorem gaussian_density_iteratedDeriv_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ), 0 < s → ∀ x,
      |iteratedDeriv n (Mehler.density s) x| ≤
        C / (Real.sqrt s) ^ (n + 1) * Real.exp (-(x ^ 2) / (8 * s)) := by
  obtain ⟨p, hp⟩ := iteratedDeriv_unitGaussian n
  obtain ⟨C, hC, hbound⟩ := polynomial_le_exp p
  refine ⟨C / (2 * Real.sqrt Real.pi), by positivity, fun s hs x => ?_⟩
  let r := Real.sqrt s
  let a := 2 * Real.sqrt Real.pi
  let d := (r * a)⁻¹
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by change 0 ≤ (r * a)⁻¹; positivity
  have hsq : r ^ 2 = s := Real.sq_sqrt hs.le
  have hscaled : Mehler.density s = fun q => d * unitGaussian (r⁻¹ * q) := by
    funext q
    unfold Mehler.density unitGaussian
    change Real.exp (-(q ^ 2) / (4 * s)) / r / a =
      (r * a)⁻¹ * Real.exp (-((r⁻¹ * q) ^ 2) / 4)
    rw [mul_pow, inv_pow, hsq]
    have harg : -(s⁻¹ * q ^ 2) / 4 = -(q ^ 2) / (4 * s) := by ring
    rw [harg]
    ring
  have hdiff : ContDiff ℝ n unitGaussian := by unfold unitGaussian; fun_prop
  rw [hscaled, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hdiff, hp]
  change |d * (r⁻¹ ^ n * (p.eval (r⁻¹ * x) * unitGaussian (r⁻¹ * x)))| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ n)]
  have hG : 0 ≤ unitGaussian (r⁻¹ * x) := by unfold unitGaussian; positivity
  rw [abs_of_nonneg hG]
  calc
    _ ≤ d * (r⁻¹ ^ n * (C * Real.exp ((r⁻¹ * x) ^ 2 / 8) *
        unitGaussian (r⁻¹ * x))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound _) hG) (by positivity)) hd
    _ = _ := by
      change (r * a)⁻¹ * (r⁻¹ ^ n * (C * Real.exp ((r⁻¹ * x) ^ 2 / 8) *
          Real.exp (-((r⁻¹ * x) ^ 2) / 4))) =
        C / a / r ^ (n + 1) * Real.exp (-(x ^ 2) / (8 * s))
      have hi : r⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hsq]
      rw [mul_assoc C, ← Real.exp_add, mul_pow, hi]
      have harg : s⁻¹ * x ^ 2 / 8 + -(s⁻¹ * x ^ 2) / 4 = -(x ^ 2) / (8 * s) := by ring
      rw [harg, pow_succ r n]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow]
      ring

end C187.PassB
