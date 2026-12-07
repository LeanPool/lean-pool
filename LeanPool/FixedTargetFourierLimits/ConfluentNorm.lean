/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentDual
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Coefficient norms for the Hermite inverse -/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries
open Polynomial

namespace C153.ConfluentDual

noncomputable section

/-- The sum of the norms of the coefficients of a polynomial. -/
def coeffL1 (p : ℂ[X]) : ℝ := p.sum fun _ a => ‖a‖

theorem coeffL1_eq_range {p : ℂ[X]} {n : ℕ} (hn : p.natDegree < n) :
    coeffL1 p = ∑ j ∈ Finset.range n, ‖p.coeff j‖ :=
  p.sum_over_range' (fun _ => norm_zero) n hn

private theorem coeffL1_nonneg (p : ℂ[X]) : 0 ≤ coeffL1 p :=
  Finset.sum_nonneg fun j _ => norm_nonneg (p.coeff j)

/-- The triangle inequality for a finite sum of polynomials. -/
theorem coeffL1_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    coeffL1 (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coeffL1 (p i) := by
  let N := (∑ i ∈ s, (p i).natDegree) + 1
  have hdeg (i : ι) (hi : i ∈ s) : (p i).natDegree < N :=
    Nat.lt_succ_of_le (Finset.single_le_sum (fun i _ => Nat.zero_le (p i).natDegree) hi)
  have hsum : (∑ i ∈ s, p i).natDegree < N :=
    (natDegree_sum_le_of_forall_le _ _ fun i hi => Nat.le_of_lt_succ (hdeg i hi)).trans_lt
      (Nat.lt_succ_self _)
  rw [coeffL1_eq_range hsum]
  have hr : ∑ i ∈ s, coeffL1 (p i) = ∑ i ∈ s, ∑ j ∈ Finset.range N, ‖(p i).coeff j‖ :=
    Finset.sum_congr rfl fun i hi => coeffL1_eq_range (hdeg i hi)
  rw [hr, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← lcoeff_apply, map_sum]
  exact norm_sum_le _ _

@[simp] private theorem coeffL1_monomial (n : ℕ) (a : ℂ) :
    coeffL1 (monomial n a) = ‖a‖ := by
  simp [coeffL1, sum_monomial_index]

/-- A constant polynomial has just the norm of its constant coefficient. -/
@[simp] theorem coeffL1_C (a : ℂ) : coeffL1 (C a) = ‖a‖ := by
  rw [← monomial_zero_left, coeffL1_monomial]

@[simp] private theorem coeffL1_one : coeffL1 1 = 1 := by
  rw [← C_1, coeffL1_C, norm_one]

/-- The coefficient norm is submultiplicative. -/
theorem coeffL1_mul (p q : ℂ[X]) : coeffL1 (p * q) ≤ coeffL1 p * coeffL1 q := by
  rw [mul_eq_sum_sum]
  simp only [sum_def]
  calc
    _ ≤ ∑ i ∈ p.support, coeffL1 (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
      coeffL1_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ‖p.coeff i * q.coeff j‖ :=
      Finset.sum_le_sum fun i _ => by
        simpa only [coeffL1_monomial] using
          coeffL1_sum_le q.support (fun j => monomial (i + j) (p.coeff i * q.coeff j))
    _ = _ := by simp only [coeffL1, sum_def, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem coeffL1_pow (p : ℂ[X]) (k : ℕ) : coeffL1 (p ^ k) ≤ coeffL1 p ^ k := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ, pow_succ]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_right h (coeffL1_nonneg _))

private theorem coeffL1_prod_le {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    coeffL1 (∏ i ∈ s, p i) ≤ ∏ i ∈ s, coeffL1 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffL1_mul _ _).trans (mul_le_mul_of_nonneg_left ih (coeffL1_nonneg _))

private theorem coeffL1_X_sub_C (a : ℂ) : coeffL1 (X - C a) = 1 + ‖a‖ := by
  have hp : (X - C a).natDegree < 2 := by simp
  rw [coeffL1_eq_range hp, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

variable {ι : Type*} [DecidableEq ι]

/-- The exact power-weighted separation product in the coefficient norm of `L_r`. -/
theorem coeffL1_lagrangeFactor_le (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι)
    (hnorm : ∀ i ∈ s.erase r, ‖a i‖ ≤ 1) (d : ℝ) (hd : 0 < d)
    (w : ι → ℝ) (hw : ∀ i ∈ s.erase r, 0 < w i)
    (hsep : ∀ i ∈ s.erase r, d * w i ≤ ‖a r - a i‖) :
    coeffL1 (lagrangeFactor s a μ r) ≤
      (2 / d) ^ (∑ i ∈ s.erase r, μ i) / (∏ i ∈ s.erase r, w i ^ μ i) := by
  rw [lagrangeFactor, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  refine (coeffL1_prod_le _ _).trans <| Finset.prod_le_prod₀ (fun i _ => coeffL1_nonneg _) ?_
  intro i hi
  have hpos : 0 < d * w i := mul_pos hd (hw i hi)
  have hf : coeffL1 (C (a r - a i)⁻¹ * (X - C (a i))) ≤ (2 / d) / w i := by
    refine (coeffL1_mul _ _).trans ?_
    rw [coeffL1_C, coeffL1_X_sub_C, norm_inv, div_div, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul (inv_anti₀ hpos (hsep i hi)) (by linarith [hnorm i hi])
      (by positivity) (by positivity)
  rw [← div_pow]
  exact (coeffL1_pow _ _).trans (pow_le_pow_left₀ (coeffL1_nonneg _) hf _)

/-- The Hermite cardinal polynomial retains the multiplicity-weighted separation
product, with the remaining norm factor given by the reciprocal binomial bounds. -/
theorem coeffL1_fundamental_le (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι)
    (ha : Function.Injective a) (hnorm : ∀ i ∈ s, ‖a i‖ ≤ 1) (hr : r ∈ s)
    (d : ℝ) (hd : 0 < d) (w : ι → ℝ) (hw : ∀ i ∈ s.erase r, 1 ≤ w i)
    (hsep : ∀ i ∈ s.erase r, d * w i ≤ ‖a r - a i‖)
    (A : ℕ) (hA : (∑ i ∈ s.erase r, μ i) = A) (hpos : 0 < A) (t : ℕ) :
    coeffL1 (fundamental s a μ r t) ≤
      ((t.factorial : ℝ)⁻¹ * 2 ^ t) * ((2 / d) ^ A / ∏ i ∈ s.erase r, w i ^ μ i) *
        ∑ k ∈ Finset.range (μ r - t), (d⁻¹ * 2) ^ k * ((A + k - 1).choose k : ℝ) := by
  let P : ℂ[X] := X - C (a r)
  let L := lagrangeFactor s a μ r
  let B := beta s a μ r
  let T := (PowerSeries.trunc (μ r - t) B).taylor (-a r)
  have hpow (k : ℕ) : coeffL1 (P ^ k) ≤ 2 ^ k := by
    have hP : coeffL1 P ≤ 2 := by
      dsimp [P]
      rw [coeffL1_X_sub_C]
      linarith [hnorm r hr]
    exact (coeffL1_pow _ _).trans (pow_le_pow_left₀ (coeffL1_nonneg _) hP _)
  have hL : coeffL1 L ≤ (2 / d) ^ A / ∏ i ∈ s.erase r, w i ^ μ i := by
    rw [← hA]
    exact coeffL1_lagrangeFactor_le s a μ r (fun i hi => hnorm i (Finset.mem_of_mem_erase hi))
      d hd w (fun i hi => (zero_lt_one : (0 : ℝ) < 1).trans_le (hw i hi)) hsep
  have hgap (i : ι) (hi : i ∈ s.erase r) : d ≤ ‖a r - a i‖ := by
    calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * w i := mul_le_mul_of_nonneg_left (hw i hi) hd.le
      _ ≤ ‖a r - a i‖ := hsep i hi
  have hT : T = ∑ k ∈ Finset.range (μ r - t), C (PowerSeries.coeff k B) * P ^ k := by
    dsimp [T]
    rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, map_sum]
    simp only [taylor_monomial, P, sub_eq_add_neg, map_neg]
  have hTnorm : coeffL1 T ≤
      ∑ k ∈ Finset.range (μ r - t), (d⁻¹ * 2) ^ k * ((A + k - 1).choose k : ℝ) := by
    rw [hT]
    refine (coeffL1_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (coeffL1_mul _ _).trans ?_
    rw [coeffL1_C, mul_pow, mul_right_comm]
    exact mul_le_mul (norm_coeff_beta_le s a μ r ha d hd hgap A hA hpos k) (hpow k)
      (coeffL1_nonneg _) (by positivity)
  change coeffL1 (C (t.factorial : ℂ)⁻¹ * (P ^ t * (L * T))) ≤ _
  refine (coeffL1_mul _ _).trans ?_
  rw [coeffL1_C, norm_inv, Complex.norm_natCast, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (coeffL1_mul _ _).trans (mul_le_mul (hpow t) ?_ (coeffL1_nonneg _) (by positivity))
  exact (coeffL1_mul _ _).trans (mul_le_mul hL hTnorm (coeffL1_nonneg _)
    ((coeffL1_nonneg _).trans hL))

/-- An inverse row of the Stirling change of basis has coefficient norm at most `k!`. -/
theorem coeffL1_descPochhammer_le (k : ℕ) : coeffL1 (descPochhammer ℂ k) ≤ k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ← C_eq_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    refine (coeffL1_mul _ _).trans ?_
    rw [coeffL1_X_sub_C, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right ih (by positivity) |>.trans_eq (by ring)

end

end C153.ConfluentDual
