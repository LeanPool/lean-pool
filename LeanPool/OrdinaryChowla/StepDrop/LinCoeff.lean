/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Affine
public import LeanPool.OrdinaryChowla.OrbitNet.Coefficient
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Exact coefficients of the inverse progression pullback -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.StepDrop

theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem unit_scale (H : ℝ) (α : Unit →₀ ℕ) : monomialScale (fun _ => H) α = H ^ α () := by
  conv_lhs => rw [← unit_single α]
  rw [monomialScale, Finsupp.prod_single_index (by simp)]

open MvPolynomial in
theorem lin_coeff (a b : ℚ) (n : ℕ) (α : Unit →₀ ℕ) :
    ((lin a b ()) ^ n).coeff α = b ^ α () * a ^ (n - α ()) * (n.choose (α ()) : ℚ) := by
  have h (k : ℕ) :
      (((C b * X () : MvPolynomial Unit ℚ) ^ k * C a ^ (n - k) * (n.choose k :
        MvPolynomial Unit ℚ))).coeff α =
        (b ^ k * a ^ (n - k) * (n.choose k : ℚ)) * (if Finsupp.single () k = α then 1 else 0) := by
    rw [show ((C b * X () : MvPolynomial Unit ℚ) ^ k * C a ^ (n - k) * (n.choose k :
      MvPolynomial Unit ℚ)) =
       C (b ^ k * a ^ (n - k) * (n.choose k : ℚ)) * X () ^ k by
         rw [mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast]; ring,
      coeff_C_mul, coeff_X_pow]
    simp only [eq_comm]
  rw [lin, add_comm, add_pow, coeff_sum, Finset.sum_eq_single (α ())]
  · rw [h, ite_eq_left (unit_single α), mul_one]
  · intro k _ hk
    have hn : Finsupp.single () k ≠ α := by
      intro e
      exact hk (by simpa using DFunLike.congr_fun e ())
    rw [h, ite_eq_right hn, mul_zero]
  · intro hn
    have hlt : n < α () := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
    rw [h, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Coefficient of degree `k` in the inverse affine substitution applied to the monomial of
degree `n`. -/
def backCoeff (a : ℤ) (q n k : ℕ) : ℚ :=
  ((-a : ℚ) ^ (n - k) * (n.choose k : ℚ)) / (q : ℚ) ^ n

theorem inv_lin_coeff (a : ℤ) (q n : ℕ) (α : Unit →₀ ℕ) :
    ((lin (-(a : ℚ) / q) (q : ℚ)⁻¹ ()) ^ n).coeff α = backCoeff a q n (α ()) := by
  rw [lin_coeff, backCoeff]
  by_cases hk : α () ≤ n
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← inv_pow]
    conv_rhs => rhs; rw [← Nat.add_sub_of_le hk, pow_add]
    ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration M s)

theorem back_coefficients (a : ℤ) (q : ℕ) (p : PolyGroup F) (α : Unit →₀ ℕ) :
    coefficients ((pull F (-(a : ℚ) / q) (q : ℚ)⁻¹ p).coord : VectorPolynomial Unit ℚ M) α =
    ∑ j : Fin (s + 1), backCoeff a q j.val (α ()) •
      coefficients (p.coord : VectorPolynomial Unit ℚ M) (Finsupp.single () j.val) := by
  rw [pull_log]
  have hp : DegreeLE wt s (p.coord : VectorPolynomial Unit ℚ M) :=
    ((F.polynomialOrbitCoordinates wt).symm p).degreeLE
  conv_lhs => rw [Chowla.OrbitNet.univariate_sum _ hp]
  simp only [map_sum, sum_apply, coefficients_substitute_monomial,
    ← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X, inv_lin_coeff]

theorem back_integer (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s) :
    (q : ℝ) ^ s * (backCoeff a q n k : ℝ) =
      (((q : ℤ) ^ (s - n) * (-a) ^ (n - k) * (n.choose k : ℤ) : ℤ) : ℝ) := by
  unfold backCoeff
  push_cast
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hn, pow_add]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  field_simp

theorem back_estimate (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s)
    (H B M v : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a : ℝ)| ≤ B * H) (hv : |v| ≤ M / H ^ n) :
    |(backCoeff a q n k : ℝ) * v| ≤ ((B * 2) ^ s * M) / H ^ k := by
  have hB0 : 0 < B := by linarith
  by_cases hk : k ≤ n
  · have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hb : |(backCoeff a q n k : ℝ)| ≤ H ^ (n - k) * (B * 2) ^ s := by
      unfold backCoeff
      push_cast
      rw [abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, abs_pow, Nat.abs_cast]
      refine le_trans (div_le_self (by positivity) (one_le_pow₀ hq')) ?_
      calc
        _ ≤ (B * H) ^ (n - k) * (2 : ℝ) ^ n := by
          apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) _ (by positivity) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow n k
        _ = H ^ (n - k) * (B ^ (n - k) * (2 : ℝ) ^ n) := by rw [mul_pow]; ring
        _ ≤ H ^ (n - k) * (B * 2) ^ s := by
          rw [mul_pow]
          gcongr <;> first | omega | norm_num
    rw [abs_mul]
    refine (mul_le_mul hb hv (abs_nonneg _) (by positivity)).trans ?_
    have hpow : H ^ n = H ^ (n - k) * H ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow]
    exact le_of_eq (by field_simp)
  · have hzero : backCoeff a q n k = 0 := by
      unfold backCoeff
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
      simp
    rw [hzero, Rat.cast_zero, zero_mul, abs_zero]
    positivity

end Chowla.StepDrop
