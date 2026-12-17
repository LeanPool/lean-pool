/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelPolynomial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-! # Cubic Opposite Panel Low Digit Polynomial -/

@[expose] public section

namespace U1.OppositePanelPolynomial

open Polynomial

/-- The two numerator coefficients needed for the reciprocal expansion at
degree 2*b, after clearing with (t(t+1))^(2R). -/
noncomputable def lowDigitCoefficients (R b : ℕ) : P →ₗ[F] F :=
  lcoeff F (4 * R) + lcoeff F (4 * R - 2 * b)

theorem lowDigitCoefficients_apply (R b : ℕ) (q : P) :
    lowDigitCoefficients R b q = q.coeff (4 * R) + q.coeff (4 * R - 2 * b) :=
  rfl

private theorem expand_binary_pow (h : ℕ) (q : P) : expand F (2 ^ h) q = q ^ (2 ^ h) := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ', expand_mul, ih, ZMod.expand_card, ← pow_mul, mul_comm 2]

local notation "c" => ((X : P) ^ 4 + X)

private theorem centerDegree : (c).natDegree = 4 := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private theorem centerMonic : (c).Monic :=
  by
  rw [Monic, leadingCoeff, centerDegree, coeff_add, coeff_X_pow_self]
  simp [coeff_X]

private theorem centerGap (r : ℕ) : (c ^ (r + 1)).coeff (4 * r + 2) = 0 := by
  induction r with
  | zero => simp [coeff_X_pow, coeff_X]
  | succ r
    ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_X_pow',
      show 4 * (r + 1) + 2 = (4 * (r + 1) + 1) + 1 by omega, coeff_mul_X]
    have h₁ : 4 ≤ 4 * (r + 1) + 2 := by omega
    have hdeg : (c ^ (r + 1)).natDegree < 4 * (r + 1) + 1 :=
      by
      rw [natDegree_pow, centerDegree]
      omega
    rw [show 4 * (r + 1) + 1 + 1 = 4 * (r + 1) + 2 by omega]
    simp only [ite_eq_left h₁, show 4 * (r + 1) + 2 - 4 = 4 * r + 2 by omega, ih,
      coeff_eq_zero_of_natDegree_lt hdeg, add_zero]

private theorem zMonic : z.Monic :=
  by
  rw [Monic, leadingCoeff, z_degree, z, ← C_1, coeff_add, coeff_add, coeff_X_pow_self,
    coeff_X, coeff_C]
  decide

private theorem zNextCoeff : z.nextCoeff = 1 :=
  by
  rw [nextCoeff, z_degree, ite_eq_right (by decide : 2 ≠ (0 : ℕ)), z, ← C_1, coeff_add,
    coeff_add, coeff_X_pow, coeff_X, coeff_C]
  decide

private theorem binary_odd_cast {r : ℕ} (hr : Odd r) : (r : F) = 1 :=
  by
  obtain ⟨a, rfl⟩ := hr
  simp [show (2 : F) = 0 by decide]

/-- At the binary position b = 2^h, the cleared center is detected. -/
theorem lowDigitCoefficients_center (h r : ℕ) (hr : 0 < r) :
    lowDigitCoefficients (2 ^ h * r) (2 ^ h)
        (tangent (2 ^ h * r) (2 ^ h * r) * key (2 ^ h * r)) =
      1 :=
  by
  let b : ℕ := 2 ^ h
  have hb : 0 < b := pow_pos (by decide) h
  have hcenter : tangent (b * r) (b * r) * key (b * r) = c ^ (b * r) :=
    by
    rw [tangent, key, ← mul_pow, ← mul_pow]
    congr 1
    unfold z
    have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
    linear_combination ((X : P) ^ 2 + X ^ 3) * htwo
  have htop : (c ^ (b * r)).coeff (4 * (b * r)) = 1 :=
    by
    have hdeg : (c ^ (b * r)).natDegree = 4 * (b * r) := by
      rw [natDegree_pow, centerDegree, mul_comm]
    rw [← hdeg, coeff_natDegree, (centerMonic.pow _).leadingCoeff]
  have hgap : (c ^ (b * r)).coeff (4 * (b * r) - 2 * b) = 0 :=
    by
    have hpow : c ^ (b * r) = expand F b (c ^ r) := by
      rw [show expand F b (c ^ r) = (c ^ r) ^ b from expand_binary_pow h _, ← pow_mul,
        mul_comm r b]
    have hindex : 4 * (b * r) - 2 * b = (4 * r - 2) * b :=
      by
      rw [Nat.sub_mul]
      congr 1
      ring
    rw [hpow, hindex, coeff_expand_mul hb]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [show 4 * (s + 1) - 2 = 4 * s + 2 by omega]
    exact centerGap s
  change lowDigitCoefficients (b * r) b _ = _
  rw [lowDigitCoefficients_apply, hcenter, htop, hgap, add_zero]

/-- The same position annihilates the common lower/upper key when r is odd. -/
theorem lowDigitCoefficients_key (h r : ℕ) (hr : Odd r) :
    lowDigitCoefficients (2 ^ h * r) (2 ^ h) (key (2 * (2 ^ h * r))) = 0 :=
  by
  let b : ℕ := 2 ^ h
  have hb : 0 < 2 * b := by dsimp [b]; positivity
  have htop : (key (2 * (b * r))).coeff (4 * (b * r)) = 1 :=
    by
    have hdeg : (key (2 * (b * r))).natDegree = 4 * (b * r) :=
      by
      rw [key_degree]
      omega
    rw [← hdeg, coeff_natDegree]
    exact (zMonic.pow _).leadingCoeff
  have hnext : (key (2 * (b * r))).coeff (4 * (b * r) - 2 * b) = 1 :=
    by
    have hpow : key (2 * (b * r)) = expand F (2 * b) (z ^ r) :=
      by
      rw [show 2 * b = 2 ^ (h + 1) by simp [b, pow_succ, mul_comm], expand_binary_pow, ←
        pow_mul, pow_succ, key]
      congr 1
      change 2 * (b * r) = r * (b * 2)
      ac_rfl
    have hindex : 4 * (b * r) - 2 * b = (2 * r - 1) * (2 * b) :=
      by
      rw [Nat.sub_mul, one_mul]
      congr 1
      ring
    rw [hpow, hindex, coeff_expand_mul hb]
    have heq : (z ^ r).natDegree = 2 * r := key_degree r
    have hcoeff : (z ^ r).nextCoeff = 1 := by
      rw [zMonic.nextCoeff_pow, zNextCoeff, nsmul_eq_mul, mul_one, binary_odd_cast hr]
    have hrpos : 0 < r := by obtain ⟨a, rfl⟩ := hr; omega
    simpa only [nextCoeff, heq, ite_eq_right (show 2 * r ≠ 0 by omega)] using hcoeff
  rw [lowDigitCoefficients_apply, htop, hnext]
  decide

/-- The cleared lower readings beyond offset sum 2*b miss both coefficients. -/
theorem lowDigitCoefficients_lower (R b u v : ℕ) (hu : u ≤ 2 * R) (hv : v ≤ 2 * R)
    (hfar : 2 * b < u + v) : lowDigitCoefficients R b (tangent (2 * R - u) (2 * R - v)) = 0 :=
  by
  have hdeg : (tangent (2 * R - u) (2 * R - v)).natDegree ≤ (2 * R - u) + (2 * R - v) :=
    by
    unfold tangent
    exact natDegree_mul_le.trans (by simp)
  rw [lowDigitCoefficients_apply, coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

end U1.OppositePanelPolynomial
