/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RatFuncEvalCore
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-! # Rational Derivative Residue

Support for the physical clock synchronization theorem. -/

@[expose] public section

namespace C179Analytic
open Polynomial

variable {k : Type*} [Field k]

local notation "pRF" => algebraMap (Polynomial k) (RatFunc k)

/-- Formal rational differentiation by the quotient rule on the canonical
reduced numerator and denominator. This does not install a derivation
instance or assume any formal-series compatibility. -/
noncomputable def rationalDerivative (v : RatFunc k) : RatFunc k :=
  pRF (derivative v.num * v.denom - v.num * derivative v.denom) / pRF (v.denom ^ 2)

/-- Finite division by a denominator nonzero at zero, to the exact order
needed for the principal part. Each step peels one constant coefficient. -/
private theorem peel (b : Polynomial k) (hb : b.eval 0 ≠ 0) (m : ℕ) (p : Polynomial k) :
    ∃ s r : Polynomial k, p = b * s + X ^ m * r ∧ ∀ i, m ≤ i → s.coeff i = 0 := by
  induction m generalizing p with
  | zero => exact ⟨0, p, by simp, fun _ _ => coeff_zero _⟩
  | succ m ih =>
    let c := p.eval 0 / b.eval 0
    let p' := (p - b * C c).divX
    have hc : (p - b * C c).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C]
      dsimp only [c]
      field_simp [hb]
      ring
    have hstep : p = b * C c + X * p' := by
      have e := X_mul_divX_add (p - b * C c)
      rw [hc, map_zero, add_zero] at e
      dsimp only [p']
      rw [e]
      ring
    obtain ⟨s,r,hs,hdeg⟩ := ih p'
    refine ⟨C c + X * s, r, ?_, ?_⟩
    · rw [hstep, hs, pow_succ]; ring
    · intro i hi
      cases i with
      | zero => omega
      | succ j =>
        rw [coeff_add, coeff_C_of_ne_zero (Nat.succ_ne_zero j), coeff_X_mul,
          hdeg j (by omega), zero_add]

private theorem quotientPrincipal (p q b s r : Polynomial k) (m : ℕ) (hb : b ≠ 0)
    (hp : p = b * s + X ^ m * r) (hq : q = X ^ m * b) :
    pRF (derivative p * q - p * derivative q) / pRF (q ^ 2) =
    pRF (X * derivative s - C (m : k) * s) / RatFunc.X ^ (m + 1) +
    pRF (derivative r * b - r * derivative b) / pRF (b ^ 2) := by
  have hB := RatFunc.algebraMap_ne_zero hb
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  rw [hp, hq]
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, sub_zero,
      Nat.zero_add, pow_one, derivative_mul, map_sub, map_add,
      map_mul, map_pow, RatFunc.algebraMap_X]
    field_simp [hB, hX]
    ring
  | succ m =>
    simp only [derivative_mul, derivative_X_pow_succ, map_sub,
      map_add, map_mul, map_pow, RatFunc.algebraMap_X, Nat.cast_succ]
    simp only [pow_succ (RatFunc.X : RatFunc k) (m + 1), pow_succ (RatFunc.X : RatFunc k) m]
    field_simp [hB, hX]
    ring

/-- The exact finite principal part of the canonical rational derivative
has no (X^{-1}) term. For (m=operatorname{ord}_0(operatorname{denom} v)),
the polynomial divided by (X^{m+1}) is supported strictly below degree (m).
The remaining fraction is regular at (0). -/
theorem rationalDerivative_zeroSimplePoleCoeff (v : RatFunc k) :
    let m := rootMultiplicity 0 v.denom
    ∃ T A B : Polynomial k, B.eval 0 ≠ 0 ∧ (∀ i, m ≤ i → T.coeff i = 0) ∧
      rationalDerivative v = pRF T / RatFunc.X ^ (m + 1) + pRF A / pRF B := by
  classical
  dsimp only
  let m := rootMultiplicity (0 : k) v.denom
  obtain ⟨b,hb,hnb⟩ := v.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (RatFunc.denom_ne_zero v) 0
  have hb₀ : b.eval 0 ≠ 0 := by
    intro h; exact hnb (dvd_iff_isRoot.mpr h)
  have hb' : b ≠ 0 := by intro h; exact hb₀ (by simp [h])
  obtain ⟨s,r,hs,hdeg⟩ := peel b hb₀ m v.num
  refine ⟨X * derivative s - C (m : k) * s, derivative r * b - r * derivative b, b ^ 2,
    by rw [eval_pow]; exact pow_ne_zero _ hb₀, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [coeff_sub, coeff_X_mul_zero, coeff_C_mul, hdeg 0 hi, mul_zero, sub_zero]
    | succ j =>
      rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, hdeg (j + 1) hi,
        zero_mul, mul_zero, sub_zero]
  · exact quotientPrincipal _ _ _ _ _ m hb' hs (by simpa only [map_zero, sub_zero] using hb)

/-- A rational function with a regular denominator cannot contribute a
negative power to an exact finite principal part. -/
private theorem coeffOfRegular {T A B : Polynomial k} (m : ℕ) (hB : B.eval 0 ≠ 0)
    (h : pRF T / RatFunc.X ^ (m + 1) = pRF A / pRF B) :
    T.coeff m = 0 := by
  have hb : B ≠ 0 := by intro hz; exact hB (by simp [hz])
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hbp : pRF B ≠ 0 := RatFunc.algebraMap_ne_zero hb
  have hbz : B.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have c : IsCoprime (X : Polynomial k) B := by
    refine ⟨-(C (B.coeff 0)⁻¹ * B.divX), C (B.coeff 0)⁻¹, ?_⟩
    calc
      -(C (B.coeff 0)⁻¹ * B.divX) * X + C (B.coeff 0)⁻¹ * B =
          C (B.coeff 0)⁻¹ * (B - X * B.divX) := by ring
      _ = C (B.coeff 0)⁻¹ * C (B.coeff 0) := by
        have hfact := X_mul_divX_add B
        have hpart : B - X * B.divX = C (B.coeff 0) :=
          sub_eq_iff_eq_add.mpr (hfact.symm.trans (add_comm _ _))
        rw [hpart]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hbz, map_one]
  have hf := (div_eq_div_iff (pow_ne_zero (m + 1) hX) hbp).mp h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_mul, ← map_mul] at hf
  have ht := RatFunc.algebraMap_injective k hf
  have hm : X ^ (m + 1) ∣ T * B := ⟨A, ht.trans (mul_comm _ _)⟩
  obtain ⟨W, hW⟩ := c.pow_left.dvd_of_dvd_mul_right hm
  rw [hW, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Direct comparison form: if the derivative is known to have at most a
simple pole at zero and a regular rational remainder, the purported
simple-pole coefficient must be zero. -/
theorem rationalDerivative_simplePoleCoeff_eq_zero
    {v : RatFunc k} {c : k} {R S : Polynomial k} (hS : S.eval 0 ≠ 0)
    (h : rationalDerivative v = pRF (C c) / RatFunc.X + pRF R / pRF S) :
    c = 0 := by
  obtain ⟨T, A, B, hB, hsupport, ht⟩ := rationalDerivative_zeroSimplePoleCoeff v
  let m := rootMultiplicity (0 : k) v.denom
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hshift : pRF (C c * X ^ m) / RatFunc.X ^ (m + 1) = pRF (C c) / RatFunc.X := by
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [pow_succ]
    field_simp [hX]
  have hnB : B ≠ 0 := by intro hz; exact hB (by simp [hz])
  have hnS : S ≠ 0 := by intro hz; exact hS (by simp [hz])
  have hrem : pRF (R * B - A * S) / pRF (S * B) = pRF R / pRF S - pRF A / pRF B := by
    simp only [map_sub, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hnB, RatFunc.algebraMap_ne_zero hnS]
  have hr : pRF (T - C c * X ^ m) / RatFunc.X ^ (m + 1) =
      pRF (R * B - A * S) / pRF (S * B) := by
    rw [map_sub, sub_div, hshift, hrem, sub_eq_sub_iff_add_eq_add]
    exact (ht.symm.trans h).trans (add_comm _ _)
  have hreg : (S * B).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hS hB
  have hz := coeffOfRegular m hreg hr
  have hmono : (C c * X ^ m).coeff m = c := by
    simpa only [zero_add, coeff_C_zero] using coeff_mul_X_pow (C c) m 0
  rwa [coeff_sub, hsupport m le_rfl, hmono, zero_sub, neg_eq_zero] at hz

end C179Analytic
