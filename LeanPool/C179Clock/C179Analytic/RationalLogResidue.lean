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

/-! # Rational Log Residue

Support for the physical clock synchronization theorem. -/

@[expose] public section

namespace C179Analytic
open Polynomial

variable {k : Type*} [Field k]

local notation "pRF" => algebraMap (Polynomial k) (RatFunc k)

/-- The logarithmic derivative of a rational function, using its canonical
reduced numerator and denominator and their polynomial formal derivatives. -/
noncomputable def rationalLogDerivative (u : RatFunc k) : RatFunc k :=
  pRF (derivative u.num) / pRF u.num - pRF (derivative u.denom) / pRF u.denom

private theorem regularPoleCoeff {L : RatFunc k} {c : k} {A B : Polynomial k}
    (hB : B.eval 0 ≠ 0)
    (h : L = pRF (C c) / RatFunc.X + pRF A / pRF B) :
    RatFunc.eval (RingHom.id k) 0 (RatFunc.X * L) = c := by
  have hB₀ : B ≠ 0 := by
    intro hb
    exact hB (by simp [hb])
  have hf : (RatFunc.X : RatFunc k) * L =
      pRF (C c * B + X * A) / pRF B := by
    rw [h, map_add, map_mul, map_mul, RatFunc.algebraMap_X]
    have hBf := RatFunc.algebraMap_ne_zero hB₀
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    field_simp [hBf, hX]
  have hd : ((RatFunc.X : RatFunc k) * L).denom.eval 0 ≠ 0 := by
    obtain ⟨Q, hQ⟩ := (RatFunc.denom_dvd hB₀).mpr ⟨_, hf⟩
    intro hz
    exact hB (by rw [hQ, eval_mul, hz, zero_mul])
  have he := congrArg (Polynomial.eval (0 : k))
    ((RatFunc.num_mul_eq_mul_denom_iff hB₀).mpr hf)
  simp only [eval_mul, eval_add, eval_C, eval_X, zero_mul, add_zero] at he
  rw [RatFunc.eval, eval₂_id, eval₂_id, div_eq_iff hd]
  exact (mul_left_inj' hB).mp (by simpa only [mul_assoc, mul_comm, mul_left_comm] using he)

private theorem polynomialLogNormalForm {p a : Polynomial k} (n : ℕ)
    (ha : a ≠ 0) (hp : p = X ^ n * a) :
    pRF (derivative p) / pRF p =
      pRF (C (n : k)) / RatFunc.X + pRF (derivative a) / pRF a := by
  subst p
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul, derivative_X_pow_succ]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, Nat.cast_succ]
    have hA := RatFunc.algebraMap_ne_zero ha
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    rw [pow_succ]
    field_simp [hA, hX]

/-- A nonzero rational function's logarithmic derivative has a unique
simple-pole coefficient at zero, namely the reduced-numerator root
multiplicity minus the reduced-denominator root multiplicity. The remainder
is a genuine rational fraction with denominator nonzero at zero. -/
theorem rationalLogDerivative_simplePoleCoeff {u : RatFunc k} (hu : u ≠ 0) :
    let m : ℤ := (rootMultiplicity 0 u.num : ℤ) - (rootMultiplicity 0 u.denom : ℤ)
    (∃ A B : Polynomial k, B.eval 0 ≠ 0 ∧
      rationalLogDerivative u = pRF (C (m : k)) / RatFunc.X + pRF A / pRF B) ∧
    ∀ c : k, (∃ A B : Polynomial k, B.eval 0 ≠ 0 ∧
      rationalLogDerivative u = pRF (C c) / RatFunc.X + pRF A / pRF B) → c = (m : k) := by
  classical
  dsimp only
  obtain ⟨a, ha, hna⟩ := u.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (RatFunc.num_ne_zero hu) 0
  obtain ⟨b, hb, hnb⟩ := u.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (RatFunc.denom_ne_zero u) 0
  have ha₀ : a.eval 0 ≠ 0 := by
    intro h
    exact hna (dvd_iff_isRoot.mpr h)
  have hb₀ : b.eval 0 ≠ 0 := by
    intro h
    exact hnb (dvd_iff_isRoot.mpr h)
  have ha' : a ≠ 0 := by intro h; exact ha₀ (by simp [h])
  have hb' : b ≠ 0 := by intro h; exact hb₀ (by simp [h])
  have hreg : (a * b).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero ha₀ hb₀
  have hmain :
      rationalLogDerivative u =
      pRF (C (Int.cast ((rootMultiplicity 0 u.num : ℤ) -
        (rootMultiplicity 0 u.denom : ℤ)) : k)) / RatFunc.X +
      pRF (derivative a * b - derivative b * a) / pRF (a * b) := by
    have hnum := polynomialLogNormalForm (p := u.num) _ ha'
      (by simpa only [map_zero, sub_zero] using ha)
    have hden := polynomialLogNormalForm (p := u.denom) _ hb'
      (by simpa only [map_zero, sub_zero] using hb)
    rw [rationalLogDerivative, hnum, hden]
    simp only [Int.cast_sub, Int.cast_natCast, map_sub, map_mul]
    have hA := RatFunc.algebraMap_ne_zero ha'
    have hB := RatFunc.algebraMap_ne_zero hb'
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    field_simp [hA, hB, hX]
    ring
  refine ⟨⟨_, _, hreg, hmain⟩, ?_⟩
  rintro c ⟨A, B, hB, hc⟩
  exact (regularPoleCoeff hB hc).symm.trans (regularPoleCoeff hreg hmain)

end C179Analytic
