/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Factorials and binomial coefficients

General facts that the library uses and Mathlib lacks.

* `Nat.factorial_two_mul`: `(2t)! = 2^t t! (2t - 1)!!`, hence
  `C(2t, t) t! = 2^t (2t - 1)!!` (`Nat.choose_two_mul_mul_factorial`) and
  `C(2t + 1, t) (t + 1)! = 2^t (2t + 1)!!` (`Nat.choose_two_mul_add_one_mul_factorial`).
* `Nat.doubleFactorial_two_mul_sub_one_le`: `(2k - 1)!! ≤ (2t - 1)!! (2k - 1)^{k - t}` for
  `t ≤ k`.
* `Nat.choose_mul_factorial_le`: `C(n, t) t! ≤ n^t`.
-/

@[expose] public section

namespace Nat

/-- `(2t)! = 2^t t! (2t - 1)!!`. -/
theorem factorial_two_mul (t : ℕ) : (2 * t)! = 2 ^ t * t ! * (2 * t - 1)‼ := by
  rcases t with _ | t
  · rfl
  · have h := factorial_eq_mul_doubleFactorial (2 * t + 1)
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, doubleFactorial_two_mul] at h
    rw [h, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]

/-- `C(2t, t) t! = 2^t (2t - 1)!!`. -/
theorem choose_two_mul_mul_factorial (t : ℕ) : (2 * t).choose t * t ! = 2 ^ t * (2 * t - 1)‼ := by
  have h := choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
  rw [show 2 * t - t = t by omega, factorial_two_mul] at h
  exact eq_of_mul_eq_mul_right (factorial_pos t) (by linarith)

/-- `C(2t + 1, t) (t + 1)! = 2^t (2t + 1)!!`. -/
theorem choose_two_mul_add_one_mul_factorial (t : ℕ) :
    (2 * t + 1).choose t * (t + 1)! = 2 ^ t * (2 * t + 1)‼ := by
  have h := choose_mul_factorial_mul_factorial (show t ≤ 2 * t + 1 by omega)
  rw [show 2 * t + 1 - t = t + 1 by omega, factorial_eq_mul_doubleFactorial (2 * t),
    doubleFactorial_two_mul] at h
  exact eq_of_mul_eq_mul_right (factorial_pos t) (by linarith)

/-- `(2k - 1)!! ≤ (2t - 1)!! (2k - 1)^{k - t}` for `t ≤ k`. -/
theorem doubleFactorial_two_mul_sub_one_le {t k : ℕ} (htk : t ≤ k) :
    (2 * k - 1)‼ ≤ (2 * t - 1)‼ * (2 * k - 1) ^ (k - t) := by
  induction k, htk using le_induction with
  | base => simp
  | succ k htk ih =>
    have e : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      rcases k with _ | k
      · rfl
      · rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega, doubleFactorial_add_two,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        ring
    rw [e, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - t = k - t + 1 by omega,
      pow_succ]
    calc (2 * k + 1) * (2 * k - 1)‼ ≤ (2 * k + 1) * ((2 * t - 1)‼ * (2 * k - 1) ^ (k - t)) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (2 * k + 1) * ((2 * t - 1)‼ * (2 * k + 1) ^ (k - t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = (2 * t - 1)‼ * ((2 * k + 1) ^ (k - t) * (2 * k + 1)) := by ring

/-- `C(n, t) t! ≤ n^t`. -/
theorem choose_mul_factorial_le (n t : ℕ) : n.choose t * t ! ≤ n ^ t := by
  rw [mul_comm, ← descFactorial_eq_factorial_mul_choose]
  exact descFactorial_le_pow n t

end Nat
