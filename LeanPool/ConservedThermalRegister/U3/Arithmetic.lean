/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # U3 Arithmetic -/

@[expose] public section

namespace U3

/-- The recurrence for the site weights, with initial values 0 and 1 and step `F (n + 1) - 4 * F
n`. -/
def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => F (n + 1) - 4 * F n

theorem F_odd (n : ℕ) : F (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [F]; omega

/-- Shifting both indices multiplies the antisymmetric determinant by four. -/
theorem cross (i s : ℕ) :
    F i * F (i + s + 1) - F (i + 1) * F (i + s) = (4 : ℤ) ^ i * (-F s) := by
  induction i with
  | zero => simp [F]
  | succ i ih =>
    rw [show i + 1 + s + 1 = (i + s) + 2 by omega, show i + 1 + s = (i + s) + 1 by omega,
        show F (i + 2) = F (i + 1) - 4 * F i by
          rfl, show F (i + s + 2) = F (i + s + 1) - 4 * F (i + s) by rfl, pow_succ]
    linear_combination 4 * ih

/-- Interpret a Boolean as the integer 0 or 1 for a site input. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- The charge group of a register with `d` active sites, with modulus `2 ^ d`. -/
abbrev G (d : ℕ) := ZMod (2 ^ d)
/-- The integer charge before reduction, formed by doubling the prefix charge and adding the
weighted last site. -/
def raw : (d : ℕ) → (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | d + 1, x => 2 * raw d (fun i => x i.castSucc) + F (d + 1) * x (Fin.last d)

/-- Reduce the integer charge modulo `2 ^ d`. -/
def Q {d : ℕ} (x : Fin d → ℤ) : G d := (raw d x : ℤ)
/-- The charge address of a Boolean word, using integer site values 0 and 1. -/
def addr {d : ℕ} (b : Fin d → Bool) : G d := Q (fun i => bit (b i))

theorem raw_add (d : ℕ) (x y : Fin d → ℤ) :
    raw d (x + y) = raw d x + raw d y := by
  induction d with
  | zero => simp [raw]
  | succ d ih =>
    change 2 * raw d ((fun i => x i.castSucc) + fun i => y i.castSucc) + _ = _
    rw [ih]; simp [raw, Pi.add_apply]; ring

theorem Q_add {d : ℕ} (x y : Fin d → ℤ) : Q (x + y) = Q x + Q y := by
  simp [Q, raw_add]

end U3
