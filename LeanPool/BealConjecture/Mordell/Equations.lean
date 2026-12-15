/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Mordell.Cubic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.RingTheory.Coprime.Basic

/-!
Problem and intermediate target for a finite exclusion of Mordell equations.
-/


@[expose] public section

namespace OAI.NumberTheory.Beal.Mordell

/-- The problem predicate in the Mordell finite exclusion. -/
def Problem : Prop :=
  ∀ {x y z : ℤ} {m : ℕ}, 2 ≤ |z| → 5 ≤ m →
    |z| ^ (2 * m + 1) ≤ 2 ^ 167 → x ≤ 2 ^ 64 →
    IsCoprime x z → y ^ 2 = x ^ 3 + z ^ (2 * m + 1) → False

/-- The normal data for the Mordell finite exclusion, with `ga`, `shortH`, `shortF` among its
  fields. -/
structure Cubic.Normal (f : Cubic ℤ) : Prop where
  ga : 0 ≤ f.g
  shortH : 3 * f.A ^ 2 ≤ 4 * |f.disc|
  shortF : 27 * f.a ^ 4 ≤ 256 * |f.disc|
  shear : (0 ≤ f.b ∧ f.b < f.a) ∨
    (f.a = 0 ∧ 0 ≤ f.c ∧ f.c < 2 * f.b)

/-- The case data for the Mordell finite exclusion, with `valid`, `normal`, `two` among its
  fields. -/
structure Case (f : Cubic ℤ) (m : ℕ) (t : ℤ × ℤ) : Prop where
  valid : f.Valid
  normal : f.Normal
  two : 2 ≤ |f.disc|
  five : 5 ≤ m
  small : |f.disc| ^ (2 * m + 1) ≤ 2 ^ 167
  prim : IsCoprime t.1 t.2
  value : f.F t = |f.disc| ^ m
  upper : f.H t ≤ 2 ^ 64
  cop : IsCoprime (f.H t) f.disc

/-- The exclusion condition, expressed by `∀ {f m t}, ¬Case f m t`. -/
def Exclusion : Prop := ∀ {f m t}, ¬Case f m t

end OAI.NumberTheory.Beal.Mordell
