/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GreedyWires

/-! # Strictly improving bounded-word center search with native tie behavior -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Cached incumbent is compared bit-by-bit to the next fully evaluated
challenger; equal scores retain the earlier center. -/
def minW {A : Type*} (wire : ℕ) (f : A → List Bool × ℕ) : A → List Bool → List A → A × ℕ
  | a, _, [] => (a, 0)
  | a, prior, x :: xs =>
    let y := f x
    let q := leWire prior y.1
    let next := if q.1 then minW wire f a prior xs else minW wire f x y.1 xs
    (next.1, y.2 + q.2 + wire + 1 + next.2)

theorem minW_spec {A : Type*} (wire W B : ℕ) (f : A → List Bool × ℕ) (g : A → ℕ)
    (spec : ∀ a, value (f a).1 = g a ∧ (f a).1.length = W ∧ (f a).2 ≤ B) (a : A)
    (prior : List Bool) (len : prior.length = W) (xs : List A) :
    (minW wire f a prior xs).1 = natMin g a (value prior) xs ∧
      (minW wire f a prior xs).2 ≤ xs.length * (B + 6 * W + wire + 1) :=
  by
  induction xs generalizing a prior with
  | nil => simp [minW, natMin]
  | cons x xs ih =>
    have s := spec x; have z := leWire_spec prior (f x).1
    have c := (spec x).2.2
    have cmp : (leWire prior (f x).1).2 = 6 * W := by rw [z.2, len, s.2.1, max_self]
    by_cases better : value prior ≤ g x
    · have h := ih a prior len
      simp [minW, natMin, z.1, s.1, better, cmp, Nat.add_mul, h.1]; omega
    · have h := ih x (f x).1 s.2.1
      simp [minW, natMin, z.1, s.1, better, cmp, Nat.add_mul, h.1]; omega
end C200.Coding.InnerBits
