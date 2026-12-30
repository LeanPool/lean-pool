/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Outer.Band
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # The character mod three and weight one eigenforms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

/-- The prime three. -/
abbrev triPrime : Primes := ⟨3, by decide⟩

lemma signs (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by revert x; decide

/-- The complex-valued sign on `ZMod 3`, taking `0, 1, 2` to `0, 1, -1`. -/
def three (x : ZMod 3) : ℂ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private lemma neg : three (-1) = -1 := by
    rw [three, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- The nontrivial Dirichlet character modulo three. -/
def tri : DirichletCharacter ℂ 3 where
  toFun := three
  map_one' := by simp [three]
  map_mul' := by
    intro x y
    have z : three 0 = 0 := by simp [three]
    have o : three 1 = 1 := by simp [three]
    rcases signs x with rfl | rfl | rfl <;>
      rcases signs y with rfl | rfl | rfl <;> simp [z,o,neg]
  map_nonunit' := by
    intro x h
    have : x = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h)
    simp [this,three]

@[simp] lemma tri_neg_one : tri (-1) = -1 := neg

lemma tri_sq {x : ZMod 3} (hx : x ≠ 0) : tri x ^ 2 = 1 := by
  rcases (signs x).resolve_left hx with rfl|rfl <;> simp

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

/-- Hecke recursion conditions for a normalized sequence `a` with eigenvalues `t` at primes in `S`
and vanishing at other primes. -/
structure Depleted (t : Primes → ℂ) (S : Set Primes) (a : ℕ → ℂ) : Prop where
  one : a 1 = 1
  good (q : Primes) : q ∈ S → ∀ n : ℕ, 0 < n →
    a (q.val * n) + (if q.val ∣ n then tri q * a (n / q.val) else 0) = t q * a n
  bad (q : Primes) : q ∉ S → ∀ n : ℕ, 0 < n → a (q.val * n) = 0

/-- Existence of a weight one cusp form with character `tri` whose coefficients are `Depleted` for
`t` and `S`. -/
def GoodOne (t : Primes → ℂ) (S : Set Primes) : Prop :=
  ∃ (M : ℕ) (f : CuspForm (Gamma1 M) 1), 0 < M ∧ 3 ∣ M ∧
    (∀ γ ∈ Gamma0 M, ⇑f ∣[(1 : ℤ)] γ = tri (γ 1 1) • ⇑f) ∧
    Depleted t S (fun n => (qExpansion 1 f).coeff n)

end OAI.NumberTheory.RankCircuits.LT.Outer
