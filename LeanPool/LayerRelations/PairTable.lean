/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerSolve

/-!
# Binary powers of finite relations

Boolean relation powering with explicit tables. The recursive call only handles a half
exponent. No list of all words is constructed.
-/

@[expose] public section

namespace NP13.Table
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A binary relation stored as a finite set of ordered pairs. -/
abbrev T (V : Type) := Finset (V × V)

/-- The identity relation, representing zero moves. -/
def unit (V : Type) [Fintype V] [DecidableEq V] : T V :=
  Finset.univ.filter fun p => p.1 = p.2

/-- Compose two relations by testing all intermediate vertices. -/
def mul (A B : T V) : T V :=
  Finset.univ.filter fun p => ∃ z, (p.1, z) ∈ A ∧ (z, p.2) ∈ B

/-- Every endpoint of an edge from x satisfies P. -/
def test (A : T V) (P : V → Prop) (x : V) : Prop :=
  ∀ y, (x, y) ∈ A → P y

theorem unit_ok (P : V → Prop) : test (unit V) P = P := by
  funext x
  simp [test, unit]

theorem mul_ok (A B : T V) (P : V → Prop) :
    test (mul A B) P = test A (test B P) := by
  funext x
  apply propext
  simp only [test, mul, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun t y xy z yz => t z ⟨y, xy, yz⟩,
    fun t z h => by obtain ⟨y, xy, yz⟩ := h; exact t y xy z yz⟩

/-- Compute the n-th relational power by halving the exponent. -/
def fast (A : T V) (n : ℕ) : T V :=
  if hz : n = 0 then unit V else
  let r := fast A (n / 2)
  let s := mul r r
  if n % 2 = 0 then s else mul A s
termination_by n
decreasing_by omega

theorem fast_ok (A : T V) (n : ℕ) (P : V → Prop) :
    test (fast A n) P = (test A)^[n] P := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    rw [fast]
    split
    · next z => rw [z, unit_ok, Function.iterate_zero_apply]
    next nz =>
      have r := ih (n / 2) (by omega)
      have sq : test (mul (fast A (n / 2)) (fast A (n / 2))) P =
          (test A)^[n / 2 + n / 2] P := by
        rw [mul_ok, r, r, Function.iterate_add_apply]
      dsimp only
      split
      · rw [sq, show n / 2 + n / 2 = n by omega]
      · rw [mul_ok, sq]
        exact (Function.iterate_succ_apply' (test A) (n / 2 + n / 2) P).symm.trans
          (congrArg (fun t => (test A)^[t] P) (show (n / 2 + n / 2).succ = n by omega))

end NP13.Table
