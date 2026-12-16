/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Switch.BoundedHeightField

/-! # Asymptotic Bounds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
variable (s : Stage)

/-- Chosen representatives. -/
def ev (x : s.K) : ∀ i, s.F i :=
  (s.inc x).rep

variable {s} {I : Type}

/-- Admissible test sets. They eventually include the places over any
fixed prime, as well as the poles of the tuple. This is convenient for
transferring exact valuative inequalities applied outside these sets. -/
structure Admissible (x : I → s.K) (S : ∀ i, Finset (Place (s.F i))) : Prop where
  exhaust (p : Option Nat.Primes) : ∀ᶠ i in s.u, ∀ v, v.base = p → v ∈ S i
  poles : ∀ᶠ i in s.u, ∀ v : Place (s.F i), v ∉ S i → ∀ k, v.abv (s.ev (x k) i) ≤ 1
  small : ∃ C : ℝ, ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * ArithmeticJacobian.step v) ≤ C * s.H i

/-- Asymptotic version of (JT) for a finite set of expressions. Instead
of taking maximum, allow any choice of expression at each place. -/
def Good (x : I → s.K) (J : Finset s.K) : Prop :=
  ∀ (S : ∀ i, Finset (Place (s.F i))), Admissible x S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.u, ∀ j : Place (s.F i) → s.K,
    (∀ v, j v ∈ J) →
      (∑ v ∈ S i, v.weight * (Real.log (v.abv (s.ev (j v) i))
        - ArithmeticJacobian.step v)) ≤ ε * s.H i

/-- The Jacobian bound on the generated field in the separated case. -/
def SeparatedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, Separated x j) → Good x J

/-- The Jacobian bound for tuples in a field generated at the bounded scale. -/
def GeneratedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, ∃ l, Generated x j l) → Good x J

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
