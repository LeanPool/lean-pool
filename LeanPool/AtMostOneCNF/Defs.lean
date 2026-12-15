/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

/-! # CNF encodings of AtMostOne -/

@[expose] public section

namespace KPS2603

/-- Propositional variables (`arXiv:2603.28954v2`, Section 2): the input variables `x_1, …, x_n` are
`Sum.inl i` with `i : Fin n`, and the auxiliary variables `y_1, …, y_m` are `Sum.inr j` with
`j : Fin m`. -/
abbrev Var (n m : ℕ) : Type := Fin n ⊕ Fin m

/-- A literal is a variable with a polarity: `(v, true)` is the positive literal `v` and
`(v, false)` is the negative literal `¬v`. -/
abbrev Lit (n m : ℕ) : Type := Var n m × Bool

/-- A clause is a finite set of literals, read as their disjunction. -/
abbrev Clause (n m : ℕ) : Type := Finset (Lit n m)

/-- A CNF formula is a finite set of clauses, read as their conjunction (Section 2, PDF p. 3:
*"A CNF formula is a set of clauses, each of which is a set of literals, and the size of such a
formula is the number of clauses it contains"*). The size of `φ` is `φ.card`. -/
abbrev Formula (n m : ℕ) : Type := Finset (Clause n m)

/-- The total assignment `a` satisfies the CNF formula `φ`: every clause of `φ` contains a literal
`(v, b)` that `a` makes true, i.e. `a v = b`. -/
def Satisfies {n m : ℕ} (a : Var n m → Bool) (φ : Formula n m) : Prop :=
  ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

/-- The boolean function `AtMostOne(x_1, …, x_n)` (Section 1, PDF p. 1: it *"asserts that at most
one boolean variable `x_i` is true"*): the number of inputs that are true under the input
assignment `τ` is at most one. -/
def AtMostOne {n : ℕ} (τ : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin n => τ i = true).card ≤ 1

/-- CNF encoding (Section 2, Definition 1 "CNF Encoding", PDF p. 4, specialised to
`f = AtMostOne`): the formula `φ` over the inputs `x_1, …, x_n` and the auxiliary variables
`y_1, …, y_m` encodes `AtMostOne` if, for every assignment `τ` of the inputs, `AtMostOne(τ)` holds
if and only if the restricted formula `φ|τ` is satisfiable, i.e. some assignment `σ` of the
auxiliary variables makes `τ ⊔ σ` satisfy `φ`. -/
def EncodesAMO {n m : ℕ} (φ : Formula n m) : Prop :=
  ∀ τ : Fin n → Bool, AtMostOne τ ↔ ∃ σ : Fin m → Bool, Satisfies (Sum.elim τ σ) φ

/-- `φ` is a 2-CNF formula: every clause has at most two literals (the convention of
`arXiv:1704.08934v3`, Section 2.2: *"A CNF formula, each clause of which contains at most `k`
literals, is said to be a `k`-CNF formula"*). -/
def IsTwoCNF {n m : ℕ} (φ : Formula n m) : Prop :=
  ∀ C ∈ φ, C.card ≤ 2

end KPS2603

end
