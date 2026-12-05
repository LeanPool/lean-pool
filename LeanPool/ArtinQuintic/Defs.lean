/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
The definitions HasNontrivialZero and nu are adapted from
FormalConjectures/GreensOpenProblems/98.lean.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.

-/

module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Verbatim Definitions for Ben Green's Open Problem #98

The two definitions are those used in `FormalConjectures/GreensOpenProblems/98.lean`.
-/

@[expose] public section

namespace Green98

/--
`HasNontrivialZero d n` says that every homogeneous polynomial $F \in \mathbb{Z}[x_1, \dots, x_n]$
of degree `d` has a zero $x \in \mathbb{Z}^n \setminus \{0\}$.
-/
def HasNontrivialZero (d n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous d →
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ MvPolynomial.eval x F = 0

/--
`nu d` is the natural-number infimum of thresholds $\nu$ such that
`HasNontrivialZero d n` holds for every $n > \nu$. It is the least element of the
threshold set when that set is nonempty, and is zero when the set is empty.
-/
noncomputable def nu (d : ℕ) : ℕ :=
  sInf {ν : ℕ | ∀ n : ℕ, ν < n → HasNontrivialZero d n}

/-- Any failure of `HasNontrivialZero 5 27` unconditionally refutes `nu 5 = 25` (without even
assuming Birch's theorem). -/
theorem nu_five_ne_25_of_not_hasNontrivialZero (h : ¬ HasNontrivialZero 5 27) :
    nu 5 ≠ 25 := by
  intro heq
  let S : Set ℕ := {ν : ℕ | ∀ n : ℕ, ν < n → HasNontrivialZero 5 n}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : nu 5 = 0 := by
      change sInf S = 0
      rw [hemp, Nat.sInf_empty]
    omega
  have hmem : nu 5 ∈ S := Nat.sInf_mem hne
  rw [heq] at hmem
  exact h (hmem 27 (by omega))

/-- Conditional on Birch's theorem (nonemptiness of the threshold set), `¬ HasNontrivialZero 5 27`
gives the explicit lower bound `27 ≤ nu 5`. -/
theorem nu_five_ge_27_of_not_hasNontrivialZero (h : ¬ HasNontrivialZero 5 27)
    (hbirch : ∃ ν : ℕ, ∀ n : ℕ, ν < n → HasNontrivialZero 5 n) :
    27 ≤ nu 5 := by
  have hne : {ν : ℕ | ∀ n : ℕ, ν < n → HasNontrivialZero 5 n}.Nonempty := hbirch
  have hmem : ∀ n : ℕ, nu 5 < n → HasNontrivialZero 5 n := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  exact h (hmem 27 hlt)

end Green98
