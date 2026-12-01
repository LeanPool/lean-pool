/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/

-- This file was modified from troyjlee/graph-iso-lean for Lean Pool.

module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Finite.Perm
public import Mathlib.Tactic.Linarith

/-!
# The CFSG-free interfaces

Two results of Babai's analysis depend on the classification of finite simple groups (CFSG).
Following the decision recorded in `PLAN-10.md` and `PLAN-12.md`, the formalization uses them
through explicit hypotheses in their weak, CFSG-free form, to be discharged later.

* `AltQuotientIso K` abstracts the sufficient threshold in Helfgott's Lemma 4.1 and Babai's
  Lemma 8.2.4. It asks for injectivity of an epimorphism from a primitive permutation group
  of degree `n` onto `Alt(k)` whenever `k ≥ K n`. Babai's bound via Schreier's hypothesis gives
  the sufficient integer threshold `max 9 (⌊log₂ n⌋ + 3)`. Pyber's published CFSG-free statement
  assumes `k > (log₂ n)⁵` and sufficiently large `k`. For positive degree, the threshold
  `max C ((⌊log₂ n⌋ + 1)⁵)` with sufficiently large absolute `C` is an integer reformulation
  sufficient for those hypotheses. The Lean proof `GraphIso.Pyber.altQuotientIso_pyber` uses
  the explicit threshold `192 * (Nat.log 2 n + 1)^5`.
  [Helfgott, Lemma 4.1](https://arxiv.org/pdf/1710.04574v1#page=19).
  [Pyber, Lemma 12](https://arxiv.org/pdf/1605.08266v2#page=7).
* `TransitivityBound T` abstracts the transitivity bound. A `t`-transitive permutation group
  of degree `k ≥ t` not containing `Alt(k)` must have `t ≤ T k`. In the doubly transitive
  case, Wielandt gives a strict bound of `3 ln k` on the degree of transitivity. This implies
  the sufficient integer bound `3 (⌊log₂ k⌋ + 1)`, which also covers transitivity at most one.
  The Lean proof `GraphIso.Wielandt.transitivityBound_quad` supplies the quadratic bound
  `256 * (Nat.log 2 k + 1)^2`. [Babai, Theorem 13.1.1](https://arxiv.org/pdf/1512.03547v2#page=81).

Both interfaces are satisfiable (`altQuotientIso_succ`, `transitivityBound_id`), with thresholds
useless for quasipolynomial time; this certifies that neither hypothesis is contradictory.
-/

@[expose] public section

namespace GraphIso.AltQuot

open Equiv MulAction

/-- The alternating quotient criterion from Helfgott's Lemma 4.1 with an abstract threshold.
Every epimorphism from a primitive permutation group of degree `n` onto `Alt(k)` is injective
when `k ≥ K n`. -/
def AltQuotientIso (K : ℕ → ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)), IsPreprimitive G Ω →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (φ : G →* alternatingGroup Λ),
      Function.Surjective φ → K (Fintype.card Ω) ≤ Fintype.card Λ → Function.Injective φ

/-- An interface for transitivity bounds motivated by Wielandt's theorem. A `t`-transitive
permutation group of degree `k ≥ t` not containing `Alt(k)` has `t ≤ T k`. -/
def TransitivityBound (T : ℕ → ℕ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (G : Subgroup (Perm Λ)) (t : ℕ),
    t ≤ Fintype.card Λ → IsMultiplyPretransitive G Λ t → ¬ alternatingGroup Λ ≤ G →
      t ≤ T (Fintype.card Λ)

/-- **`AltQuotientIso` is satisfiable**: for `k ≥ n + 1` there is no epimorphism from a group of
permutations of `n ≥ 2` points onto `Alt(k)` (`n! < (n + 1)!/2`), and for `n ≤ 1` the group is
trivial. -/
theorem altQuotientIso_succ : AltQuotientIso (· + 1) := by
  intro Ω _ _ G _ Λ _ _ φ hφ hk
  set n := Fintype.card Ω with hn
  set k := Fintype.card Λ with hkdef
  by_cases hn1 : n ≤ 1
  · -- `Perm Ω` is trivial
    have hsub : Subsingleton (Perm Ω) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_perm]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn1 with h0 | h1
      · rw [← hn, h0, Nat.factorial_zero]
      · rw [← hn, h1, Nat.factorial_one]
    have : Subsingleton G := ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Perm Ω) b)⟩
    exact Function.injective_of_subsingleton _
  · -- `|Alt(Λ)| = k!/2 > n! ≥ |G|`
    exfalso
    have hk' : n + 1 ≤ k := hk
    have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have h1 := Nat.card_le_card_of_surjective φ hφ
    have h2 : Nat.card G ≤ Nat.card (Perm Ω) :=
      Nat.card_le_card_of_injective G.subtype G.subtype_injective
    have hA : Nat.card (alternatingGroup Λ) = k.factorial / 2 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]
    have hP : Nat.card (Perm Ω) = n.factorial := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card]
    have hle : k.factorial / 2 ≤ n.factorial := by
      rw [← hA, ← hP]
      exact h1.trans h2
    have hfac : (n + 1).factorial ≤ k.factorial := Nat.factorial_le hk'
    have hsucc : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hev : 2 ∣ k.factorial := Nat.dvd_factorial two_pos (by omega)
    have h2k : 2 * (k.factorial / 2) = k.factorial := Nat.mul_div_cancel' hev
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    nlinarith

/-- **`TransitivityBound` is satisfiable** (`t ≤ k` is assumed). -/
theorem transitivityBound_id : TransitivityBound id := by
  intro Λ _ _ G t ht _ _
  exact ht

end GraphIso.AltQuot
