/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.ChainSelect

/-!
Shared facts about chains (Section 3, "Chains"), used by Lemmas 3.2, 4.2, 4.4 and 5.1,
and Lemma 4.1(c). The proofs are in `ChainBasics`, `ChainCover` and `ChainSelect`.
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Real

open scoped Classical in
/-- **Lemma 4.1(c).** `B_j` is the union of at most `6 j` chains and at most `2 j`
further points. -/
theorem outer_eq_chains (A : Finset ℂ) (j : ℕ) :
    ∃ (t : ℕ) (m : Fin t → ℕ) (x : Fin t → ℕ → ℂ) (E : Finset ℂ),
      t ≤ 6 * j ∧ #E ≤ 2 * j ∧ (∀ a, IsChain (m a) (x a)) ∧
      ∀ p, p ∈ outer A j ↔ p ∈ E ∨ ∃ a, ∃ i < m a, x a i = p :=
  ChainCover.outer_eq_chains A j

open scoped Classical in
/-- A subsequence of a chain is a chain. -/
theorem IsChain.subseq {m m' : ℕ} {x : ℕ → ℂ} (hx : IsChain m x) {φ : ℕ → ℕ}
    (hφ : ∀ i j, i < j → j < m' → φ i < φ j) (hφm : ∀ i < m', φ i < m) :
    IsChain m' fun i => x (φ i) :=
  ChainSelect.subseq hx hφ hφm

open scoped Classical in
/-- From any set `S` of points of `B_j` one can extract a chain with at least
`(#S - 2 j) / (6 j)` points, all in `S` (Lemma 4.1(c) and the pigeonhole principle). -/
theorem exists_chain_subset_outer (A : Finset ℂ) (j : ℕ) (S : Finset ℂ) (hS : S ⊆ outer A j) :
    ∃ (m : ℕ) (x : ℕ → ℂ), IsChain m x ∧ (∀ i < m, x i ∈ S) ∧ #S ≤ 6 * j * m + 2 * j :=
  ChainSelect.exists_chain_subset_outer A j S hS

end RareDistances
