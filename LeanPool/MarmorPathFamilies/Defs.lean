/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Data.Finset.Card

/-!
# Marmor Question 5.1 — Shared Definitions

Mathematical specification for **Question 5.1** of:

> Avichai Marmor, *Tight Lower Bound for Pattern Avoidance and Symmetric Functions*,
> Israel Journal of Mathematics 270 (2025), 337–356 (`arXiv:2210.11858`, Section 5.1).

## Mathematical Model and Notation Dictionary

- Ground set `[n] = {1, …, n}` is modeled as `Fin n` (0-indexed `{0, …, n - 1}`).
- An ordered family `F = (A_1, …, A_m)` of subsets of `[n]` is modeled as
  `A : Fin m → Finset (Fin n)`. Shifting indices by `1` preserves `|i - j|`.
- `PathIntersecting A l₁ l₂`: Definition 1.5(3) (`(ℓ₁, ℓ₂)`-intersecting), stating that
  for all `i ≠ j`, `|A_i ∩ A_j| = ℓ₁` when `|i - j| = 1` and `|A_i ∩ A_j| = ℓ₂` when
  `|i - j| ≥ 2`.
- `IsExtremalFamily n k l₁ l₂ A`: an extremal family achieving equality `m = n` in
  Theorem 1.7 — `n` distinct `k`-subsets of `[n]` forming an `(ℓ₁, ℓ₂)`-intersecting
  family (Section 5.1).
- `ExceptionalFamilyExists`: the existence proposition of Question 5.1 — an extremal
  `k`-uniform `(ℓ₁, ℓ₂)`-intersecting family on `[n]` with `ℓ₁ ≠ ℓ₂` and `n ≠ 5`.
  The condition `3 ≤ n` excludes `n ≤ 2`, where no pair of indices satisfies `|i - j| ≥ 2`
  so `ℓ₂` would be unconstrained and `ℓ₁ ≠ ℓ₂` would hold vacuously.
-/

@[expose] public section

namespace MarmorQ51

/-- A family `A = (A_0, …, A_{m-1})` of subsets of `Fin n` is `(l₁, l₂)`-intersecting
(Marmor, `arXiv:2210.11858`, Definition 1.5(3)) if for all distinct indices `i ≠ j`,
`|A_i ∩ A_j| = l₁` whenever `|i - j| = 1` and `|A_i ∩ A_j| = l₂` whenever `|i - j| ≥ 2`. -/
def PathIntersecting {m n : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (A i ∩ A j).card = if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then l₁ else l₂

/-- An ordered family `A : Fin n → Finset (Fin n)` is an extremal `k`-uniform
`(l₁, l₂)`-intersecting family (achieving equality `m = n` in Marmor, `arXiv:2210.11858`,
Theorem 1.7 and Section 5.1) if the `n` sets are pairwise distinct, each has cardinality `k`,
and `A` is `(l₁, l₂)`-intersecting. -/
def IsExtremalFamily (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)) : Prop :=
  Function.Injective A ∧
  (∀ i : Fin n, (A i).card = k) ∧
  PathIntersecting A l₁ l₂

/-- The existence statement of Marmor (`arXiv:2210.11858`, Section 5.1, Question 5.1):
there exists an extremal `k`-uniform `(l₁, l₂)`-intersecting family of `n` distinct
subsets of `[n]` with `l₁ ≠ l₂` and `n ≠ 5`, where `3 ≤ n` ensures that both
`|i - j| = 1` and `|i - j| ≥ 2` index pairs exist. -/
def ExceptionalFamilyExists : Prop :=
  ∃ (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)),
    3 ≤ n ∧ n ≠ 5 ∧ l₁ ≠ l₂ ∧ IsExtremalFamily n k l₁ l₂ A

end MarmorQ51
