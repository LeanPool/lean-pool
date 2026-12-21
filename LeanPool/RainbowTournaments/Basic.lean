/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted Defs.lean to the project namespace and pinned imports.
module

public import Mathlib.Data.Fin.Basic

/-! # Rainbow connectivity of tournament families -/

@[expose] public section

namespace RainbowTournaments

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- A binary relation `T` on `V` is a tournament if it is irreflexive and between every pair of
distinct vertices `u ≠ v`, exactly one of `T u v` or `T v u` holds. -/
def IsTournament {V : Type} (T : V → V → Prop) : Prop :=
  (∀ v : V, ¬ T v v) ∧ ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- There exists a rainbow directed path from `x` to `y` in the `ι`-indexed digraph system `T`:
a sequence of `l + 1` pairwise distinct vertices from `x` to `y` and `l` pairwise distinct
colors `c : Fin l → ι` such that step `j` is an arc in `T (c j)`. -/
def HasRainbowPath {V ι : Type} (T : ι → V → V → Prop) (x y : V) : Prop :=
  ∃ (l : ℕ) (v : Fin (l + 1) → V) (c : Fin l → ι),
    Function.Injective v ∧
    Function.Injective c ∧
    v ⟨0, Nat.succ_pos l⟩ = x ∧
    v ⟨l, Nat.lt_succ_self l⟩ = y ∧
    ∀ j : Fin l,
      T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- A digraph/tournament collection `T` is strongly rainbow-connected if for every pair of
distinct vertices `x ≠ y`, there is a rainbow directed path from `x` to `y` in `T`. -/
def IsStronglyRainbowConnected {V ι : Type} (T : ι → V → V → Prop) : Prop :=
  ∀ x y : V, x ≠ y → HasRainbowPath T x y

/-- An `n`-tournament system `T : Fin n → Fin n → Fin n → Prop` on `Fin n` contains a
transversal (rainbow) directed Hamilton cycle if `3 ≤ n` and there exist a cyclic vertex
ordering bijection `v : Fin n → Fin n` and a color bijection `c : Fin n → Fin n` such that
every directed cycle edge `(v i, v (cyclicNext i))` belongs to `T (c i)`. -/
def HasRainbowHamiltonCycle {n : ℕ} (T : Fin n → Fin n → Fin n → Prop) : Prop :=
  3 ≤ n ∧
  ∃ (v c : Fin n → Fin n),
    Function.Bijective v ∧
    Function.Bijective c ∧
    ∀ i : Fin n, T (c i) (v i) (v (cyclicNext i))

/-- Conjecture of Chakraborti, Kim, Lee, and Seo (*Combinatorica* 44(6) (2024), 1381–1400;
`arXiv:2307.00912v2`, Section 5, p. 15): for every sufficiently large `n`, every strongly
rainbow-connected collection of `n` tournaments on `n` vertices contains a transversal
directed Hamilton cycle. -/
def StronglyRainbowConnectedConjecture : Prop :=
  ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    ∀ T : Fin n → Fin n → Fin n → Prop,
      (∀ i : Fin n, IsTournament (T i)) →
      IsStronglyRainbowConnected T →
      HasRainbowHamiltonCycle T

end RainbowTournaments

end
