/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-! # List colorings, list packings, and their numerical invariants -/

@[expose] public section

namespace CambieBatenburgDaviesKang230301246

/-- A proper `L`-coloring of `G` (Section 1, PDF p. 1): `c v ∈ L v` for every vertex `v`, and
`c u ≠ c v` whenever `G.Adj u v`. -/
def IsProperListColoring {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

/-- `G` is `k`-choosable (Section 1, PDF p. 1) if every `k`-list-assignment `L` admits a proper
`L`-coloring. -/
def IsChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ c : V → ℕ, IsProperListColoring G L c

/-- An `L`-packing of size `k` (Section 1, PDF p. 1): `k` proper `L`-colorings `p 0, …, p (k - 1)`
that are pairwise disjoint (`p i v ≠ p j v` for `i ≠ j` and all `v`). -/
def IsListPacking {V : Type*} {k : ℕ} (G : SimpleGraph V) (L : V → Finset ℕ)
    (p : Fin k → V → ℕ) : Prop :=
  (∀ i, IsProperListColoring G L (p i)) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ v, p i v ≠ p j v

/-- `G` is `k`-list-packable (Section 1, PDF p. 1) if every `k`-list-assignment `L` admits an
`L`-packing of size `k`. -/
def IsListPackable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ p : Fin k → V → ℕ, IsListPacking G L p

/-- The list chromatic number `χ_ℓ(G)` (Section 1, PDF p. 1): the least positive integer `k ≥ 1`
such that `G` is `k`-choosable. -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsChoosable G k}

/-- The list packing number `χ^⋆_ℓ(G)` (Section 1, PDF p. 1): the least positive integer `k ≥ 1`
such that `G` is `k`-list-packable. -/
noncomputable def listPackingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsListPackable G k}

/-- The 4-cycle `C_4` on `Fin 4` (Section 2 & Proposition 10, PDF pp. 2, 6, 16). -/
def cycle4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ (u.val + 1) % 4 = v.val

/-- The `m × m` Rook's graph `K_m □ K_m` on `Fin m × Fin m` (Section 6.1, PDF p. 18). -/
def rookGraph (m : ℕ) : SimpleGraph (Fin m × Fin m) :=
  SimpleGraph.fromRel fun p q ↦ p.1 = q.1 ∨ p.2 = q.2

/-- Problem 24 of Cambie, Cames van Batenburg, Davies, and Kang (*Combin. Probab. Comput.* 33(6)
(2024), 807–828; `arXiv:2303.01246v1`, Section 6, PDF p. 17) / Problem 2.1 of `arXiv:2411.10046`:
whether there exists a finite non-empty simple graph `G` with `χ^⋆_ℓ(G) > χ_ℓ(G) + 1`. -/
def ExistsListPackingGapTwo : Prop :=
  ∃ (n : ℕ), 1 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)),
    listChromaticNumber G + 1 < listPackingNumber G

end CambieBatenburgDaviesKang230301246
