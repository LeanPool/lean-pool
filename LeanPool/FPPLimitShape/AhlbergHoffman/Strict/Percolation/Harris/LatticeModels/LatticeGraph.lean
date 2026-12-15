/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/LatticeModels/LatticeGraph.lean, used under the Apache
License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Data.ZMod.Basic

/-!
# The hypercubic lattice `ℤ^d` as a simple graph

This file provides the shared lattice definitions for the lattice models of this library:

* `zdGraph d`, the nearest-neighbour graph on `ℤ^d`. **Design choice:** this *is* Mathlib's Hasse
  diagram `SimpleGraph.hasse (Fin d → ℤ)` of the product partial order: by `Pi.covBy_iff` and
  `Order.covBy_iff_add_one_eq` (ℤ is a `SuccAddOrder`), `x ⋖ y` in `Fin d → ℤ` iff `y = x + eᵢ` for
  some coordinate vector `eᵢ = Pi.single i 1`. This is proved here (`Site.covBy_iff`,
  `zdGraph_adj_iff`), and the `DecidableRel` instance rests on that proof.
* `Site.shift`, the translations of `ℤ^d`, which preserve adjacency (`zdGraph_adj_shift_iff`).

Conventions follow Friedli–Velenik, *Statistical Mechanics of Lattice Systems* (2017), Ch. 3, §3.1.

Mathlib declarations used rather than re-defined: `SimpleGraph.hasse`, `SimpleGraph.hasse_adj`,
`Pi.covBy_iff_exists_right_eq`, `Order.covBy_iff_add_one_eq`, `Equiv.addRight`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation.LatticeModels

open Finset

/-! ### Sites of `ℤ^d` -/

/-- A site of the hypercubic lattice `ℤ^d`, i.e. a function `Fin d → ℤ`. The norm `‖x‖` is the
sup norm inherited from Mathlib's Pi normed group structure.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

namespace Site

/-- Translation of `ℤ^d` by the vector `v`, `x ↦ x + v`, as a bijection (Mathlib's
`Equiv.addRight`). (Friedli–Velenik 2017, §3.1, translation invariance.) [cite:
FriedliVelenikSMLS2017, §3.1 (translation invariance)] -/
def shift {d : ℕ} (v : Site d) : Site d ≃ Site d := Equiv.addRight v

/-- `Site.shift v x = x + v`. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem shift_apply {d : ℕ} (v x : Site d) : shift v x = x + v := rfl

variable {d : ℕ}

/-- In the product order on `ℤ^d`, `y` covers `x` iff `y` is obtained from `x` by adding a unit
coordinate vector. This is `Pi.covBy_iff` combined with `Order.covBy_iff_add_one_eq` for `ℤ`.
(Folklore; cf. Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem covBy_iff {x y : Site d} : x ⋖ y ↔ ∃ i, y = x + Pi.single i 1 := by
  rw [Pi.covBy_iff_exists_right_eq]
  constructor
  · rintro ⟨i, a, h, rfl⟩
    rw [Order.covBy_iff_add_one_eq] at h
    subst h
    refine ⟨i, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · rintro ⟨i, rfl⟩
    refine ⟨i, x i + 1, Order.covBy_iff_add_one_eq.2 rfl, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]

end Site

/-! ### The nearest-neighbour graph on `ℤ^d` -/

variable {d : ℕ}

/-- The nearest-neighbour graph on `ℤ^d`: `x ∼ y` iff `x` and `y` differ by a unit coordinate
vector. Defined as Mathlib's Hasse diagram of the product partial order on `Fin d → ℤ`
(see `zdGraph_adj_iff` for the equivalence). (Friedli–Velenik 2017, §3.1.) [cite:
FriedliVelenikSMLS2017, §3.1] -/
noncomputable abbrev zdGraph (d : ℕ) : SimpleGraph (Site d) := SimpleGraph.hasse (Site d)

/-- Adjacency in `ℤ^d`: `x ∼ y` iff `y = x + eᵢ` or `x = y + eᵢ` for some coordinate `i`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem zdGraph_adj_iff (x y : Site d) :
    (zdGraph d).Adj x y ↔ ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := by
  rw [SimpleGraph.hasse_adj, Site.covBy_iff, Site.covBy_iff, ← exists_or]

/-- Adjacency in `ℤ^d` is decidable (via `zdGraph_adj_iff`). (Friedli–Velenik 2017, §3.1.) [cite:
FriedliVelenikSMLS2017, §3.1] -/
instance : DecidableRel (zdGraph d).Adj := fun x y =>
  decidable_of_iff _ (zdGraph_adj_iff x y).symm

/-- The nearest-neighbour graph is translation invariant. (Friedli–Velenik 2017, §3.1.)
Not a `simp` lemma: `zdGraph` is reducible, so `simp` unfolds adjacency via `SimpleGraph.hasse_adj`
first. [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem zdGraph_adj_shift_iff (v x y : Site d) :
    (zdGraph d).Adj (Site.shift v x) (Site.shift v y) ↔ (zdGraph d).Adj x y := by
  simp only [zdGraph_adj_iff, Site.shift_apply, add_right_comm _ v, add_left_inj]

/-! ### Finite-volume boundaries in a locally finite graph -/

section Boundary

variable {V : Type*} (G : SimpleGraph V)

variable {G}

end Boundary

end AhlbergHoffman.Strict.Percolation.LatticeModels
