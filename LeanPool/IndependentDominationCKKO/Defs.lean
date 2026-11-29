/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/
/- Modified by Lean Pool contributors for integration. -/
module

/- Declaration excerpts copyright 2025 The Formal Conjectures Authors.
   Licensed under the Apache License, Version 2.0. See LICENSE. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Lattice.Nat

/-!
# Independent domination

Defines independent dominating sets of a specified cardinality and their least size.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- Every vertex either belongs to the set or has a neighbor in it. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An independent dominating finset with exactly `n` vertices. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The minimum cardinality of an independent dominating set of a finite graph. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph
