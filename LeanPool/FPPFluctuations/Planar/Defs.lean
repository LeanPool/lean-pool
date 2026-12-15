/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Disjoint

/-!
# Lattice vocabulary for the planar crossing lemma

Nearest-neighbour adjacency on `ℤ²`, lattice-connected sets, lattice boxes, and the proposition
`LatticeNoThreeArms`: three pairwise disjoint lattice-connected sets in a box, each adjacent to two
disjoint lattice-connected sets inside the box and each reaching its boundary ring, do not exist.
This is the non-planarity of `K₃,₃` used in Lemma `top` of `paper/growth.tex` (lines 151–174),
after approximation of the continuous arms by lattice paths. It is proved in
`FPPFluctuations.Planar.ThreeArmsLattice` and consumed in `FPPFluctuations.Planar.ThreeArms`.
-/

@[expose] public section

namespace FPPFluctuations.Planar

/-- Nearest-neighbour adjacency on `ℤ²`. -/
def LatAdj (x y : ℤ × ℤ) : Prop := |x.1 - y.1| + |x.2 - y.2| = 1

/-- A set of lattice points is connected by nearest-neighbour steps inside it. -/
def LatConnected (K : Set (ℤ × ℤ)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = x ∧ f n = y ∧ (∀ i ≤ n, f i ∈ K) ∧
    ∀ i < n, LatAdj (f i) (f (i + 1))

/-- The closed lattice box `[-N, N]²`. -/
def LatBox (N : ℤ) : Set (ℤ × ℤ) := {x | |x.1| ≤ N ∧ |x.2| ≤ N}

/-- The lattice three-arms obstruction (non-planarity of `K₃,₃` on `ℤ²`), as a proposition: it is
proved as `FPPFluctuations.Planar.latticeNoThreeArms`. -/
def LatticeNoThreeArms : Prop :=
  ∀ (N : ℤ) (B₁ B₂ : Set (ℤ × ℤ)) (K : Fin 3 → Set (ℤ × ℤ)),
    LatConnected B₁ → LatConnected B₂ → B₁ ⊆ LatBox (N - 1) → B₂ ⊆ LatBox (N - 1) →
    Disjoint B₁ B₂ → (∀ i, LatConnected (K i)) → (∀ i, K i ⊆ LatBox N) →
    (Pairwise fun i j => Disjoint (K i) (K j)) → (∀ i, Disjoint (K i) (B₁ ∪ B₂)) →
    (∀ i, ∃ x ∈ K i, ∃ y ∈ B₁, LatAdj x y) → (∀ i, ∃ x ∈ K i, ∃ y ∈ B₂, LatAdj x y) →
    (∀ i, ∃ x ∈ K i, x ∉ LatBox (N - 1)) → False

end FPPFluctuations.Planar
