/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Geom.Coplanar — HOL Light `coplanar`  Concept transplant.

 Source:HOL Light `trig2.hl:1548`
  `coplanar s <=> ?u v w. s SUBSET affine hull {u,v,w}`
That's it. Gathering together. ↔ The imitation package with a point or three.Mathlib  Corresponding:
`affineSpan ℝ ({u, v, w} : Set V3)`;3D types are `Kepler.Geom.V3`
(= HOL `real^3` See. `Kepler/Geom/Azim.lean`).

 Agreement: with `Collinear3`  Unanimously fetch three-point collections `{u, v, w}`;degradations
 Three Point Convergence/Recombinant) automatically degrades to lower-dimensional imitation
 packages, and HOL Semantics are the same.
-/

module

public import LeanPool.Kepler.Geom.Azim

/-!
# Coplanarity in ℝ³ (`Kepler.Geom.Coplanar`)

Ports Flyspeck's `coplanar` predicate (HOL Light `trig2.hl:1548`): a subset `s : Set V3`
is `Coplanar` iff it is contained in `affineSpan ℝ {u, v, w}` for some `u v w : V3`.
Provides subset monotonicity and coplanarity of sets of size at most three.
-/

@[expose] public section

namespace Kepler.Geom

/--
HOL `coplanar` (trig2.hl:1548): `s` contains a three-point imitation package.
-/
def Coplanar (s : Set V3) : Prop :=
  ∃ u v w : V3, s ⊆ affineSpan ℝ {u, v, w}

/-- The submersibles of the plane are still in common. -/
theorem Coplanar.subset {s t : Set V3} (hst : s ⊆ t) (ht : Coplanar t) : Coplanar s := by
  obtain ⟨u, v, w, htw⟩ := ht
  exact ⟨u, v, w, hst.trans htw⟩

/--
One point together (HOL `COPLANAR_SING`).
-/
theorem coplanar_singleton (x : V3) : Coplanar ({x} : Set V3) :=
  ⟨x, x, x, fun _ hp => by obtain rfl := hp; exact mem_affineSpan ℝ (by simp)⟩

/--
Two points together (HOL `COPLANAR_PAIR`).
-/
theorem coplanar_pair (x y : V3) : Coplanar ({x, y} : Set V3) :=
  ⟨x, y, y, fun _ hp => by rcases hp with rfl | rfl <;> exact mem_affineSpan ℝ (by simp)⟩

/--
Three points in one: `{x, y, z}` contains its own imitation package.
-/
theorem coplanar_triple (x y z : V3) : Coplanar ({x, y, z} : Set V3) :=
  ⟨x, y, z, fun _ hp => mem_affineSpan ℝ hp⟩

/-- Empty collections in common. -/
theorem coplanar_empty : Coplanar (∅ : Set V3) :=
  ⟨0, 0, 0, Set.empty_subset _⟩

end Kepler.Geom
