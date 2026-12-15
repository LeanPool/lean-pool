/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! The target uses the standard smooth unit sphere and Mathlib diffeomorphisms. -/

@[expose] public section

open scoped Manifold Topology ContDiff

namespace ExoticFourSphere.Yamabe

/-- Abbreviation for `EuclideanSpace ℝ (Fin 4)`. -/
abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

/-- Abbreviation for `↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)`. -/
abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)

/-- Exoticity is unoriented. The homeomorphism also implies compactness,
Hausdorff separation and second countability. -/
def IsExoticSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

/-- A smooth four-manifold homeomorphic but not diffeomorphic to the standard sphere exists. -/
def ExoticFourSphereExists : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace Coord4 X), IsExoticSphere X

end ExoticFourSphere.Yamabe
