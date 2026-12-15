/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.GeometricTopology.SphereRecognition.SmoothSphere
public import LeanPool.ExoticFourSphere.AlgebraicTopology.AugmentedSingular.FourManifold

/-!
# Using the Euler characteristic of the companion filling

For a closed simply connected smooth four-manifold, Euler characteristic two suffices for
recognition.
-/

namespace ExoticFourSphere

@[expose] public section

open scoped Manifold Topology ContDiff
open Yamabe

namespace GeometricTopology.SphereRecognition

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X]

omit [IsManifold (𝓡 4) ∞ X] in
theorem H2_of_euler [SimplyConnectedSpace X]
    (e : AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ X 2) :
    Subsingleton (AlgebraicTopology.SingularChains.Homology ℤ X 2) := by
  have p : AlgebraicTopology.AugmentedSingular.LocalHomology.EuclideanAtlas X 4 :=
    AlgebraicTopology.AugmentedSingular.LocalHomology.atlas_of_chartedSpace (𝓡 4) (by simp)
  exact (AlgebraicTopology.AugmentedSingular.FourManifold.homology_sphere_of_euler_two p
    e).vanishes 2 (by decide) (by decide)

theorem homeomorphic_of_euler [SimplyConnectedSpace X]
    (e : AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ X 2) :
    Nonempty (X ≃ₜ Sphere4) :=
  homeomorphic_of_H2 (H2_of_euler e)

end GeometricTopology.SphereRecognition

end

end ExoticFourSphere
