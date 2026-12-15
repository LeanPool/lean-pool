/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction

/-!
# cubical vector--bivector kinetic geometry

The oriented plane order is `(01, 02, 12)`.  The Euclidean Hodge map sends
vector coordinates `(x, y, z)` to bivector coordinates `(z, -y, x)`.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

theorem cube_corresponding_unit_blades_have_equal_weight
    (selected : Fin 3) :
    density (cubicalVectorToBivector (basis selected)) =
      density (basis selected) :=
  cube_vector_bivector_density_isometry (basis selected)

theorem cube_equal_grade_metric_recovers_live_B :
    chiKineticNormalization = 1 :=
  chi_kinetic_normalization_eq_one

theorem cube_every_unit_blade_has_live_relative_weight
    (selected : Fin 3) :
    chiKineticNormalization * density (basis selected) =
      density (cubicalVectorToBivector (basis selected)) := by
  rw [chi_kinetic_normalization_eq_one, one_mul]
  exact (cube_corresponding_unit_blades_have_equal_weight selected).symm

/-- The cubical vector representative of the exterior product of `chi` and `psi`. -/
def cubeAntisymmetricProduct (chi psi : C3) : C3 :=
  cubicalBivectorToVector (wedge chi psi)

theorem cube_antisymmetric_product_components (chi psi : C3) :
    cubeAntisymmetricProduct chi psi = fun component =>
      match component with
      | 0 => chi 1 * psi 2 - chi 2 * psi 1
      | 1 => chi 2 * psi 0 - chi 0 * psi 2
      | 2 => chi 0 * psi 1 - chi 1 * psi 0 := by
  funext component
  fin_cases component <;>
    simp [cubeAntisymmetricProduct, cubicalBivectorToVector, wedge]

/-- Certificate for the cubical vector--bivector isometry and native interaction. -/
structure CubicalVectorBivectorIsometryCertificate : Prop where
  vectorRoundTrip : ∀ v,
    cubicalBivectorToVector (cubicalVectorToBivector v) = v
  bivectorRoundTrip : ∀ b,
    cubicalVectorToBivector (cubicalBivectorToVector b) = b
  vectorNorm : ∀ v, density (cubicalVectorToBivector v) = density v
  bivectorNorm : ∀ b, density (cubicalBivectorToVector b) = density b
  liveWeight : chiKineticNormalization = 1
  allUnitBlades : ∀ selected,
    chiKineticNormalization * density (basis selected) =
      density (cubicalVectorToBivector (basis selected))
  nativeInteraction : ∀ chi psi,
    cubeAntisymmetricProduct chi psi = fun component =>
      match component with
      | 0 => chi 1 * psi 2 - chi 2 * psi 1
      | 1 => chi 2 * psi 0 - chi 0 * psi 2
      | 2 => chi 0 * psi 1 - chi 1 * psi 0

theorem cubical_vector_bivector_isometry :
    CubicalVectorBivectorIsometryCertificate where
  vectorRoundTrip := cube_bivector_to_vector_left_inverse
  bivectorRoundTrip := cube_vector_to_bivector_left_inverse
  vectorNorm := cube_vector_bivector_density_isometry
  bivectorNorm := cube_bivector_vector_density_isometry
  liveWeight := cube_equal_grade_metric_recovers_live_B
  allUnitBlades := cube_every_unit_blade_has_live_relative_weight
  nativeInteraction := cube_antisymmetric_product_components

end
end LeanDirac
