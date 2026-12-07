/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ConullHostScalar
public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Host Scalar Image. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The real-linear Lorentz pairing of the first port with the matrix-transformed second port. -/
def realNativeScalarLinear (u v : ℍ) : CoverMatrix →ₗ[ℝ] ℝ where
  toFun := coverScalar u v
  map_add' X Y := by
    simp only [coverScalar, lorentzPair, Matrix.add_mulVec, Pi.add_apply]
    ring
  map_smul' s X := by
    simp only [coverScalar, lorentzPair, Matrix.smul_mulVec, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- The host-field linear scalar readout on matrices with host-field entries. -/
def actualHostScalarLinear (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    HostCoverMatrix Γ →ₗ[actualHostField Γ] ℝ :=
  ((realNativeScalarLinear u v).restrictScalars (actualHostField Γ)).comp
    ((Algebra.linearMap (actualHostField Γ) ℝ).mapMatrix)

theorem actual_host_scalar_linear_read (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ)
    (X : HostCoverMatrix Γ) :
    actualHostScalarLinear Γ u v X = actualHostScalar Γ u v X :=
  rfl

/-- The range of the actual host scalar readout as a host-field subspace of the reals. -/
def actualHostScalarImage (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    Submodule (actualHostField Γ) ℝ :=
  (actualHostScalarLinear Γ u v).range

/-- Use the inherited module structure without unfolding the scalar image during synthesis. -/
scoped instance (priority := high) actualHostScalarImageModule
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    Module (actualHostField Γ) (actualHostScalarImage Γ u v) :=
  Submodule.module (actualHostScalarImage Γ u v)

theorem actual_host_scalar_image_finite (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    FiniteDimensional (actualHostField Γ) (actualHostScalarImage Γ u v) :=
  LinearMap.finiteDimensional_range (actualHostScalarLinear Γ u v)

private theorem actual_host_matrix_finrank (Γ : Subgroup PGL(2, ℝ)) :
    finrank (actualHostField Γ) (HostCoverMatrix Γ) = 9 := by
  norm_num [HostCoverMatrix, Module.finrank_matrix]

theorem actual_host_scalar_image_finrank_le (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    finrank (actualHostField Γ) (actualHostScalarImage Γ u v) ≤ 9 := by
  unfold actualHostScalarImage
  exact (actualHostScalarLinear Γ u v).finrank_range_le.trans
    (le_of_eq (actual_host_matrix_finrank Γ))

theorem actual_host_scalar_image_finrank (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ)
    (hInj : Function.Injective (actualHostScalar Γ u v)) :
    finrank (actualHostField Γ) (actualHostScalarImage Γ u v) = 9 := by
  have hh : Function.Injective (actualHostScalarLinear Γ u v) := by
    intro X Y h
    apply hInj
    simpa only [actual_host_scalar_linear_read] using h
  unfold actualHostScalarImage
  exact (LinearMap.finrank_range_of_inj hh).trans (actual_host_matrix_finrank Γ)

/-- The original host deck matrix with its entries bundled in the actual host field. -/
def hostDeckMatrixOverField (Γ : Subgroup PGL(2, ℝ)) (g : Γ) : HostCoverMatrix Γ :=
  Matrix.of (fun i j => ⟨actualDeckMatrix (g : PGL(2, ℝ)) i j, actual_host_entry_mem Γ g i j⟩)

theorem actual_host_deck_scalar_in_image (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (g : Γ) :
    coverScalar u v (actualDeckMatrix (g : PGL(2, ℝ))) ∈ actualHostScalarImage Γ u v := by
  change coverScalar u v (actualDeckMatrix (g : PGL(2, ℝ))) ∈ (actualHostScalarLinear Γ u v).range
  apply LinearMap.mem_range.mpr
  refine ⟨hostDeckMatrixOverField Γ g, ?_⟩
  rw [actual_host_scalar_linear_read]
  have he : actualHostMatrixReal Γ (hostDeckMatrixOverField Γ g) =
      actualDeckMatrix (g : PGL(2, ℝ)) := by
    apply Matrix.ext
    intro i j
    rfl
  change coverScalar u v (actualHostMatrixReal Γ (hostDeckMatrixOverField Γ g)) = _
  rw [he]

theorem translated_guest_word_scalar_in_actual_host_image
    (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v₀ : ℍ) (A : Set Λ) (t : Λ)
    (hPatch : ∀ g ∈ wordBall A 85, ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v))
    (g : Λ) (hg : g ∈ wordBall A 85) :
    coverScalar u' (t • v₀) (actualDeckMatrix (g : PGL(2, ℝ))) ∈ actualHostScalarImage Γ u v := by
  obtain ⟨a, ha⟩ := hPatch g hg
  have hd : dist u' (g • (t • v₀)) = dist u (a • v) := by
    simpa only [mul_smul] using ha
  have hEq :
      coverScalar u' (t • v₀) (actualDeckMatrix (g : PGL(2, ℝ))) =
        coverScalar u v (actualDeckMatrix (a : PGL(2, ℝ))) := by
    rw [actual_deck_calibrated_scalar, actual_deck_calibrated_scalar]
    exact congrArg Real.cosh hd
  rw [hEq]
  exact actual_host_deck_scalar_in_image Γ u v a

end
end C179Cover
