/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualHostField
public import LeanPool.C179Clock.C179Cover.ActualScalarNumeratorNull
public import LeanPool.C179Clock.C179Cover.ProductAreaNull
import Mathlib.Tactic.Ring

/-! Appendix E: Conull Host Scalar. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane MeasureTheory Set
open C179Analytic.MeasuredLiftHyperbolicArea C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups UpperHalfPlane MeasureTheory
attribute [local instance] upperBorel surfaceBorel
noncomputable section

/-- The three-by-three matrices over the actual host field. -/
abbrev HostCoverMatrix (Γ : Subgroup PGL(2, ℝ)) :=
  Matrix (Fin 3) (Fin 3) (actualHostField Γ)

/-- Entrywise inclusion of a host-field matrix into the real Lorentz matrix space. -/
def actualHostMatrixReal (Γ : Subgroup PGL(2, ℝ)) (X : HostCoverMatrix Γ) : CoverMatrix :=
  X.map (fun x => (x : ℝ))

/-- The scalar Lorentz readout of a host-field matrix at the two host ports. -/
def actualHostScalar (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (X : HostCoverMatrix Γ) : ℝ :=
  coverScalar u v (actualHostMatrixReal Γ X)

private theorem actual_host_matrix_real_ne_zero (Γ : Subgroup PGL(2, ℝ))
    {X : HostCoverMatrix Γ} (hX : X ≠ 0) : actualHostMatrixReal Γ X ≠ 0 := by
  intro h
  apply hX
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun A : CoverMatrix => A i j) h

/-- The coordinate union where some nonzero host-field matrix has zero scalar readout. -/
def actualHostScalarNullSet (Γ : Subgroup PGL(2, ℝ)) : Set ActualCoverCoord :=
  ⋃ X : {X : HostCoverMatrix Γ // X ≠ 0},
    {z | actualScalarNumerator (actualHostMatrixReal Γ X.val) z = 0}

theorem actual_host_scalar_null_set_null (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] :
    (volume : Measure (Fin 4 → ℝ)) (actualHostScalarNullSet Γ) = 0 := by
  let _ : Countable (actualHostField Γ) := actual_host_field_countable Γ
  have hMatrix : Countable (HostCoverMatrix Γ) := by
    change Countable (Fin 3 → Fin 3 → actualHostField Γ)
    infer_instance
  let _ : Countable (HostCoverMatrix Γ) := hMatrix
  unfold actualHostScalarNullSet
  exact measure_iUnion_null fun X => actual_scalar_numerator_zero_null _
    (actual_host_matrix_real_ne_zero Γ X.property)

theorem actual_host_scalar_nonzero_off_null (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ)
    (h : liftCoord (u, v) ∉ actualHostScalarNullSet Γ)
    (X : HostCoverMatrix Γ) (hX : X ≠ 0) : actualHostScalar Γ u v X ≠ 0 := by
  intro hX0
  apply h
  unfold actualHostScalarNullSet
  refine Set.mem_iUnion.2 ⟨⟨X, hX⟩, ?_⟩
  change actualScalarNumerator (actualHostMatrixReal Γ X) ![u.re, u.im, v.re, v.im] = 0
  rw [actual_scalar_numerator_identity]
  change (4 * u.im * v.im) * actualHostScalar Γ u v X = 0
  rw [hX0, mul_zero]

theorem actual_host_scalar_sub (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ)
    (X Y : HostCoverMatrix Γ) :
    actualHostScalar Γ u v (X - Y) = actualHostScalar Γ u v X - actualHostScalar Γ u v Y := by
  have hm : actualHostMatrixReal Γ (X - Y) =
      actualHostMatrixReal Γ X - actualHostMatrixReal Γ Y :=
    Matrix.map_sub (fun x : actualHostField Γ => (x : ℝ)) (fun _ _ => rfl) X Y
  simp only [actualHostScalar, hm, coverScalar, Matrix.sub_mulVec, Pi.sub_apply, lorentzPair]
  ring

theorem original_cover_conull_host_scalar_all_lifts (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (A B : Set ℍ) :
    ∀ᵐ z ∂((restrictedPortArea Γ A).prod (restrictedPortArea Γ B)),
      ∀ u v : ℍ, project Γ u = z.1 → project Γ v = z.2 →
        Function.Injective (actualHostScalar Γ u v) := by
  filter_upwards [product_area_all_lifts_avoid_native_null
    Γ A B (actualHostScalarNullSet Γ) (actual_host_scalar_null_set_null Γ)] with z hz
  intro u v hu hv X Y he
  by_contra hXY
  have hsub : X - Y ≠ 0 := fun h0 => hXY (sub_eq_zero.mp h0)
  apply actual_host_scalar_nonzero_off_null Γ u v (hz u v hu hv) (X - Y) hsub
  rw [actual_host_scalar_sub, he, sub_self]

end
end C179Cover
