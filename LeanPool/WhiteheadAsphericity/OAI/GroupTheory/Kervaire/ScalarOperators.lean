/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
-- The scalar tensor lemmas from FixedSpaces and Traversal are isolated
-- here to keep the finite-dimensional part independent of spectral theory.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.MixingOperators
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Traversal
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.FixedSpaces

/-!
# Scalar phase and tensor operators

We bound the phase of a scalar rotation by the fixed-space codimension and identify tensor
operators for monomial matrices.
-/

@[expose] public section

namespace OAI
noncomputable section
open Matrix Module MeasureTheory
open scoped Matrix.Norms.L2Operator lp ComplexConjugate
namespace KervaireMatrix
open KervaireFixed KervaireSpectral KervaireRegular
variable {D A : Type*} [Fintype D] [Group A]

open scoped Classical in
/-- Scalar phase bound from the literal complex fixed-space dimension. -/
lemma phase_scalar_le_codim (M Q : Matrix D D ℂ)
    (hM : M ∈ unitary (Matrix D D ℂ)) (hQ : Q ∈ unitary (Matrix D D ℂ))
    (hc : Q * M * star Q = star M) :
    let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := A) hM)
    KervaireMatrix.phase (scalarTensor (A := A) M) ≤
      ((Fintype.card D : ℝ) - fixedDim M) / 2 := by
  let L := Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)
  let e := (WithLp.linearEquiv 2 ℂ (D → ℂ)).symm
  let E := (fixedSpace M).map (e : (D → ℂ) →ₗ[ℂ] EuclideanSpace ℂ D)
  have hE (v : E) : L M (v : EuclideanSpace ℂ D) = v := by
    obtain ⟨w, hw, he⟩ := v.property
    rw [← he]
    change WithLp.toLp 2 (M.mulVec w) = WithLp.toLp 2 w
    rw [(mem_fixedSpace M w).mp hw]
  have hML := Unitary.map_mem L hM
  have hQL := Unitary.map_mem L hQ
  have hcL : L Q * L M * star (L Q) = star (L M) := by
    rw [← map_star, ← map_mul, ← map_mul, hc, map_star]
  let _ := isStarNormal_of_mem_unitary hML
  let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := A) hM)
  change KervaireMatrix.phase (scalarTensor (A := A) M) ≤ _
  rw [phase_scalarTensor M hM]
  have h := sumPhase_le_half_codim (L M) (L Q) hML hQL hcL
    (EuclideanSpace.basisFun D ℂ) E hE
  have hd : Module.finrank ℂ E = fixedDim M := e.finrank_map_eq (fixedSpace M)
  rw [hd] at h
  simpa only [finrank_euclideanSpace] using h
end KervaireMatrix

namespace KervaireMatrix
open Matrix KervaireRegular
variable {D : Type*} [Fintype D]
variable {A : Type*} [Group A]
open scoped Classical in
lemma scalarTensor_monomial (θ : Equiv.Perm D) (u : D → ℂ) :
    scalarTensor (A := A) (monomial θ u) = weightedShift θ u (fun _ ↦ (1 : A)) := by
  ext f ⟨d, a⟩
  simp only [scalarTensor_apply, monomial]
  rw [Finset.sum_eq_single (θ⁻¹ d)]
  · simp [weightedShift, mul_apply_eq_comp]
  · intro j _ hj
    have h : d ≠ θ j := by intro he; apply hj; simp [he]
    simp [h]
  · simp
end KervaireMatrix

end
end OAI
