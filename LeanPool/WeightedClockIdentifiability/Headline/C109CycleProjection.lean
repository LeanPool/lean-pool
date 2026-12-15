/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The cycle projection identity for an isolated controlled generator. -/

@[expose] public section

namespace C109CycleProjection

open Matrix

variable {H E C : Type*} [Fintype H] [Fintype E] [Fintype C]
variable [DecidableEq H] [DecidableEq E] [DecidableEq C]

/-- If the incidence kernel is spanned by the cycle columns and the displayed
left kernel is transverse to them, the killed core is nonsingular and
the transfer has the complementary projection in (B13). -/
theorem transfer_complement
    (U : Matrix H E ℝ) (D : Matrix E H ℝ) (A : Matrix E C ℝ) (L : Matrix C E ℝ)
    (hD : Function.Injective D.mulVec)
    (hK : ∀ z, U *ᵥ z = 0 → ∃ t, A *ᵥ t = z)
    (hLD : L * D = 0) (hLC : IsUnit (L * A).det) :
    IsUnit (U * D) ∧ 1 - D * (U * D)⁻¹ * U = A * (L * A)⁻¹ * L := by
  have hS₀ (x : H → ℝ) (hx : (U * D) *ᵥ x = 0) : x = 0 := by
    obtain ⟨t, ht⟩ := hK (D *ᵥ x) (by rwa [mulVec_mulVec])
    have hz : (L * A) *ᵥ t = 0 := by rw [← mulVec_mulVec, ht, mulVec_mulVec, hLD, zero_mulVec]
    have ht₀ : t = 0 :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (L * A)).mpr hLC)
        (hz.trans (mulVec_zero _).symm)
    apply hD
    rw [← ht, ht₀, mulVec_zero, mulVec_zero]
  have hS : IsUnit (U * D) := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hS₀
    rw [mulVec_sub, hxy, sub_self])
  have hDet := (Matrix.isUnit_iff_isUnit_det (U * D)).mp hS
  let Z := 1 - D * (U * D)⁻¹ * U
  have hUZ : U * Z = 0 := by
    dsimp only [Z]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc U D,
      Matrix.mul_nonsing_inv _ hDet, Matrix.one_mul, sub_self]
  have hLZ : L * Z = L := by
    dsimp only [Z]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc L D,
      hLD, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  refine ⟨hS, ?_⟩
  change Z = A * (L * A)⁻¹ * L
  apply Matrix.mulVec_injective
  funext z
  obtain ⟨t, ht⟩ := hK (Z *ᵥ z) (by rw [mulVec_mulVec, hUZ, zero_mulVec])
  have hLt : (L * A) *ᵥ t = L *ᵥ z := by rw [← mulVec_mulVec, ht, mulVec_mulVec, hLZ]
  have ht' : t = (L * A)⁻¹ *ᵥ (L *ᵥ z) := by
    rw [← hLt, mulVec_mulVec, Matrix.nonsing_inv_mul _ hLC, one_mulVec]
  rw [← ht, ht', mulVec_mulVec, mulVec_mulVec]

end C109CycleProjection

end
