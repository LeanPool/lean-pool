/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateProfile
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Joined-frame geometry and inverse-block bounds for the saturation estimate. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralSaturation
open C003B.BlockGap C149.DualGram C149.DRE43ThresholdSupport
variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

/-- The joined ordinary frame, with the second label's sign chosen to match
exactly the accepted inverse-dual core at c=1. -/
def joined (U : Matrix k I ℂ) (V : Matrix k J ℂ) : Matrix k (I ⊕ J) ℂ :=
  Matrix.fromCols U (-V)

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq I] [DecidableEq J] in
lemma joined_weighted (tau : Matrix k k ℂ) (htau : tau.IsHermitian)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) (hcross : Uᴴ * tau * V = 0) :
    (joined U V)ᴴ*tau*joined U V = fromBlocks (Uᴴ*tau*U) 0 0 (Vᴴ*tau*V) := by
  have hrev : Vᴴ*tau*U=0 := by
    have h := congrArg Matrix.conjTranspose hcross
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,htau.eq,
      conjTranspose_zero,Matrix.mul_assoc] using h
  simp [joined, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
    Matrix.mul_fromCols, Matrix.mul_assoc, hcross, hrev]

omit [Fintype I] [Fintype J] [DecidableEq k] in
lemma joined_gram (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (joined U V)ᴴ*joined U V=core 1 (Uᴴ*V) := by
  simp [joined, core, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, hU, hV,
    conjTranspose_mul]

omit [DecidableEq k] in
/-- Faithfulness and weighted orthogonality force the ordinary joined frame
to be injective, without any hypothesis on the helper's eigenvalue count. -/
theorem joined_injective (tau : Matrix k k ℂ) (htau : tau.PosDef)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcross : Uᴴ * tau * V = 0) :
    Function.Injective (joined U V).mulVec := by
  classical
  have hA := htau.conjTranspose_mul_mul_same
    (C149.DRE43InverseCompression.isometry_mulVec_injective U hU)
  have hB := htau.conjTranspose_mul_mul_same
    (C149.DRE43InverseCompression.isometry_mulVec_injective V hV)
  have hD : IsUnit (fromBlocks (Uᴴ*tau*U) (0 : Matrix I J ℂ) 0 (Vᴴ*tau*V)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have hW : IsUnit ((joined U V)ᴴ*tau*joined U V) := by
    rw [joined_weighted tau htau.isHermitian U V hcross]
    exact hD
  intro x y hxy
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hW)
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun z => ((joined U V)ᴴ*tau).mulVec z) hxy

omit [Fintype I] [Fintype J] [DecidableEq k] in
theorem endpoint_core_posDef [Finite I] [Finite J] (tau : Matrix k k ℂ) (htau : tau.PosDef)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcross : Uᴴ * tau * V = 0) :
    (core 1 (Uᴴ*V)).PosDef := by
  classical
  let fI := Fintype.ofFinite I
  let fJ := Fintype.ofFinite J
  rw [← joined_gram U V hU hV]
  exact Matrix.PosDef.conjTranspose_mul_self _ (joined_injective tau htau U V hU hV hcross)

lemma endpoint_schur_posDef (Q : Matrix I J ℂ) (hcore : (core 1 Q).PosDef) :
    ((1 : Matrix I I ℂ)-Q*Qᴴ).PosDef ∧
    ((1 : Matrix J J ℂ)-Qᴴ*Q).PosDef := by
  have hshape : core 1 Q=fromBlocks (1 : Matrix I I ℂ) (-Q) (-Q)ᴴ (1 : Matrix J J ℂ) := by
    simp [core]
  let : Invertible (1 : Matrix I I ℂ) := invertibleOne
  let : Invertible (1 : Matrix J J ℂ) := invertibleOne
  have hp := hcore.posSemidef
  rw [hshape] at hp
  have h0 : ((1 : Matrix I I ℂ)-Q*Qᴴ).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₂₂ (1 : Matrix I I ℂ) (-Q)
      (Matrix.PosDef.one : (1 : Matrix J J ℂ).PosDef)).mp hp
  have h1 : ((1 : Matrix J J ℂ)-Qᴴ*Q).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₁₁ (-Q) (1 : Matrix J J ℂ)
      (Matrix.PosDef.one : (1 : Matrix I I ℂ).PosDef)).mp hp
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hcore.isUnit
  have hu0 : IsUnit ((1 : Matrix I I ℂ)-Q*Qᴴ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hh := hd
    rw [hshape,Matrix.det_fromBlocks_one₂₂] at hh
    simpa using hh
  have hu1 : IsUnit ((1 : Matrix J J ℂ)-Qᴴ*Q) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hh := hd
    rw [hshape,Matrix.det_fromBlocks_one₁₁] at hh
    simpa using hh
  exact ⟨h0.posDef_iff_isUnit.mpr hu0,h1.posDef_iff_isUnit.mpr hu1⟩

/-- Decreasing c from one can only decrease either diagonal block of the
inverse core. The endpoint core is the actual ordinary joined-frame Gram. -/
theorem inverse_diagonals_le_endpoint (Q : Matrix I J ℂ) (c : ℝ)
    (hc2 : c ^ 2 ≤ 1) (hcore : (core 1 Q).PosDef) :
    ((core c Q)⁻¹).toBlocks₁₁ ≤ ((core 1 Q)⁻¹).toBlocks₁₁ ∧
    ((core c Q)⁻¹).toBlocks₂₂ ≤ ((core 1 Q)⁻¹).toBlocks₂₂ := by
  obtain ⟨h0,h1⟩ := endpoint_schur_posDef Q hcore
  have ho0 : (1 : Matrix I I ℂ)-Q*Qᴴ ≤ 1-c^2 • (Q*Qᴴ) := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.posSemidef_self_mul_conjTranspose Q).smul (sub_nonneg.mpr hc2)
    convert h using 1
    module
  have ho1 : (1 : Matrix J J ℂ)-Qᴴ*Q ≤ 1-c^2 • (Qᴴ*Q) := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.posSemidef_conjTranspose_mul_self Q).smul (sub_nonneg.mpr hc2)
    convert h using 1
    module
  have hp0 := h0.add_posSemidef (Matrix.le_iff.mp ho0)
  have hp1 := h1.add_posSemidef (Matrix.le_iff.mp ho1)
  have hpc0 : ((1 : Matrix I I ℂ)-c^2 • (Q*Qᴴ)).PosDef := by
    convert hp0 using 1
    abel
  have hpc1 : ((1 : Matrix J J ℂ)-c^2 • (Qᴴ*Q)).PosDef := by
    convert hp1 using 1
    abel
  rw [core_inverse_upper c Q hpc0.isUnit,core_inverse_lower c Q hpc1.isUnit,
    core_inverse_upper 1 Q (by simpa using h0.isUnit),
    core_inverse_lower 1 Q (by simpa using h1.isUnit)]
  simpa using And.intro (C149.PhysicalHS.inverse_order h0 ho0)
    (C149.PhysicalHS.inverse_order h1 ho1)

end C149.GeneralSaturation
