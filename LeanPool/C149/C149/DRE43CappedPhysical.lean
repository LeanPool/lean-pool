/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43Completion

/-! # Physical realization of compatible caps

Construct a fixed-marginal comparison realizing the inverse-dual capped mass.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43Completion
open C003B.BlockGap
variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq J] in
/-- A single actual comparison simultaneously saturates both compatible
subspaces. No spectrum or fullness hypothesis is needed for feasibility.
Empty labels are retained. The comparison may be supported, as allowed in
the compact leading problem. Faithful finite-noise realization is separate. -/
theorem compatible_caps_exist [Finite I] (tau : Matrix k k ℂ) (hTau : tau.PosDef)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hCross : Fᴴ * tau * W = 0) :
    ∃ C₀ C₁ : Matrix k k ℂ,
      C₀.PosSemidef ∧ C₁.PosSemidef ∧ C₀+C₁=tau ∧
      Fᴴ*C₀*F=Fᴴ*tau*F ∧ Wᴴ*C₁*W=Wᴴ*tau*W := by
  let _ := Fintype.ofFinite I
  let _ := Classical.decEq k
  let R := C149.PhysicalHS.fixedHelperRoot tau
  let A := R*F
  let B := R*W
  let P := C149.ThresholdMass.rangeProjection A
  have hR : Rᴴ*R=tau := C149.PhysicalHS.fixedHelperRoot_gram hTau
  have hGramEq : Aᴴ*A=Fᴴ*tau*F := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R F, hR]
  have hG : IsUnit (Aᴴ*A) := by
    rw [hGramEq]
    exact (hTau.conjTranspose_mul_mul_same
      (C149.DRE43InverseCompression.isometry_mulVec_injective F hF)).isUnit
  have hPherm : P.IsHermitian := C149.ThresholdMass.rangeProjection_hermitian A
  have hPP : P*P=P := C149.ThresholdMass.rangeProjection_idempotent A hG
  have hP : P.PosSemidef := projection_posSemidef hPherm hPP
  have hPc : (1-P).PosSemidef := complement_projection_posSemidef hPherm hPP
  have hPA : P*A=A := by
    have hh := C149.ThresholdMass.rangeProjection_contains A hG
    change (1-P)*A=0 at hh
    exact (sub_eq_zero.mp (by simpa only [Matrix.sub_mul, Matrix.one_mul] using hh)).symm
  have hAB : Aᴴ*B=0 := by
    calc
      Aᴴ*B = Fᴴ*(Rᴴ*R)*W := by simp only [A, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hR]; exact hCross
  have hPB : P*B=0 := by
    simp only [P, C149.ThresholdMass.rangeProjection, Matrix.mul_assoc, hAB,
      Matrix.mul_zero]
  refine ⟨Rᴴ*P*R, Rᴴ*(1-P)*R, hP.conjTranspose_mul_mul_same R,
    hPc.conjTranspose_mul_mul_same R, ?_, ?_, ?_⟩
  · rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hR]
  · calc
      Fᴴ*(Rᴴ*P*R)*F = Aᴴ*(P*A) := by
        simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Fᴴ*tau*F := by rw [hPA, hGramEq]
  · calc
      Wᴴ*(Rᴴ*(1-P)*R)*W = Bᴴ*((1-P)*B) := by
        simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ*B := by rw [Matrix.sub_mul, Matrix.one_mul, hPB, sub_zero]
      _ = Wᴴ*tau*W := by
        simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᴴ R W, hR]

/-- The inverse-dual capped trace is realized by a feasible comparison with
exact fixed helper marginal. This closes the definition of g_cap used in 43.7. -/
theorem physical_capped_mass_exists
    (tau : Matrix k k ℂ) (hTau : tau.PosDef) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hCross : Fᴴ * tau * W = 0) :
    ∃ C₀ C₁ : Matrix k k ℂ,
      C₀.PosSemidef ∧ C₁.PosSemidef ∧ C₀+C₁=tau ∧
      Fᴴ*C₀*F=Fᴴ*tau*F ∧ Wᴴ*C₁*W=Wᴴ*tau*W ∧
      rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
          (C149.PhysicalHS.cqVectors c)ᴴ) *
        C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) F W)) =
        cappedMass tau c F W := by
  obtain ⟨C₀,C₁,h₀,h₁,hs,hcap₀,hcap₁⟩ := compatible_caps_exist tau hTau F W hF hCross
  exact ⟨C₀,C₁,h₀,h₁,hs,hcap₀,hcap₁,physical_capped_mass tau C₀ C₁ c hc hc1 F W
    hF hW hcap₀ hcap₁⟩

end C149.DRE43Completion
