/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41RateLayerIntegral
public import LeanPool.C149.C149DRE41TwoLabelFixedModel

/-!
Generic rectangular-isometry support factorization and literal two-label
strict spectral-cutoff transport. No physical entropy limit or optimizer.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE41.NativeSupport
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.DRE41.RateLayerIntegral C149.DRE41.TwoLabelFixedModel

variable {K J H I : Type*}
  [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- An invertible square map preserves full column rank of an arbitrary
complex isometry, including zero columns. -/
theorem isometric_image_gram_isUnit
    (D : Matrix K K ℂ) (hD : IsUnit D)
    (X : Matrix K J ℂ) (hX : Xᴴ * X = 1) :
    IsUnit ((D*X)ᴴ*(D*X)) := by
  have hXinj : Function.Injective X.mulVec := by
    intro x y hxy
    have hh := congrArg (fun z => Xᴴ *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, hX, Matrix.one_mulVec] using hh
  have hWinj : Function.Injective (D*X).mulVec := by
    intro x y hxy
    apply hXinj
    apply Matrix.mulVec_injective_of_isUnit hD
    simpa only [Matrix.mulVec_mulVec] using hxy
  have hG : ((D*X)ᴴ*(D*X)).PosDef := by
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : Matrix K K ℂ).PosDef).conjTranspose_mul_mul_same hWinj
  exact hG.isUnit

/-- The square Gram support of D times an isometric column projector equals
the rectangular range projector of the transformed columns. -/
theorem gramSupport_mul_isometry
    (D : Matrix K K ℂ) (hD : IsUnit D)
    (X : Matrix K J ℂ) (hX : Xᴴ * X = 1) :
    C149.SpectralGapConcrete.gramSupportProjection (D*(X*Xᴴ)) =
      C149.ThresholdMass.rangeProjection (D*X) := by
  let W := D*X
  let P := C149.ThresholdMass.rangeProjection W
  let F := D*(X*Xᴴ)
  let C := X*(Wᴴ*W)⁻¹*Wᴴ
  have hGram : IsUnit (Wᴴ*W) := isometric_image_gram_isUnit D hD X hX
  have hPW : P*W=W := by
    have hh := C149.ThresholdMass.rangeProjection_contains W hGram
    change (1-P)*W=0 at hh
    have he : W=P*W := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using hh
    exact he.symm
  have hF : F=W*Xᴴ := by simp only [F,W,Matrix.mul_assoc]
  have hPF : P*F=F := by rw [hF,← Matrix.mul_assoc,hPW]
  have hfac : P=F*C := by
    symm
    calc
      F*C = W*(Xᴴ*X)*(Wᴴ*W)⁻¹*Wᴴ := by simp only [hF,C,Matrix.mul_assoc]
      _ = P := by rw [hX,Matrix.mul_one]; rfl
  exact C149.InverseDualFlags.gramSupportProjection_eq_of_factorization F P C
    (C149.ThresholdMass.rangeProjection_hermitian W) hPF hfac

omit [Fintype I] [Fintype J] [DecidableEq H] in
/-- Two separately indexed complex isometric frames stay isometric when
embedded in their label blocks, including either empty frame. -/
theorem helperColumns_isometry (U : Matrix H I ℂ) (Z : Matrix H J ℂ)
    (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    (C149.DualGram.helperColumns U Z)ᴴ*C149.DualGram.helperColumns U Z=1 := by
  simp [C149.DualGram.helperColumns, fromBlocks_conjTranspose,
    fromBlocks_multiply, hU, hZ, ← Matrix.fromBlocks_one]

/-- Compare square projectors directly: the sum-indexed strict spectral
cutoff equals the projector of the two independently selected column frames.
No identification of their rectangular column index types is needed. -/
theorem block_cutoff_projector
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ) (t : ℝ) :
    (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
        strictRateProjection (Sum.elim rho₀ rho₁) t *
        (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ)ᴴ =
      C149.DualGram.helperColumns (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t)) *
        (C149.DualGram.helperColumns
          (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t)))ᴴ := by
  have hd : strictRateProjection (Sum.elim rho₀ rho₁) t =
      fromBlocks (strictRateProjection rho₀ t) 0 0 (strictRateProjection rho₁ t) := by
    ext i j
    cases i <;> cases j <;>
      simp [strictRateProjection, Matrix.fromBlocks, Matrix.diagonal] <;> rfl
  change fromBlocks (E₀ : Matrix H H ℂ) 0 0 (E₁ : Matrix H H ℂ) * _ *
      (fromBlocks (E₀ : Matrix H H ℂ) 0 0 (E₁ : Matrix H H ℂ))ᴴ = _
  rw [hd]
  simp only [C149.DualGram.helperColumns, fromBlocks_conjTranspose,
    conjTranspose_zero, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
  rw [strictRateProjection_eq_cutFrame, strictRateProjection_eq_cutFrame]
  simp

/-- The literal physical two-label strict spectral-cutoff support is the
range projector of the inverse-dual selected columns, at every real t. -/
theorem block_cutoff_support
    (V : Matrix (H ⊕ H) (H ⊕ H) ℂ) (hV : IsUnit V)
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ) (t : ℝ) :
    C149.SpectralGapConcrete.gramSupportProjection
      ((Vᴴ)⁻¹ * ((blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
        strictRateProjection (Sum.elim rho₀ rho₁) t *
        (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ)ᴴ)) =
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns V
          (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t))) := by
  rw [block_cutoff_projector]
  exact gramSupport_mul_isometry (Vᴴ)⁻¹
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose V).mpr hV))
    _ (helperColumns_isometry _ _
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _))

/-- Native inverse-Q mass, retaining arbitrary complex comparisons and all
within-label coherences. No spectral simplicity or positive-rate premise. -/
theorem block_cutoff_physical_mass
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ) (t : ℝ) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      C149.SpectralGapConcrete.gramSupportProjection
        (((C149.PhysicalHS.cqVectors c)ᴴ)⁻¹ *
          ((blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ) *
            strictRateProjection (Sum.elim rho₀ rho₁) t *
            (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ)ᴴ))) =
      comparisonMass C₀ C₁ c
        (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t)) := by
  rw [block_cutoff_support _ (C149.PhysicalHS.cqVectors_isUnit hc hc1)]
  exact physical_mass_eq C₀ C₁ c hc hc1 _ _
    (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)

end C149.DRE41.NativeSupport
