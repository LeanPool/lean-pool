/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.InverseDualFlags
public import LeanPool.C149.C149.ThresholdFloor

/-!
Concrete physical bridge from the total square positive-Gram support to the
accepted rectangular inverse-dual-column projection. The range identity covers all real thresholds,
including empty or full low sectors and cutoff overlap equal to one.
-/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.PhysicalDualSupport

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The actual physical inverse-dual low columns have an invertible Gram at
every threshold, including empty sectors and full/intersecting low spaces.
Invertibility follows from the physical map and actual column isometry; no
artificial q<1 assumption or separate Gram invertibility premise is supplied. -/
theorem actual_dual_low_gram_isUnit
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (c eps : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    IsUnit ((C149.DualGram.dualColumns Z U V)ᴴ * C149.DualGram.dualColumns Z U V) := by
  intro U V Z
  let X := C149.DualGram.helperColumns U V
  let D := (Zᴴ)⁻¹
  let W := C149.DualGram.dualColumns Z U V
  have hXiso : Xᴴ * X = 1 := by
    simp [X, C149.DualGram.helperColumns, U, V, fromBlocks_conjTranspose,
      fromBlocks_multiply, C149.CrossNorm.lowColumns_isometry, ← Matrix.fromBlocks_one]
  have hXinj : Function.Injective X.mulVec := by
    intro x y hxy
    have hh := congrArg (fun z => Xᴴ *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, hXiso, Matrix.one_mulVec] using hh
  have hDunit : IsUnit D :=
    Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose Z).mpr
      (C149.PhysicalHS.cqVectors_isUnit hc hc1))
  have hDinj : Function.Injective D.mulVec := Matrix.mulVec_injective_of_isUnit hDunit
  have hWinj : Function.Injective W.mulVec := by
    intro x y hxy
    apply hXinj
    apply hDinj
    simpa only [W, C149.DualGram.dualColumns, D, X, Matrix.mulVec_mulVec] using hxy
  have hG : (Wᴴ * W).PosDef := by
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : Matrix (k ⊕ k) (k ⊕ k) ℂ).PosDef).conjTranspose_mul_mul_same hWinj
  exact hG.isUnit

/-- At every real threshold, the actual square inverse-dual support of the
two full block spectral cutoffs is exactly the accepted rectangular physical
range projection. The selected low eigenvectors and their Gram are derived
from A,B; neither a projector identity nor Gram invertibility is assumed. -/
theorem actual_square_support_eq_dual_low_range
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (c eps : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    C149.SpectralGapConcrete.gramSupportProjection
        ((Zᴴ)⁻¹ * C149.PhysicalHS.reference
          (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
          (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps)) =
      C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V) := by
  intro U V Z
  let X := C149.DualGram.helperColumns U V
  let D := (Zᴴ)⁻¹
  let W := C149.DualGram.dualColumns Z U V
  let P := C149.ThresholdMass.rangeProjection W
  let F := D * C149.ThresholdMass.inputProjection U V
  let C := X * (Wᴴ * W)⁻¹ * Wᴴ
  have hXiso : Xᴴ * X = 1 := by
    simp [X, C149.DualGram.helperColumns, U, V, fromBlocks_conjTranspose,
      fromBlocks_multiply, C149.CrossNorm.lowColumns_isometry, ← Matrix.fromBlocks_one]
  have hGram : IsUnit (Wᴴ * W) := actual_dual_low_gram_isUnit A B hA hB c eps hc hc1
  have hPW : P * W = W := by
    have hh := C149.ThresholdMass.rangeProjection_contains W hGram
    change (1 - P) * W = 0 at hh
    have hEq : W = P * W := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using hh
    exact hEq.symm
  have hF : F = W * Xᴴ := by
    simp only [F, W, X, D, C149.ThresholdMass.inputProjection,
      C149.DualGram.dualColumns, Matrix.mul_assoc]
  have hPF : P * F = F := by
    rw [hF, ← Matrix.mul_assoc, hPW]
  have hfac : P = F * C := by
    symm
    calc
      F * C = W * (Xᴴ * X) * (Wᴴ * W)⁻¹ * Wᴴ := by
        simp only [hF, C, Matrix.mul_assoc]
      _ = P := by
        rw [hXiso, Matrix.mul_one]
        rfl
  have hsupport : C149.SpectralGapConcrete.gramSupportProjection F = P :=
    C149.InverseDualFlags.gramSupportProjection_eq_of_factorization F P C
      (C149.ThresholdMass.rangeProjection_hermitian W) hPF hfac
  change C149.SpectralGapConcrete.gramSupportProjection
      (D * C149.PhysicalHS.reference
        (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
        (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps)) = P
  rw [← C149.ThresholdFloor.actual_input_projection_blocks A B hA hB eps]
  exact hsupport

/-- The actual all-threshold high-interval mass estimate, with q=1. Empty
low sectors are allowed, and no low-threshold angle estimate is assumed.
The square support integrand is the literal one used by the layer theorem. -/
theorem actual_all_threshold_mass_le_input
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (c eps : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    let Pin := C149.PhysicalHS.reference
      (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
      (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps)
    C003B.BlockGap.rTr
        ((Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
          C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin)) ≤
      C003B.BlockGap.rTr (C149.PhysicalHS.reference C₀ C₁ * Pin) := by
  intro Z Pin
  let U := C149.CrossNorm.lowColumns hA.isHermitian eps
  let V := C149.CrossNorm.lowColumns hB.isHermitian eps
  let Q := Uᴴ * V
  have hU : Uᴴ * U = 1 := C149.CrossNorm.lowColumns_isometry hA.isHermitian eps
  have hV : Vᴴ * V = 1 := C149.CrossNorm.lowColumns_isometry hB.isHermitian eps
  have hUV : (U * Uᴴ).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose U).isHermitian
  have hVV : (V * Vᴴ).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian
  have hU2 : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
    calc
      _ = U * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hU, Matrix.mul_one]
  have hV2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc
      _ = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  have hq₀ : Q * Qᴴ ≤ (1 : Matrix (C149.CrossNorm.LowIndex hA.isHermitian eps)
      (C149.CrossNorm.LowIndex hA.isHermitian eps) ℂ) := by
    apply Matrix.le_iff.mpr
    have hp :=
      (C003B.BlockGap.complement_projection_posSemidef hVV hV2).conjTranspose_mul_mul_same U
    simpa only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hp
  have hq₁ : Qᴴ * Q ≤ (1 : Matrix (C149.CrossNorm.LowIndex hB.isHermitian eps)
      (C149.CrossNorm.LowIndex hB.isHermitian eps) ℂ) := by
    apply Matrix.le_iff.mpr
    have hp :=
      (C003B.BlockGap.complement_projection_posSemidef hUV hU2).conjTranspose_mul_mul_same V
    simpa only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hp
  have ha : 0 < 1 - c^2 := by nlinarith
  have hd : 0 < 1 - c^2 * (1 : ℝ)^2 := by simpa using ha
  have hq₀' : (Uᴴ * V) * (Uᴴ * V)ᴴ ≤ (1 : ℝ)^2 •
      (1 : Matrix (C149.CrossNorm.LowIndex hA.isHermitian eps)
        (C149.CrossNorm.LowIndex hA.isHermitian eps) ℂ) := by
    simpa only [one_pow, one_smul] using hq₀
  have hq₁' : (Uᴴ * V)ᴴ * (Uᴴ * V) ≤ (1 : ℝ)^2 •
      (1 : Matrix (C149.CrossNorm.LowIndex hB.isHermitian eps)
        (C149.CrossNorm.LowIndex hB.isHermitian eps) ℂ) := by
    simpa only [one_pow, one_smul] using hq₁
  have hPin : C149.ThresholdMass.inputProjection U V = Pin :=
    C149.ThresholdFloor.actual_input_projection_blocks A B hA hB eps
  have hBridge : C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin) =
      C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V) :=
    actual_square_support_eq_dual_low_range A B hA hB c eps hc hc1
  have hMass := C149.ThresholdMass.physical_low_mass_bound c 1 hc hc1 U V hU hV
    C₀ C₁ hC₀ hC₁ hd hq₀' hq₁'
  rw [hBridge]
  simpa only [one_pow, mul_one, div_self ha.ne', one_mul, hPin] using hMass


end C149.PhysicalDualSupport
