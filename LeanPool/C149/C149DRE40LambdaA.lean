/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40EarlyB

/-! Proof for the single fixed-control slope lambda=a=3/4.
Compilation and axiom-audit status are recorded in the accompanying receipts.
No canonical source is edited here. The comparison
matrices remain arbitrary PSD matrices with the required fixed marginal;
the frames may be partial and either label type may be empty. -/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE40LambdaA
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.DRE43Completion C149.DRE43GramCompression
open C149.TwoEigenvalueBonus C149.TwoEigenvalueGeometricWrapper
open C149.TwoEigenvalueFrameCommute

variable {n k I J : Type*} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- The source support at lambda=a, at the fixed controls. -/
def mu : ℝ := 108/2275

/-- Scalar certificate, with no endpoint division by zero. -/
theorem scalar_rational_majorant (t : ℝ) (_ht0 : 0 ≤ t) (ht9 : t ≤ 9 / 25) :
    (3/4:ℝ)*((1-(1/4)*t)⁻¹-1) ≤ mu*(1-t)⁻¹ := by
  have h4 : 0 < 4-t := by linarith
  have h1 : 0 < 1-t := by linarith
  have hq : 0 < 1-(1/4:ℝ)*t := by linarith
  have hid : mu*(1-t)⁻¹-(3/4:ℝ)*((1-(1/4)*t)⁻¹-1) =
      3*((9/25:ℝ)-t)*((64/91:ℝ)-t)/(4*(4-t)*(1-t)) := by
    dsimp [mu]
    field_simp [h4.ne',h1.ne',hq.ne']
    ring
  have hrem : 0 ≤ 3*((9/25:ℝ)-t)*((64/91:ℝ)-t)/(4*(4-t)*(1-t)) := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
      (by positivity)
  rw [← hid] at hrem
  linarith

private theorem spectrum_cap (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (hcap : A ≤ (9 / 25 : ℝ) • (1 : Matrix n n ℂ))
    (t : ℝ) (ht : t ∈ spectrum ℝ A) : 0 ≤ t ∧ t ≤ 9/25 := by
  refine ⟨spectrum_nonneg_of_nonneg hA.nonneg ht, ?_⟩
  have hc : A ≤ algebraMap ℝ (Matrix n n ℂ) (9/25) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hcap
  exact (le_algebraMap_iff_spectrum_le hA.isHermitian.isSelfAdjoint).mp hc t ht

/-- A finite spectral inverse bridge that includes coefficient one, since
the actual overlap spectrum is strictly below one. -/
private theorem capped_resolvent_eq_cfc (A : Matrix n n ℂ)
    (hA : A.PosSemidef) (hcap : A ≤ (9 / 25 : ℝ) • (1 : Matrix n n ℂ))
    (b : ℝ) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1-b • A)⁻¹ = cfc (fun t : ℝ => (1-b*t)⁻¹) A := by
  have hsa := hA.isHermitian.isSelfAdjoint
  have hc : cfc (fun t : ℝ => 1-b*t) A = 1-b • A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), cfc_const_one ℝ A hsa,
      cfc_const_mul_id b A hsa]
  have hden (t : ℝ) (ht : t ∈ spectrum ℝ A) : 1-b*t ≠ 0 := by
    obtain ⟨ht0,ht9⟩ := spectrum_cap A hA hcap t ht
    have hbt : b*t ≤ t := by nlinarith
    have : 0 < 1-b*t := by linarith
    exact this.ne'
  rw [cfc_inv (fun t : ℝ => 1-b*t) A hden
    (A.finite_real_spectrum.continuousOn _) hsa, hc,
    ← Matrix.nonsing_inv_eq_ringInverse]

/-- The only new operator inequality. It follows from a literal rational
scalar remainder on the actual spectral interval; no weighted compression
is assumed to commute with this operator. -/
theorem bonus_le_ordinary_resolvent (A : Matrix n n ℂ)
    (hA : A.PosSemidef) (hcap : A ≤ (9 / 25 : ℝ) • (1 : Matrix n n ℂ)) :
    (3/4:ℝ) • (((1 : Matrix n n ℂ)-(1/4:ℝ) • A)⁻¹-1) ≤
      mu • ((1 : Matrix n n ℂ)-A)⁻¹ := by
  have hsa := hA.isHermitian.isSelfAdjoint
  have hl : (3/4:ℝ) • (((1 : Matrix n n ℂ)-(1/4:ℝ) • A)⁻¹-1) =
      cfc (fun t : ℝ => (3/4:ℝ)*((1-(1/4)*t)⁻¹-1)) A := by
    rw [capped_resolvent_eq_cfc A hA hcap (1/4) (by norm_num) (by norm_num),
      cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
      cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _), cfc_const_one ℝ A hsa]
  have hr : mu • ((1 : Matrix n n ℂ)-A)⁻¹ =
      cfc (fun t : ℝ => mu*(1-t)⁻¹) A := by
    have hi := capped_resolvent_eq_cfc A hA hcap 1 (by norm_num) (by norm_num)
    simp only [one_smul,one_mul] at hi
    rw [hi,cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _)]
  rw [hl,hr]
  apply (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hsa).mpr
  intro t ht
  obtain ⟨ht0,ht9⟩ := spectrum_cap A hA hcap t ht
  exact scalar_rational_majorant t ht0 ht9

/-- Invertibility of the ordinary joined Gram requires only the actual
strict overlap cap; it does not require a complete frame. -/
theorem ordinaryGram_isUnit_of_cap (S : Matrix I J ℂ)
    (hcap : S * Sᴴ ≤ (9 / 25 : ℝ) • (1 : Matrix I I ℂ)) :
    IsUnit (ordinaryGram S) := by
  have hb : S*Sᴴ ≤ (3/5:ℝ)^2 • (1 : Matrix I I ℂ) := by
    convert hcap using 1; norm_num
  have hp := (schur_bounds (S*Sᴴ) 1 (3/5)
    (Matrix.posSemidef_self_mul_conjTranspose S) hb (by norm_num)).1
  have hu : IsUnit ((1 : Matrix I I ℂ)-S*Sᴴ) := by simpa using hp.isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [ordinaryGram,Matrix.det_fromBlocks_one₂₂]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu

/-- Both ordinary inverse diagonals at arbitrary rectangular overlap. -/
theorem ordinaryGram_inverse_diagonals_of_cap (S : Matrix I J ℂ)
    (hcap₀ : S * Sᴴ ≤ (9 / 25 : ℝ) • (1 : Matrix I I ℂ))
    (hcap₁ : Sᴴ * S ≤ (9 / 25 : ℝ) • (1 : Matrix J J ℂ)) :
    ((ordinaryGram S)⁻¹).toBlocks₁₁ = ((1 : Matrix I I ℂ)-S*Sᴴ)⁻¹ ∧
      ((ordinaryGram S)⁻¹).toBlocks₂₂ = ((1 : Matrix J J ℂ)-Sᴴ*S)⁻¹ := by
  have hp₀ := (schur_bounds (S*Sᴴ) (-1) (3/5)
    (Matrix.posSemidef_self_mul_conjTranspose S)
    (by convert hcap₀ using 1; norm_num) (by norm_num)).1
  have hp₁ := (schur_bounds (Sᴴ*S) (-1) (3/5)
    (Matrix.posSemidef_conjTranspose_mul_self S)
    (by convert hcap₁ using 1; norm_num) (by norm_num)).1
  have hcore : C149.DualGram.core (-1) S = ordinaryGram S := by
    simp [C149.DualGram.core,ordinaryGram]
  constructor
  · have hi := C149.DualGram.core_inverse_upper (-1) S hp₀.isUnit
    rw [hcore] at hi
    simpa using hi
  · have hi := C149.DualGram.core_inverse_lower (-1) S hp₁.isUnit
    rw [hcore] at hi
    simpa using hi

/-- Sharp label-pinched ordinary-Gram certificate for the bonus. -/
theorem bonusOperator_le_ordinary_inverse (S : Matrix I J ℂ)
    (hcap₀ : S * Sᴴ ≤ (9 / 25 : ℝ) • (1 : Matrix I I ℂ))
    (hcap₁ : Sᴴ * S ≤ (9 / 25 : ℝ) • (1 : Matrix J J ℂ)) :
    bonusOperator (1/2) S ≤ mu • labelPinch ((ordinaryGram S)⁻¹) := by
  have hd := dualGram_inverse_diagonals S (1/2) (3/5)
    (by norm_num) (by norm_num)
    (by convert hcap₀ using 1; norm_num)
    (by convert hcap₁ using 1; norm_num)
  have ho := ordinaryGram_inverse_diagonals_of_cap S hcap₀ hcap₁
  have h₀ := bonus_le_ordinary_resolvent (S*Sᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose S) hcap₀
  have h₁ := bonus_le_ordinary_resolvent (Sᴴ*S)
    (Matrix.posSemidef_conjTranspose_mul_self S) hcap₁
  have hD : bonusOperator (1/2) S =
      fromBlocks ((3/4:ℝ) • (((1 : Matrix I I ℂ)-(1/4:ℝ) • (S*Sᴴ))⁻¹-1))
        0 0 ((3/4:ℝ) • (((1 : Matrix J J ℂ)-(1/4:ℝ) • (Sᴴ*S))⁻¹-1)) := by
    unfold bonusOperator labelPinch
    rw [hd.1,hd.2]
    norm_num
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply,smul_sub]
  have hO : labelPinch ((ordinaryGram S)⁻¹) =
      fromBlocks (((1 : Matrix I I ℂ)-S*Sᴴ)⁻¹) 0 0
        (((1 : Matrix J J ℂ)-Sᴴ*S)⁻¹) := by
    rw [labelPinch,ho.1,ho.2]
  rw [hD,hO]
  apply Matrix.le_iff.mpr
  have hp := block_diagonal_posSemidef _ _
    (Matrix.le_iff.mp h₀) (Matrix.le_iff.mp h₁)
  convert hp using 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks,Matrix.one_apply,smul_sub]

omit [DecidableEq k] in
/-- Trace of the ordinary inverse Gram is at most the total helper mass.
The joined frame is rectangular and may leave an unused ambient complement. -/
theorem ordinary_inverse_weight_trace_le (tau : Matrix k k ℂ)
    (hTau : tau.PosSemidef) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hCross : Uᴴ * tau * W = 0)
    (hcap : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ (9 / 25 : ℝ) • (1 : Matrix I I ℂ)) :
    rTr (weight tau U W * (ordinaryGram (Uᴴ * W))⁻¹) ≤ rTr tau := by
  classical
  let V := joinedFrame U W
  have hV : Vᴴ*V=ordinaryGram (Uᴴ * W) := by
    rw [joinedFrame_crossGram]
    simp only [hU,hW,ordinaryGram,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hReverse : Wᴴ*tau*U=0 := by
    have hh := congrArg Matrix.conjTranspose hCross
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hTau.isHermitian.eq,Matrix.conjTranspose_zero,Matrix.mul_assoc] using hh
  have hWeight : Vᴴ*tau*V=weight tau U W := by
    change (joinedFrame U W)ᴴ*tau*joinedFrame U W=weight tau U W
    rw [Matrix.mul_assoc,mul_joinedFrame,joinedFrame_crossGram]
    simp only [← Matrix.mul_assoc,hCross,hReverse,weight]
  have hUnit : IsUnit (Vᴴ*V) := by
    rw [hV]
    exact ordinaryGram_isUnit_of_cap (Uᴴ * W) hcap
  have hP := C149.ThresholdMass.rangeProjection_hermitian V
  have hPP := C149.ThresholdMass.rangeProjection_idempotent V hUnit
  have ht := rTr_mul_nonneg hTau
    (C003B.BlockGap.complement_projection_posSemidef hP hPP)
  rw [Matrix.mul_sub,Matrix.mul_one,rTr_sub,
    C149.ThresholdMass.rangeProjection_trace,hWeight,hV] at ht
  linarith

omit [DecidableEq k] in
/-- Abstract sharp a-slope bound, with only the source-relevant partial-frame
overlap caps. No helper/comparison/block commutation or completeness premise. -/
theorem comparisonMass_sub_a_mass_le_of_overlap_caps
    (tau C₀ C₁ : Matrix k k ℂ) (hTau : tau.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) (hSum : C₀ + C₁ = tau)
    (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hCross : Uᴴ * tau * W = 0)
    (hcap₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ (9 / 25 : ℝ) • (1 : Matrix I I ℂ))
    (hcap₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ (9 / 25 : ℝ) • (1 : Matrix J J ℂ)) :
    comparisonMass C₀ C₁ (1/2) U W-
        (3/4:ℝ)*(mass C₀ U+mass C₁ W) ≤ mu*rTr tau := by
  classical
  have hcap := pointwise_cap tau C₀ C₁ (1/2) 1 2 (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hC₀ hC₁ hSum U W hU hW
  have hCapBonus : comparisonMass C₀ C₁ (1/2) U W-
      (3/4:ℝ)*(mass C₀ U+mass C₁ W) ≤ bonus tau (1/2) U W := by
    norm_num [objective] at hcap
    linarith
  have hT : (weight tau U W).PosSemidef :=
    block_diagonal_posSemidef _ _
      (hTau.conjTranspose_mul_mul_same U) (hTau.conjTranspose_mul_mul_same W)
  have hmaj := bonusOperator_le_ordinary_inverse (Uᴴ * W) hcap₀ hcap₁
  have ht := rTr_mul_nonneg hT (Matrix.le_iff.mp hmaj)
  have hpinch : rTr (weight tau U W * labelPinch ((ordinaryGram (Uᴴ * W))⁻¹)) =
      rTr (weight tau U W * (ordinaryGram (Uᴴ * W))⁻¹) := by
    exact trace_labelPinch (Uᴴ*tau*U) (Wᴴ*tau*W) _
  rw [Matrix.mul_sub,Matrix.mul_smul,rTr_sub,rTr_smul,
    hpinch,← bonus_trace] at ht
  have htrace := ordinary_inverse_weight_trace_le tau hTau U W hU hW hCross hcap₀
  have hmu : 0 ≤ mu := by norm_num [mu]
  have hbound := mul_le_mul_of_nonneg_left htrace hmu
  linarith

/-- Native DRE40 Lemma 40.6 at lambda=a=3/4, fixed controls, arbitrary N>0,
arbitrary complex partial tau-orthogonal frames, and arbitrary PSD C0,C1. -/
theorem repeatedHelper_comparisonMass_sub_a_mass_le_mu
    (N : ℕ) (hN : 0 < N)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hSum : C₀ + C₁ = repeatedHelper N (4 / 5) (1 / 5))
    (U : Matrix (Fin N ⊕ Fin N) I ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hCross : Uᴴ * repeatedHelper N (4 / 5) (1 / 5) * W = 0) :
    comparisonMass C₀ C₁ (1/2) U W-
        (3/4:ℝ)*(mass C₀ U+mass C₁ W) ≤ 108/2275 := by
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN
  have hsum : (4/5:ℝ)/(N:ℝ)+(1/5:ℝ)/(N:ℝ) ≠ 0 := by positivity
  have hratio :
      (((4/5:ℝ)/(N:ℝ)-(1/5:ℝ)/(N:ℝ))/
        ((4/5:ℝ)/(N:ℝ)+(1/5:ℝ)/(N:ℝ)))=3/5 := by
    have hNne : (N:ℝ) ≠ 0 := hNpos.ne'
    field_simp
    ring
  have hTau := repeatedHelper_posDef N hN (4/5) (1/5)
    (by norm_num) (by norm_num)
  have horders := overlap_orders (repeatedHelper N (4/5) (1/5))
    U W ((1/5)/(N:ℝ)) ((4/5)/(N:ℝ)) hsum hTau.isHermitian hU hW hCross
    (repeatedHelper_quadratic N (4/5) (1/5))
  have hcap₀ : (Uᴴ * W)*(Uᴴ * W)ᴴ ≤ (9/25:ℝ) • (1 : Matrix I I ℂ) := by
    simpa only [hratio,show (3/5:ℝ)^2=9/25 by norm_num] using horders.1
  have hcap₁ : (Uᴴ * W)ᴴ*(Uᴴ * W) ≤ (9/25:ℝ) • (1 : Matrix J J ℂ) := by
    simpa only [hratio,show (3/5:ℝ)^2=9/25 by norm_num] using horders.2
  have htrace : rTr (repeatedHelper N (4/5) (1/5))=1 := by
    unfold rTr
    have htc : Matrix.trace (repeatedHelper N (4/5) (1/5))=1 := by
      simp only [repeatedHelper,Matrix.trace_diagonal,Fintype.sum_sum_type,
        Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      push_cast
      have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp
      norm_num
    rw [htc]
    norm_num
  have hb := comparisonMass_sub_a_mass_le_of_overlap_caps
    (repeatedHelper N (4/5) (1/5)) C₀ C₁ hTau.posSemidef hC₀ hC₁ hSum
    U W hU hW hCross hcap₀ hcap₁
  simpa only [htrace,mul_one,mu] using hb


end C149.DRE40LambdaA
