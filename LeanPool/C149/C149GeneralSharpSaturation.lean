/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralSaturationGeometry

/-! Sharp saturation bounds for compatible physical masses and the attained profile. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralSaturation
open C003B.BlockGap C149.DualGram C149.DRE43ThresholdSupport
open C149.DRE43GramCompression C149.GeneralRateProfile
variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

lemma pairing_mono {n : Type*} [Fintype n]
    {C A B : Matrix n n ℂ} (hC : C.PosSemidef) (h : A ≤ B) :
    rTr (C*A) ≤ rTr (C*B) := by
  classical
  have hh := rTr_mul_nonneg hC (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub,rTr_sub] at hh
  linarith

omit [DecidableEq k] in
/-- Exact normalization of the native inverse-dual mass against its
unscaled core. This is an identity of the actual physical inverse. -/
lemma comparisonMass_core (C0 C1 : Matrix k k ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    comparisonMass C0 C1 c U V = (1-c^2)*
      rTr (comparisonWeight C0 C1 U V*(core c (Uᴴ*V))⁻¹) := by
  classical
  obtain ⟨hO,_⟩ := overlap_contractions U V hU hV
  have ha : 0 < 1-c^2 := by nlinarith
  have hu := C149.ThresholdMass.core_isUnit_of_overlap_order c 1 (Uᴴ*V)
    (by simpa using ha) (by simpa using hO)
  unfold comparisonMass C149.DRE43GramCompression.gram
  rw [C149.PhysicalHS.inv_real_smul hu (inv_ne_zero ha.ne')]
  simp only [inv_inv,Matrix.mul_smul,rTr_smul]

omit [DecidableEq k] in
/-- Every actual compatible inverse-dual threshold mass has the sharp
input-independent cap. The helper is arbitrary finite and faithful; neither
a repeated spectrum nor a condition-number hypothesis is required. -/
theorem comparisonMass_le_sharp_cap (tau C0 C1 : Matrix k k ℂ)
    (htau : tau.PosDef) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (hsum : C0 + C1 = tau) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcross : Uᴴ * tau * V = 0) :
    comparisonMass C0 C1 c U V ≤ (1-c^2)*rTr tau := by
  classical
  let Q := Uᴴ*V
  have hp := endpoint_core_posDef tau htau U V hU hV hcross
  have hinv := inverse_diagonals_le_endpoint Q c (by nlinarith) hp
  have h0 := hC0.conjTranspose_mul_mul_same U
  have h1 := hC1.conjTranspose_mul_mul_same V
  have hstep : rTr (comparisonWeight C0 C1 U V*(core c Q)⁻¹) ≤
      rTr (comparisonWeight C0 C1 U V*(core 1 Q)⁻¹) := by
    rw [comparisonWeight,block_diagonal_trace,block_diagonal_trace]
    exact add_le_add (pairing_mono h0 hinv.1) (pairing_mono h1 hinv.2)
  have hD : (comparisonWeight tau tau U V-comparisonWeight C0 C1 U V).PosSemidef := by
    have h := C149.TwoEigenvalueBonus.block_diagonal_posSemidef _ _
      (hC1.conjTranspose_mul_mul_same U) (hC0.conjTranspose_mul_mul_same V)
    convert h using 1
    rw [← hsum]
    ext i j
    cases i <;> cases j <;>
      simp [comparisonWeight,fromBlocks,Matrix.mul_add,Matrix.add_mul]
  have ht := rTr_mul_nonneg hD hp.inv.posSemidef
  rw [Matrix.sub_mul,rTr_sub] at ht
  have htrace : rTr (comparisonWeight tau tau U V*(core 1 Q)⁻¹) ≤ rTr tau := by
    let W := joined U V
    let P := C149.ThresholdMass.rangeProjection W
    have hG : IsUnit (Wᴴ*W) := by rw [joined_gram U V hU hV]; exact hp.isUnit
    have hP := C149.ThresholdMass.rangeProjection_hermitian W
    have hP2 := C149.ThresholdMass.rangeProjection_idempotent W hG
    have hh := rTr_mul_nonneg htau.posSemidef (complement_projection_posSemidef hP hP2)
    have heq : rTr (tau*P)=rTr (comparisonWeight tau tau U V*(core 1 Q)⁻¹) := by
      rw [C149.ThresholdMass.rangeProjection_trace]
      rw [joined_weighted tau htau.isHermitian U V hcross,joined_gram U V hU hV]
      rfl
    simp only [Matrix.mul_sub, Matrix.mul_one, rTr_sub] at hh
    linarith
  rw [comparisonMass_core C0 C1 c hc hc1 U V hU hV]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 1-c^2)
  exact hstep.trans (le_trans (by linarith) htrace)

/-- The original physical projection mass inherits the same sharp cap. -/
theorem physical_mass_le_sharp_cap (tau C0 C1 : Matrix k k ℂ)
    (htau : tau.PosDef) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (hsum : C0 + C1 = tau) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcross : Uᴴ * tau * V = 0) :
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C0 C1*
      (C149.PhysicalHS.cqVectors c)ᴴ)*C149.ThresholdMass.rangeProjection
      (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U V)) ≤
      (1-c^2)*rTr tau := by
  rw [physical_mass_eq C0 C1 c hc hc1 U V hU hV]
  exact comparisonMass_le_sharp_cap tau C0 C1 htau hC0 hC1 hsum c hc hc1 U V hU hV hcross

/-- Integrating actual compatible threshold masses gives the universal sharp
physical rate cap. Scalar rate caps are unnecessary for this inequality. -/
theorem physicalRateOutput_le_sharp_cap (tau C0 : Matrix k k ℂ)
    (htau : tau.PosDef) (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hbeta : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ)
    (hcomp : rateMatrix F0 gamma0 * tau * rateMatrix F1 gamma1 = 0) :
    physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 ≤
      (1-c^2)*beta*rTr tau := by
  rw [physicalRateOutput_eq_comparison_integral C0 (tau-C0) c beta hc hc1]
  have hi := finite_cut_integrable gamma0 gamma1
    (fun S => comparisonMass C0 (tau-C0) c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta
  calc
    _ ≤ ∫ t in (0:ℝ)..beta, (1-c^2)*rTr tau := by
      apply intervalIntegral.integral_mono_on hbeta hi intervalIntegrable_const
      intro t ht
      exact comparisonMass_le_sharp_cap tau C0 (tau-C0) htau hC0 hC1
        (by abel) c hc hc1 _ _ (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)
        (rate_cross_zero F0 F1 gamma0 gamma1 tau hcomp t t ht.1 ht.1)
    _ = (1-c^2)*beta*rTr tau := by simp; ring

theorem physicalRateOutput_le_sharp_cap_trace_one (tau C0 : Matrix k k ℂ)
    (htau : tau.PosDef) (htr : rTr tau = 1)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hbeta : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ)
    (hcomp : rateMatrix F0 gamma0 * tau * rateMatrix F1 gamma1 = 0) :
    physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 ≤ (1-c^2)*beta := by
  simpa only [htr,mul_one] using physicalRateOutput_le_sharp_cap tau C0 htau hC0 hC1
    c beta hc hc1 hbeta F0 F1 gamma0 gamma1 hcomp

/-- The literal rate-value supremum obeys both the existing input budget
bound and the newly derived sharp saturation bound. -/
theorem profile_le_sharp_cap (tau : Matrix k k ℂ) (htau : tau.PosDef)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ≤ min xi ((1-c^2)*beta*rTr tau) := by
  have hb := halpha.trans hab
  apply le_min (profile_le_budget tau c alpha beta xi htau.posSemidef
    hc hc1 halpha hb hab hxi)
  apply csSup_le (rateValues_nonempty tau c alpha beta xi htau.posSemidef
    hc hc1 halpha hb hxi)
  rintro y ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩
  exact physicalRateOutput_le_sharp_cap tau C0 htau hF.c0_pos hF.c1_pos
    c beta hc hc1 hb F0 F1 gamma0 gamma1 hF.compatible

theorem profile_le_sharp_cap_trace_one (tau : Matrix k k ℂ)
    (htau : tau.PosDef) (htr : rTr tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ≤ min xi ((1-c^2)*beta) := by
  simpa only [htr,mul_one] using profile_le_sharp_cap tau htau c alpha beta xi
    hc hc1 halpha hab hxi

end C149.GeneralSaturation
