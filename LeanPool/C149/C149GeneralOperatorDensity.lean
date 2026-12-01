/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import LeanPool.C149.C149GeneralActiveRates

/-! The two literal ambient inverse-Gram operators in equations Q and Bi.
All frames are complex and may have empty column types. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.GeneralOperatorDensity
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43GramCompression
open C149.GeneralActiveRates C149.GeneralRateProfile

variable {H : Type*} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
/-- Nondegeneracy uses arbitrary complex comparison tests and therefore proves
an operator equality rather than only equality of one physical trace. -/
theorem eq_of_real_trace_pairing (A B : Matrix H H ℂ)
    (h : ∀ C : Matrix H H ℂ, rTr (C*A)=rTr (C*B)) : A=B := by
  classical
  ext i j
  have hr := h (Matrix.single j i (1:ℂ))
  have hi := h (Matrix.single j i Complex.I)
  simp only [rTr,Matrix.trace_single_mul,smul_eq_mul,one_mul] at hr
  simp only [rTr,Matrix.trace_single_mul,smul_eq_mul,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub] at hi
  exact Complex.ext hr (neg_injective hi)

/-- Pair a matrix `A` with `C` by the real-linear functional that takes the real trace of `C *
A`. -/
def tracePairing (C : Matrix H H ℂ) : (Matrix H H ℂ) →ₗ[ℝ] ℝ where
  toFun A := rTr (C*A)
  map_add' A B := by simp only [Matrix.mul_add,rTr_add]
  map_smul' r A := by simp only [Matrix.mul_smul,rTr_smul,RingHom.id_apply,smul_eq_mul]

theorem tracePairing_integral (C : Matrix H H ℂ) (f : ℝ → Matrix H H ℂ)
    (u v : ℝ) (hf : IntervalIntegrable f volume u v) :
    rTr (C*(∫ t in u..v, f t))=∫ t in u..v, rTr (C*f t) := by
  exact ((tracePairing C).toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

/-- Finite threshold functions are matrix Bochner integrable. -/
theorem matrix_finite_cut_integrable (gamma0 gamma1 : H → ℝ)
    (Phi : Finset H × Finset H → Matrix H H ℂ) (u v : ℝ) :
    IntervalIntegrable (fun t => Phi (rateCut gamma0 t,rateCut gamma1 t)) volume u v := by
  have hm := (measurable_of_finite Phi).comp
    ((rateCut_measurable gamma0).prodMk (rateCut_measurable gamma1))
  obtain ⟨M,hM⟩ := (Set.finite_range (fun S : Finset H × Finset H => ‖Phi S‖)).bddAbove
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_uIoc]) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => hM (Set.mem_range_self _)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Literal label-zero inverse of Q, lifted into the ambient helper space. -/
def labelDensity0 (c : ℝ) (U : Matrix H I ℂ) (V : Matrix H J ℂ) : Matrix H H ℂ :=
  U*((gram c (Uᴴ*V))⁻¹).toBlocks₁₁*Uᴴ

/-- Literal label-one inverse of the same Q, lifted into the ambient space. -/
def labelDensity1 (c : ℝ) (U : Matrix H I ℂ) (V : Matrix H J ℂ) : Matrix H H ℂ :=
  V*((gram c (Uᴴ*V))⁻¹).toBlocks₂₂*Vᴴ

omit [DecidableEq H] [DecidableEq I] in
theorem frame_trace_cycle (C : Matrix H H ℂ)
    (F : Matrix H I ℂ) (B : Matrix I I ℂ) :
    rTr ((Fᴴ*C*F)*B)=rTr (C*(F*B*Fᴴ)) := by
  calc
    _ = rTr (Fᴴ*(C*F*B)) := by simp only [Matrix.mul_assoc]
    _ = rTr ((C*F*B)*Fᴴ) := rTr_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

omit [DecidableEq H] in
theorem comparisonMass_eq_traced_densities (C0 C1 : Matrix H H ℂ)
    (c : ℝ) (U : Matrix H I ℂ) (V : Matrix H J ℂ) :
    comparisonMass C0 C1 c U V =
      rTr (C0*labelDensity0 c U V)+rTr (C1*labelDensity1 c U V) := by
  let Q := (gram c (Uᴴ*V))⁻¹
  change rTr (comparisonWeight C0 C1 U V*Q)=_
  rw [← Matrix.fromBlocks_toBlocks Q]
  simp only [comparisonWeight,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,add_zero,zero_add,rTr_fromBlocks]
  change rTr ((Uᴴ*C0*U)*Q.toBlocks₁₁)+rTr ((Vᴴ*C1*V)*Q.toBlocks₂₂)=_
  rw [frame_trace_cycle C0 U Q.toBlocks₁₁,frame_trace_cycle C1 V Q.toBlocks₂₂]
  rfl

omit [Fintype H] [DecidableEq H] in
theorem lift_scaled_order (c : ℝ) (ha : 0 < 1 - c ^ 2)
  (F : Matrix H I ℂ) (B : Matrix I I ℂ)
    (lo : (1 : Matrix I I ℂ) ≤ B)
    (hi : B ≤ (1 - c ^ 2)⁻¹ • (1 : Matrix I I ℂ)) :
    (1-c^2) • (F*Fᴴ) ≤ F*((1-c^2) • B)*Fᴴ ∧
    F*((1-c^2) • B)*Fᴴ ≤ F*Fᴴ := by
  constructor
  · apply Matrix.le_iff.mpr
    have hh := ((Matrix.le_iff.mp lo).smul ha.le).mul_mul_conjTranspose_same F
    convert hh using 1
    simp only [smul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_one]
  · apply Matrix.le_iff.mpr
    have hh := ((Matrix.le_iff.mp hi).smul ha.le).mul_mul_conjTranspose_same F
    convert hh using 1
    simp only [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,
        Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

omit [DecidableEq H] in
/-- Schur bounds require ordinary isometry only, with no weighted
orthogonality or nonempty-frame assumption. -/
theorem labelDensity_bounds (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (1-c^2) • (U*Uᴴ) ≤ labelDensity0 c U V ∧
      labelDensity0 c U V ≤ U*Uᴴ ∧
      (1-c^2) • (V*Vᴴ) ≤ labelDensity1 c U V ∧
      labelDensity1 c U V ≤ V*Vᴴ := by
  let S := Uᴴ*V
  have hc2 : c^2<1 := by nlinarith
  have ha : 0<1-c^2 := sub_pos.mpr hc2
  obtain ⟨h0,h1⟩ := overlap_contractions U V hU hV
  have hd : 0<1-c^2*(1:ℝ)^2 := by simpa using ha
  obtain ⟨d0,d1⟩ := C149.TwoEigenvalueBonus.dualGram_inverse_diagonals S c 1 hc2 hd
    (by simpa only [one_pow,one_smul] using h0)
    (by simpa only [one_pow,one_smul] using h1)
  have g0 := C149.TwoEigenvalueBonus.schur_bounds (S*Sᴴ) c 1
    (Matrix.posSemidef_self_mul_conjTranspose S)
    (by simpa only [one_pow,one_smul] using h0) hd
  have g1 := C149.TwoEigenvalueBonus.schur_bounds (Sᴴ*S) c 1
    (Matrix.posSemidef_conjTranspose_mul_self S)
    (by simpa only [one_pow,one_smul] using h1) hd
  have b0 := lift_scaled_order c ha U ((1:Matrix I I ℂ)-c^2 • (S*Sᴴ))⁻¹ g0.2.1
    (by simpa only [one_pow,mul_one] using g0.2.2)
  have b1 := lift_scaled_order c ha V ((1:Matrix J J ℂ)-c^2 • (Sᴴ*S))⁻¹ g1.2.1
    (by simpa only [one_pow,mul_one] using g1.2.2)
  change _ ≤ U*((gram c S)⁻¹).toBlocks₁₁*Uᴴ ∧
    U*((gram c S)⁻¹).toBlocks₁₁*Uᴴ≤_ ∧
    _≤V*((gram c S)⁻¹).toBlocks₂₂*Vᴴ ∧ V*((gram c S)⁻¹).toBlocks₂₂*Vᴴ≤_
  rw [show gram c S=C149.TwoEigenvalueBonus.dualGram c S from rfl,d0,d1]
  exact ⟨b0.1,b0.2,b1.1,b1.2⟩

end C149.GeneralOperatorDensity
