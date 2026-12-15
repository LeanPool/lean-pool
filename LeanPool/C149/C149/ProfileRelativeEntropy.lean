/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfileSection5
public import LeanPool.C149.C149.FixedHelperFaithful
public import LeanPool.C149.C149.UnflaggedMixture

/-! # Relative-entropy bounds from the finite helper profile -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.ProfileRelativeEntropy
open C003B C003B.QuantumEntropy C003B.PositiveTrace
open C149.PhysicalHS C149.ProfileIntegral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The source von Neumann entropy, as the literal CFC-log trace. -/
def matrixEntropy (R : Matrix n n ℂ) : ℝ := matrixCrossEntropy R R

lemma relativeEntropy_eq_cross_sub_entropy (R S : Matrix n n ℂ) :
    quantumRelEntropy R S = matrixCrossEntropy S R - matrixEntropy R := by
  simp only [quantumRelEntropy, matrixCrossEntropy, matrixEntropy, matrixLog,
    mul_sub, rTr_sub]
  ring

/-- Nonnegativity of the entropy of a faithful density is derived from the
actual spectral profile, including the density normalization. -/
theorem matrixEntropy_nonneg {R : Matrix n n ℂ} (hR : R.PosDef)
    (hTr : rTr R = 1) : 0 ≤ matrixEntropy R := by
  rw [matrixEntropy, ← densityLowProfile_integral_eq_crossEntropy hR R hTr]
  exact setIntegral_nonneg measurableSet_Ici (fun E _ =>
    (matrixLowProfile_zero_one hR.isHermitian hR.posSemidef hTr E).1)

lemma crossEntropy_nonneg {S C : Matrix n n ℂ} (hS : S.PosDef)
    (hC : C.PosSemidef) (hSTr : rTr S = 1) (hCTr : rTr C = 1) :
    0 ≤ matrixCrossEntropy S C := by
  rw [← densityLowProfile_integral_eq_crossEntropy hS C hSTr]
  exact setIntegral_nonneg measurableSet_Ici (fun E _ =>
    (matrixLowProfile_zero_one hS.isHermitian hC hCTr E).1)

lemma relativeEntropy_le_crossEntropy {R S : Matrix n n ℂ}
    (hR : R.PosDef) (hTr : rTr R = 1) :
    quantumRelEntropy R S ≤ matrixCrossEntropy S R := by
  rw [relativeEntropy_eq_cross_sub_entropy]
  exact sub_le_self _ (matrixEntropy_nonneg hR hTr)

private lemma matrixLog_half {R : Matrix n n ℂ} (hR : R.PosDef) :
    matrixLog ((1/2:ℝ) • R) =
      (Real.log (1/2:ℝ)) • (1 : Matrix n n ℂ) + matrixLog R := by
  simpa only [matrixLog, CFC.log, Algebra.algebraMap_eq_smul_one] using
    CFC.log_smul' R (by norm_num : (0:ℝ)<1/2) hR.isStrictlyPositive

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- Repetition of one helper matrix on both measured-label blocks is a
unital star algebra map. This allows exact CFC transport without an assumed
logarithm formula. -/
private def repeatHelper : Matrix k k ℂ →⋆ₐ[ℂ] Matrix (Q k) (Q k) ℂ where
  toFun H := reference H H
  map_zero' := by simp [reference]
  map_one' := by simp [reference]
  map_add' H J := by ext i j; cases i <;> cases j <;> simp [reference]
  map_mul' H J := by simp [reference, fromBlocks_multiply]
  commutes' z := by
    ext i j
    cases i <;> cases j <;> simp [reference, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal]
  map_star' H := by simp [reference, fromBlocks_conjTranspose, star_eq_conjTranspose]

omit [Nonempty k] in
private lemma matrixLog_repeat {τ : Matrix k k ℂ} (hτ : τ.IsHermitian) :
    matrixLog (reference τ τ) = reference (matrixLog τ) (matrixLog τ) := by
  have hc : Continuous (repeatHelper (k:=k)) :=
    repeatHelper.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (repeatHelper τ) := by
    change star (repeatHelper τ) = repeatHelper τ
    rw [← map_star,hτ.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc repeatHelper Real.log τ
    (τ.finite_real_spectrum.continuousOn Real.log) hc hτ.isSelfAdjoint hs).symm

omit [DecidableEq k] [Nonempty k] in
private lemma reference_pairing_repeat (C₀ C₁ H : Matrix k k ℂ) :
    rTr (reference C₀ C₁ * reference H H) = rTr ((C₀+C₁)*H) := by
  classical
  simp [reference, fromBlocks_multiply, rTr, trace_fromBlocks,
    add_mul, trace_add]

omit [DecidableEq k] [Nonempty k] in
private lemma reference_trace (C₀ C₁ : Matrix k k ℂ) :
    rTr (reference C₀ C₁) = rTr (C₀+C₁) := by
  simp [reference, rTr, trace_fromBlocks, trace_add]

omit [Nonempty k] in
/-- The exact cross entropy against the common-marginal binary maximally
mixed reference. In particular the helper entropy term depends on τ only. -/
theorem commonMarginal_crossEntropy_reference
    (τ C₀ C₁ : Matrix k k ℂ) (hτ : τ.PosDef)
    (hCτ : C₀ + C₁ = τ) (hCTr : rTr (reference C₀ C₁) = 1) :
    matrixCrossEntropy ((1/2:ℝ) • reference τ τ) (reference C₀ C₁) =
      matrixEntropy τ + Real.log 2 := by
  have hlog : matrixLog ((1/2:ℝ) • reference τ τ) =
      (Real.log (1/2:ℝ)) • (1 : Matrix (Q k) (Q k) ℂ) +
        reference (matrixLog τ) (matrixLog τ) := by
    rw [matrixLog_half (reference_posDef hτ hτ),matrixLog_repeat hτ.isHermitian]
  change -rTr (reference C₀ C₁ * matrixLog ((1/2:ℝ) • reference τ τ)) = _
  rw [hlog, mul_add, mul_smul_comm, mul_one, rTr_add, rTr_real_smul,
    hCTr, mul_one, reference_pairing_repeat, hCτ]
  have hloghalf : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  simp only [hloghalf, matrixEntropy, matrixCrossEntropy, matrixLog]
  ring

omit [Nonempty k] in
/-- The source entropy cap S(C)≤S(τ)+log 2 for faithful binary pinched
comparison states. It is proved by actual relative-entropy nonnegativity,
not supplied as a contraction or subadditivity hypothesis. -/
theorem commonMarginal_entropy_bound
    (τ C₀ C₁ : Matrix k k ℂ) (hτ : τ.PosDef)
    (hC₀ : C₀.PosDef) (hC₁ : C₁.PosDef)
    (hCτ : C₀ + C₁ = τ) (hCTr : rTr (reference C₀ C₁) = 1) :
    matrixEntropy (reference C₀ C₁) ≤ matrixEntropy τ+Real.log 2 := by
  let Ω : Matrix (Q k) (Q k) ℂ := (1/2:ℝ) • reference τ τ
  have hΩ : Ω.PosDef := (reference_posDef hτ hτ).smul (by norm_num)
  have hΩTr : rTr Ω = 1 := by
    have hτTr : rTr τ = 1 := by simpa [reference_trace,hCτ] using hCTr
    norm_num [Ω, rTr_real_smul, reference_trace, rTr_add,hτTr]
  have hdiff : rTr (reference C₀ C₁-Ω)=0 := by
    rw [rTr_sub,hCTr,hΩTr]
    ring
  have hD := faithful_equal_trace_entropy_nonneg hΩ
    (reference_posDef hC₀ hC₁) hdiff
  rw [relativeEntropy_eq_cross_sub_entropy] at hD
  have hcross := commonMarginal_crossEntropy_reference τ C₀ C₁ hτ hCτ hCTr
  change matrixCrossEntropy Ω (reference C₀ C₁) = _ at hcross
  rw [hcross] at hD
  linarith

/-- Source coefficient b_K(c), with its ratio parameter K=M/m explicitly
separated from the two spectral bounds. -/
def boundaryCoefficient (c K : ℝ) : ℝ :=
  (1-c^2)/(1-c^2*((K-1)/(K+1))^2)

lemma boundaryCoefficient_eq (c m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    boundaryCoefficient c (M/m) = (1-c^2)/(1-c^2*((M-m)/(M+m))^2) := by
  have hsum : M+m ≠ 0 := ne_of_gt (by linarith : 0<M+m)
  have he : (M/m-1)/(M/m+1) = (M-m)/(M+m) := by
    field_simp [ne_of_gt hm,hsum]
  rw [boundaryCoefficient,he]

lemma profileRHS_mono (b E0 X Y : ℝ) (hb : 0 ≤ b) (hE0 : 0 < E0)
    (hX : 0 ≤ X) (hXY : X ≤ Y) :
    b*X+4*b*Real.log (1+X/E0) ≤ b*Y+4*b*Real.log (1+Y/E0) := by
  have h1 : 0 < 1+X/E0 := by positivity
  have hratio : 1+X/E0 ≤ 1+Y/E0 := by gcongr
  have hlog := Real.log_le_log h1 hratio
  have hlinear := mul_le_mul_of_nonneg_left hXY hb
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*b by positivity)
  linarith

/-- The explicit source C_* from DRE24 (1.3). -/
def remainderConstant (c m M L0 : ℝ) : ℝ :=
  L0+(8*c^2/((1-c^2)*(M+m)))*Real.exp (-L0)*(L0^3+4*L0^2+8*L0+8)+
    (1-c)⁻¹*(1/L0+1/(2*L0^2))

private lemma coefficient_nonneg (c m M : ℝ)
    (hc : 0 < c) (hc1 : c < 1) (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ boundaryCoefficient c (M/m) := by
  rw [boundaryCoefficient_eq c m M hm hmM]
  have ha : 0 < 1-c^2 := by nlinarith
  have hsum : 0 < M+m := by linarith
  have hr0 : 0 ≤ (M-m)/(M+m) := div_nonneg (sub_nonneg.mpr hmM) hsum.le
  have hr1 : (M-m)/(M+m) < 1 := (div_lt_iff₀ hsum).2 (by linarith)
  have hd : 0 < 1-c^2*((M-m)/(M+m))^2 := by
    nlinarith [sq_nonneg c, sq_nonneg ((M-m)/(M+m))]
  exact div_nonneg ha.le hd.le

/-- DRE24 (1.4) on the faithful binary pinched, common-marginal, trace-one
input domain. The input and output divergences are actual CFC-log Umegaki
quantities. The entropy cap and coefficient specialization are discharged. -/
theorem pinched_relative_entropy_converse_1_4
    (c m M L0 : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (hL0 : 10 ≤ L0)
    (hE0 : 0 < C149.thresholdEnergy L0)
    (τ A B C₀ C₁ : Matrix k k ℂ)
    (hτ : τ.PosDef) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosDef) (hC₁ : C₁.PosDef)
    (hSτ : A + B = τ) (hCτ : C₀ + C₁ = τ)
    (hSTr : rTr (reference A B) = 1) (hCTr : rTr (reference C₀ C₁) = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ τ)
    (hhi : τ ≤ (M : ℂ) • (1 : Matrix k k ℂ))
    (hcut : Real.exp (-L0) * L0 ^ 3 < m / 2) :
    let b := boundaryCoefficient c (M/m)
    let Hstar := matrixEntropy τ+Real.log 2
    let S := reference A B
    let C := reference C₀ C₁
    let Z := cqVectors (k:=k) c
    let Din := quantumRelEntropy C S
    quantumRelEntropy (Z*C*Zᴴ) (Z*S*Zᴴ) ≤
      b*(Din+Hstar)+4*b*Real.log (1+(Din+Hstar)/C149.thresholdEnergy L0)+
        remainderConstant c m M L0 := by
  intro b Hstar S C Z Din
  have hS : S.PosDef := reference_posDef hA hB
  have hC : C.PosDef := reference_posDef hC₀ hC₁
  have hR : (Z*C*Zᴴ).PosDef := cqOutput_posDef hC hc.le hc1
  have hRTr : rTr (Z*C*Zᴴ)=1 := by
    unfold rTr
    rw [cq_pinched_trace C₀ C₁ hc.le hc1]
    exact hCTr
  let X := matrixCrossEntropy S C
  have hX : 0 ≤ X := crossEntropy_nonneg hS hC.posSemidef hSTr hCTr
  have hcap : matrixEntropy C ≤ Hstar :=
    commonMarginal_entropy_bound τ C₀ C₁ hτ hC₀ hC₁ hCτ hCTr
  have hXin : X ≤ Din+Hstar := by
    have he := relativeEntropy_eq_cross_sub_entropy C S
    change Din = X-matrixEntropy C at he
    linarith
  have hb : 0 ≤ b := coefficient_nonneg c m M hc hc1 hm hmM
  have hmono := profileRHS_mono b (C149.thresholdEnergy L0) X (Din+Hstar)
    hb hE0 hX hXin
  have hcross := C149.ProfileSection5.physical_integrated_profile_5_5
    c m M L0 hc hc1 hm hmM hL0 hE0 A B C₀ C₁
    hA hB hC₀.posSemidef hC₁.posSemidef hSTr hCTr
    (by simpa only [hSτ] using hlo) (by simpa only [hSτ] using hhi) hcut
  change matrixCrossEntropy (Z*S*Zᴴ) (Z*C*Zᴴ) ≤
    ((1-c^2)/(1-c^2*((M-m)/(M+m))^2))*X+
    4*((1-c^2)/(1-c^2*((M-m)/(M+m))^2))*Real.log
      (1+X/C149.thresholdEnergy L0)+remainderConstant c m M L0 at hcross
  rw [← boundaryCoefficient_eq c m M hm hmM] at hcross
  calc
    quantumRelEntropy (Z*C*Zᴴ) (Z*S*Zᴴ) ≤
        matrixCrossEntropy (Z*S*Zᴴ) (Z*C*Zᴴ) := relativeEntropy_le_crossEntropy hR hRTr
    _ ≤ b*X+4*b*Real.log (1+X/C149.thresholdEnergy L0)+
        remainderConstant c m M L0 := hcross
    _ ≤ _ := by linarith

omit [DecidableEq k] [Nonempty k] in
private lemma physicalLabelBlock_trace (R : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) :
    rTr (reference (physicalLabelBlock R 0) (physicalLabelBlock R 1)) = rTr R := by
  classical
  have he := physicalPinch_coordinates R
  have ht := congrArg Matrix.trace he
  rw [labelReindex_trace,C003B.BinaryPinchDPI.trace_binaryPinch] at ht
  exact congrArg Complex.re ht

/-- DRE24 (1.4) for arbitrary coherent faithful physical inputs with a
common finite helper marginal. Both normalization and the pinching decrease
of input relative entropy are explicit; channel outputs are unchanged by the
accepted coordinate identity. Singular supported inputs are a separate limit
bridge and are not asserted here. -/
theorem faithful_relative_entropy_converse_1_4
    (c m M L0 : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (hL0 : 10 ≤ L0)
    (hE0 : 0 < C149.thresholdEnergy L0)
    (τ : Matrix k k ℂ) (R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ)
    (hτ : τ.PosDef) (hR : R.PosDef) (hS : S.PosDef)
    (hRτ : TracialBinaryCQ.helperMarginal R = τ)
    (hSτ : TracialBinaryCQ.helperMarginal S = τ)
    (hRTr : rTr R = 1) (hSTr : rTr S = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ τ)
    (hhi : τ ≤ (M : ℂ) • (1 : Matrix k k ℂ))
    (hcut : Real.exp (-L0) * L0 ^ 3 < m / 2) :
    let b := boundaryCoefficient c (M/m)
    let Hstar := matrixEntropy τ+Real.log 2
    let Din := quantumRelEntropy R S
    quantumRelEntropy
      (TracialBinaryCQ.binaryCQAction physicalPureZero (physicalPureOne c) R)
      (TracialBinaryCQ.binaryCQAction physicalPureZero (physicalPureOne c) S) ≤
      b*(Din+Hstar)+4*b*Real.log (1+(Din+Hstar)/C149.thresholdEnergy L0)+
        remainderConstant c m M L0 := by
  intro b Hstar Din
  let A := physicalLabelBlock S 0
  let B := physicalLabelBlock S 1
  let C₀ := physicalLabelBlock R 0
  let C₁ := physicalLabelBlock R 1
  have hA : A.PosDef := physicalLabelBlock_posDef hS 0
  have hB : B.PosDef := physicalLabelBlock_posDef hS 1
  have hC₀ : C₀.PosDef := physicalLabelBlock_posDef hR 0
  have hC₁ : C₁.PosDef := physicalLabelBlock_posDef hR 1
  have hsumS : A+B=τ := (physicalLabelBlock_sum S).trans hSτ
  have hsumR : C₀+C₁=τ := (physicalLabelBlock_sum R).trans hRτ
  have hstr : rTr (reference A B)=1 := (physicalLabelBlock_trace S).trans hSTr
  have hctr : rTr (reference C₀ C₁)=1 := (physicalLabelBlock_trace R).trans hRTr
  have hpin := pinched_relative_entropy_converse_1_4 c m M L0 hc hc1 hm hmM
    hL0 hE0 τ A B C₀ C₁ hτ hA hB hC₀ hC₁ hsumS hsumR hstr hctr hlo hhi hcut
  dsimp only at hpin
  rw [← labelReindex_quantumRelEntropy
      (cqOutput_posDef (reference_posDef hC₀ hC₁) hc.le hc1).isHermitian
      (cqOutput_posDef (reference_posDef hA hB) hc.le hc1).isHermitian,
    physicalCQ_coordinates R hc.le hc1,physicalCQ_coordinates S hc.le hc1] at hpin
  let Dpin := quantumRelEntropy (reference C₀ C₁) (reference A B)
  have hDpin : Dpin ≤ Din := by
    change quantumRelEntropy (reference C₀ C₁) (reference A B) ≤ quantumRelEntropy R S
    rw [← labelReindex_quantumRelEntropy
      (reference_posDef hC₀ hC₁).isHermitian (reference_posDef hA hB).isHermitian]
    rw [physicalPinch_coordinates,physicalPinch_coordinates]
    exact C003B.BinaryPinchDPI.quantumRelEntropy_binaryPinch_le R S hR hS
  have hDnonneg : 0 ≤ Dpin := faithful_equal_trace_entropy_nonneg
    (reference_posDef hA hB) (reference_posDef hC₀ hC₁)
    (reference_trace_eq_of_sum (hsumR.trans hsumS.symm))
  have hτTr : rTr τ=1 := by simpa only [reference_trace,hsumS] using hstr
  have hHnonneg : 0 ≤ Hstar := add_nonneg (matrixEntropy_nonneg hτ hτTr)
    (Real.log_nonneg (by norm_num))
  have hmono := profileRHS_mono b (C149.thresholdEnergy L0) (Dpin+Hstar) (Din+Hstar)
    (coefficient_nonneg c m M hc hc1 hm hmM) hE0
    (add_nonneg hDnonneg hHnonneg) (by linarith)
  exact hpin.trans (by linarith)


end C149.ProfileRelativeEntropy
