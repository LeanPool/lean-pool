/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DualGram
public import LeanPool.C149.C149.TwoEigenvalueGeometricWrapper

/-! # Sharp bonus bounds for two-eigenvalue helpers

Bounds for the overlap and the bonus operator of weighted complementary frames,
including the repeated-spectrum helper used in the source.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.TwoEigenvalueBonus

variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

/-- Complement of the range projector of an orthonormal rectangular frame.
There is no nonempty-index premise. -/
theorem frame_complement_posSemidef (W : Matrix k J ℂ) (hW : Wᴴ * W = 1) :
    ((1 : Matrix k k ℂ) - W * Wᴴ).PosSemidef := by
  let P := (1 : Matrix k k ℂ) - W * Wᴴ
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by
    dsimp [P]
    simp only [mul_sub, sub_mul, one_mul, mul_one]
    have hh : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
      calc
        W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * Wᴴ := by rw [hW]; simp
    rw [hh]
    abel
  simpa only [hP, hPP] using Matrix.posSemidef_conjTranspose_mul_self P

/-- The centered two-eigenvalue helper is a scaled Hermitian involution. -/
theorem centered_square (tau : Matrix k k ℂ) (m M : ℝ)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ)) :
    ((2:ℝ) • tau - (M+m) • (1 : Matrix k k ℂ)) *
        ((2:ℝ) • tau - (M+m) • (1 : Matrix k k ℂ)) =
      (M-m)^2 • (1 : Matrix k k ℂ) := by
  simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_one, Matrix.one_mul, hpoly, smul_sub]
  module

omit [Fintype I] in
/-- Sharp weighted-orthogonality angle bound, proved directly as a positive
residual. Full complementarity is not needed for this estimate. -/
theorem overlap_order_of_weighted_orthogonality
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m M : ℝ) (hs : M + m ≠ 0)
    (hTau : tau.IsHermitian) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hCross : Fᴴ * tau * W = 0)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ)) :
    (Fᴴ * W) * (Fᴴ * W)ᴴ ≤ ((M-m)/(M+m))^2 • (1 : Matrix I I ℂ) := by
  let E : Matrix k k ℂ := (2:ℝ) • tau - (M+m) • (1 : Matrix k k ℂ)
  have hE : Eᴴ = E := by simp [E, hTau.eq]
  have hEE : E * E = (M-m)^2 • (1 : Matrix k k ℂ) := centered_square tau m M hpoly
  have hEW : Fᴴ * E * W = -((M+m) • (Fᴴ * W)) := by
    calc
      Fᴴ * E * W = (2:ℝ) • (Fᴴ*tau*W) - (M+m) • (Fᴴ*W) := by
        simp [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hCross]; simp
  have hterm : (E*F)ᴴ * (W*Wᴴ) * (E*F) =
      (M+m)^2 • ((Fᴴ*W) * (Fᴴ*W)ᴴ) := by
    calc
      (E*F)ᴴ * (W*Wᴴ) * (E*F) = (Fᴴ*E*W) * (Fᴴ*E*W)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hE, Matrix.mul_assoc]
      _ = _ := by rw [hEW]; simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have hmain : (E*F)ᴴ * (E*F) = (M-m)^2 • (1 : Matrix I I ℂ) := by
    calc
      (E*F)ᴴ * (E*F) = Fᴴ * (E*E) * F := by
        simp only [conjTranspose_mul, hE, Matrix.mul_assoc]
      _ = _ := by rw [hEE]; simp [Matrix.mul_smul, Matrix.smul_mul, hF]
  have hp := (frame_complement_posSemidef W hW).conjTranspose_mul_mul_same (E*F)
  have hres : (E*F)ᴴ * (1-W*Wᴴ) * (E*F) =
      (M-m)^2 • (1 : Matrix I I ℂ) - (M+m)^2 • ((Fᴴ*W)*(Fᴴ*W)ᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmain, hterm]
  rw [hres] at hp
  have hscaled := hp.smul (inv_nonneg.mpr (sq_nonneg (M+m)))
  have hr : ((M+m)^2)⁻¹ * (M-m)^2 = ((M-m)/(M+m))^2 := by
    field_simp
  apply Matrix.le_iff.mpr
  simpa only [smul_sub, smul_smul, hr, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_smul]
    using hscaled

/-- Both rectangular overlap products obey the common sharp bound. -/
theorem overlap_orders
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m M : ℝ) (hs : M + m ≠ 0)
    (hTau : tau.IsHermitian) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hCross : Fᴴ * tau * W = 0)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ)) :
    (Fᴴ*W)*(Fᴴ*W)ᴴ ≤ ((M-m)/(M+m))^2 • (1 : Matrix I I ℂ) ∧
      (Fᴴ*W)ᴴ*(Fᴴ*W) ≤ ((M-m)/(M+m))^2 • (1 : Matrix J J ℂ) := by
  have hReverse : Wᴴ * tau * F = 0 := by
    have hh := congrArg Matrix.conjTranspose hCross
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hTau.eq,
      conjTranspose_zero, Matrix.mul_assoc] using hh
  refine ⟨overlap_order_of_weighted_orthogonality tau F W m M hs hTau hF hW hCross hpoly, ?_⟩
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    overlap_order_of_weighted_orthogonality tau W F m M hs hTau hW hF hReverse hpoly

/-- The actual scaled inverse-dual Gram. -/
def dualGram (c : ℝ) (S : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  (1-c^2)⁻¹ • C149.DualGram.core c S

/-- Keep the label diagonal of an arbitrary joined matrix. -/
def labelPinch (B : Matrix (I ⊕ J) (I ⊕ J) ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂

/-- Source bonus operator D, distinct from the scalar trace bonus. -/
def bonusOperator (c : ℝ) (S : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  labelPinch ((dualGram c S)⁻¹) - (1-c^2) • 1

/-- Schur positivity and the sharp inverse upper bound from an overlap bound. -/
theorem schur_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (c r : ℝ) (hB : B.PosSemidef)
    (hBr : B ≤ r ^ 2 • (1 : Matrix n n ℂ)) (hd : 0 < 1 - c ^ 2 * r ^ 2) :
    (1-c^2 • B).PosDef ∧
      (1 : Matrix n n ℂ) ≤ (1-c^2 • B)⁻¹ ∧
      (1-c^2 • B)⁻¹ ≤ (1-c^2*r^2)⁻¹ • (1 : Matrix n n ℂ) := by
  have hlo : (1-c^2*r^2) • (1 : Matrix n n ℂ) ≤ 1-c^2 • B := by
    apply Matrix.le_iff.mpr
    have hh := (Matrix.le_iff.mp hBr).smul (sq_nonneg c)
    convert hh using 1
    module
  have hp : (1-c^2 • B).PosDef := by
    have hh := (Matrix.PosDef.one.smul hd).add_posSemidef (Matrix.le_iff.mp hlo)
    convert hh using 1
    abel
  have hhi : 1-c^2 • B ≤ (1 : Matrix n n ℂ) := by
    apply Matrix.le_iff.mpr
    simpa only [sub_sub_cancel] using hB.smul (sq_nonneg c)
  refine ⟨hp, ?_, (C149.DualGram.schur_lower_inverse_bound _ _ hd hlo).2⟩
  simpa only [inv_one] using C149.PhysicalHS.inverse_order hp hhi

/-- Commutation with a matrix passes to its nonsingular inverse, proved by
unit cancellation rather than an assumed spectral decomposition. -/
theorem commute_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (H A : Matrix n n ℂ) (hA : IsUnit A) (hHA : H * A = A * H) :
    H*A⁻¹ = A⁻¹*H := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hA
  calc
    H*A⁻¹ = (A⁻¹*A)*(H*A⁻¹) := by rw [Matrix.nonsing_inv_mul A hd]; simp
    _ = A⁻¹*(A*H)*A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹*(H*A)*A⁻¹ := by rw [hHA]
    _ = A⁻¹*H := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hd, Matrix.mul_one]

/-- One label's sharp affine Schur bonus is PSD, bounded, and commutes
with its actual weighted compression whenever the overlap does. -/
theorem one_label_bonus {n : Type*} [Fintype n] [DecidableEq n]
    (H B : Matrix n n ℂ) (c r : ℝ) (hc : c ^ 2 < 1)
    (hB : B.PosSemidef) (hBr : B ≤ r ^ 2 • (1 : Matrix n n ℂ))
    (hd : 0 < 1 - c ^ 2 * r ^ 2) (hHB : H * B = B * H) :
    ((1-c^2) • (1-c^2 • B)⁻¹ - (1-c^2) • (1 : Matrix n n ℂ)).PosSemidef ∧
      (1-c^2) • (1-c^2 • B)⁻¹ - (1-c^2) • (1 : Matrix n n ℂ) ≤
        ((1-c^2)/(1-c^2*r^2)-(1-c^2)) • (1 : Matrix n n ℂ) ∧
      H * ((1-c^2) • (1-c^2 • B)⁻¹ - (1-c^2) • (1 : Matrix n n ℂ)) =
        ((1-c^2) • (1-c^2 • B)⁻¹ - (1-c^2) • (1 : Matrix n n ℂ))*H := by
  obtain ⟨hp, hlo, hhi⟩ := schur_bounds B c r hB hBr hd
  have ha : 0 ≤ 1-c^2 := le_of_lt (sub_pos.mpr hc)
  have hpos := (Matrix.le_iff.mp hlo).smul ha
  have hbound := (Matrix.le_iff.mp hhi).smul ha
  have hHS : H*(1-c^2 • B) = (1-c^2 • B)*H := by
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hHB]
  have hinv := commute_inverse H (1-c^2 • B) hp.isUnit hHS
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_sub] using hpos
  · apply Matrix.le_iff.mpr
    convert hbound using 1
    module
  · simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hinv]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The block diagonal of positive semidefinite matrices is positive semidefinite. -/
theorem block_diagonal_posSemidef [Finite I] [Finite J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  let fintypeI := Fintype.ofFinite I
  let fintypeJ := Fintype.ofFinite J
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · simp [Matrix.IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hB.isHermitian.eq]
  · intro x
    have ha := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hb := hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    convert add_nonneg ha hb using 1
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks, Function.comp_def, Finset.mul_sum]

omit [Fintype I] [Fintype J] in
/-- Scalar helper bounds survive compression into both label frames. -/
theorem weighted_label_bounds [Finite I] [Finite J]
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ) (m M : ℝ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hlo : m • (1 : Matrix k k ℂ) ≤ tau) (hhi : tau ≤ M • (1 : Matrix k k ℂ)) :
    m • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) ≤ fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W) ∧
      fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W) ≤ M • 1 := by
  have lowF := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same F
  have lowW := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same W
  have highF := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same F
  have highW := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same W
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hF, hW] at lowF lowW highF highW
  constructor
  · apply Matrix.le_iff.mpr
    have hh := block_diagonal_posSemidef _ _ lowF lowW
    convert hh using 1
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  · apply Matrix.le_iff.mpr
    have hh := block_diagonal_posSemidef _ _ highF highW
    convert hh using 1
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Exact scaled inverse diagonals. The source parameter a is 1-c^2. -/
theorem dualGram_inverse_diagonals (S : Matrix I J ℂ) (c r : ℝ)
    (hc : c ^ 2 < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (h₀ : S * Sᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (h₁ : Sᴴ * S ≤ r ^ 2 • (1 : Matrix J J ℂ)) :
    ((dualGram c S)⁻¹).toBlocks₁₁ = (1-c^2) • (1-c^2 • (S*Sᴴ))⁻¹ ∧
      ((dualGram c S)⁻¹).toBlocks₂₂ = (1-c^2) • (1-c^2 • (Sᴴ*S))⁻¹ := by
  have hp₀ := (schur_bounds (S*Sᴴ) c r (Matrix.posSemidef_self_mul_conjTranspose S) h₀ hd).1
  have hp₁ := (schur_bounds (Sᴴ*S) c r (Matrix.posSemidef_conjTranspose_mul_self S) h₁ hd).1
  have hu : IsUnit (C149.DualGram.core c S) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hp₀.isUnit
    simpa [C149.DualGram.core, Matrix.det_fromBlocks_one₁₁,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two] using hdet
  rw [dualGram, C149.PhysicalHS.inv_real_smul hu (inv_ne_zero (sub_pos.mpr hc).ne'), inv_inv]
  constructor
  · rw [show ((1-c^2) • (C149.DualGram.core c S)⁻¹).toBlocks₁₁ =
        (1-c^2) • ((C149.DualGram.core c S)⁻¹).toBlocks₁₁ from rfl,
      C149.DualGram.core_inverse_upper c S hp₀.isUnit]
  · rw [show ((1-c^2) • (C149.DualGram.core c S)⁻¹).toBlocks₂₂ =
        (1-c^2) • ((C149.DualGram.core c S)⁻¹).toBlocks₂₂ from rfl,
      C149.DualGram.core_inverse_lower c S hp₁.isUnit]

/-- Full sharp bonus bounds and commutation, conditional only on the actual
overlap products and their derived geometric commutators. -/
theorem bonus_bounds_and_commutation
    (H : Matrix I I ℂ) (L : Matrix J J ℂ) (S : Matrix I J ℂ) (c r : ℝ)
    (hc : c ^ 2 < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (h₀ : S * Sᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (h₁ : Sᴴ * S ≤ r ^ 2 • (1 : Matrix J J ℂ))
    (hH : H * (S * Sᴴ) = (S * Sᴴ) * H) (hL : L * (Sᴴ * S) = (Sᴴ * S) * L) :
    (bonusOperator c S).PosSemidef ∧
      bonusOperator c S ≤ ((1-c^2)/(1-c^2*r^2)-(1-c^2)) • 1 ∧
      fromBlocks H 0 0 L * bonusOperator c S = bonusOperator c S * fromBlocks H 0 0 L := by
  obtain ⟨hdiag₀,hdiag₁⟩ := dualGram_inverse_diagonals S c r hc hd h₀ h₁
  let D₀ := (1-c^2) • (1-c^2 • (S*Sᴴ))⁻¹ - (1-c^2) • (1 : Matrix I I ℂ)
  let D₁ := (1-c^2) • (1-c^2 • (Sᴴ*S))⁻¹ - (1-c^2) • (1 : Matrix J J ℂ)
  have hD : bonusOperator c S = fromBlocks D₀ 0 0 D₁ := by
    simp only [bonusOperator, labelPinch, hdiag₀, hdiag₁]
    ext i j
    cases i <;> cases j <;> simp [D₀, D₁, Matrix.fromBlocks, Matrix.one_apply]
  obtain ⟨hp₀,hb₀,hc₀⟩ := one_label_bonus H (S*Sᴴ) c r hc
    (Matrix.posSemidef_self_mul_conjTranspose S) h₀ hd hH
  obtain ⟨hp₁,hb₁,hc₁⟩ := one_label_bonus L (Sᴴ*S) c r hc
    (Matrix.posSemidef_conjTranspose_mul_self S) h₁ hd hL
  rw [hD]
  refine ⟨block_diagonal_posSemidef D₀ D₁ hp₀ hp₁, ?_, ?_⟩
  · apply Matrix.le_iff.mpr
    have hh := block_diagonal_posSemidef _ _ (Matrix.le_iff.mp hb₀) (Matrix.le_iff.mp hb₁)
    convert hh using 1
    ext i j
    cases i <;> cases j <;> simp [D₀, D₁, Matrix.fromBlocks, Matrix.one_apply]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show H*D₀ = D₀*H from hc₀, show L*D₁ = D₁*L from hc₁]

/-- Native Lemma43.3's sharp full-bonus assertions from actual full weighted
complementary frames; no comparison-commutation premise occurs. -/
theorem bonus_of_actual_two_eigenvalue_complement
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m M c : ℝ) (hm : 0 < m) (hmM : m < M) (hc : 0 ≤ c) (hc1 : c < 1)
    (hTau : tau.PosDef) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : C149.TwoEigenvalueGeometricWrapper.FullWeightedComplement tau F W)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ)) :
    (bonusOperator c (Fᴴ*W)).PosSemidef ∧
      bonusOperator c (Fᴴ*W) ≤
        ((1-c^2)/(1-c^2*((M-m)/(M+m))^2)-(1-c^2)) • 1 ∧
      fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W) * bonusOperator c (Fᴴ*W) =
        bonusOperator c (Fᴴ*W) * fromBlocks (Fᴴ*tau*F) 0 0 (Wᴴ*tau*W) := by
  have hs : 0 < M+m := by linarith
  have hr0 : 0 ≤ (M-m)/(M+m) := le_of_lt (div_pos (sub_pos.mpr hmM) hs)
  have hr1 : (M-m)/(M+m) < 1 := (div_lt_one hs).mpr (by linarith)
  have hc2 : c^2 < 1 := by nlinarith
  have hr2 : ((M-m)/(M+m))^2 < 1 := by nlinarith
  have hd : 0 < 1-c^2*((M-m)/(M+m))^2 := by
    have hprod : c^2*((M-m)/(M+m))^2 < 1 := by
      nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ((M-m)/(M+m))),
        mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hr2.le)]
    linarith
  have hCross := C149.TwoEigenvalueGeometricWrapper.weighted_orthogonality_of_complement
    tau F W hComp
  obtain ⟨h₀,h₁⟩ := overlap_orders tau F W m M hs.ne' hTau.isHermitian hF hW hCross hpoly
  obtain ⟨_,_,hH,hL⟩ := C149.TwoEigenvalueGeometricWrapper.commuting_overlaps_of_actual_complement
    tau F W m M hm hmM hTau hF hW hComp hpoly
  exact bonus_bounds_and_commutation (Fᴴ*tau*F) (Wᴴ*tau*W) (Fᴴ*W) c
    ((M-m)/(M+m)) hc2 hd h₀ h₁ hH hL

/-- Source's fixed repeated-spectrum helper, with every helper and label
dimension retained. No spectrum polynomial or commutator is a premise. -/
theorem repeatedHelper_bonus
    (N : ℕ) (hN : 0 < N) (p q c : ℝ) (hq : 0 < q) (hqp : q < p)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : C149.TwoEigenvalueGeometricWrapper.FullWeightedComplement
      (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q) F W) :
    (bonusOperator c (Fᴴ*W)).PosSemidef ∧
      bonusOperator c (Fᴴ*W) ≤
        ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2)) • 1 ∧
      fromBlocks
          (Fᴴ*C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q*F) 0 0
          (Wᴴ*C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q*W) *
        bonusOperator c (Fᴴ*W) =
      bonusOperator c (Fᴴ*W) * fromBlocks
          (Fᴴ*C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q*F) 0 0
          (Wᴴ*C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q*W) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hratio : ((p/(N:ℝ)-q/(N:ℝ))/(p/(N:ℝ)+q/(N:ℝ))) = (p-q)/(p+q) := by
    rw [← sub_div, ← add_div, div_div_div_cancel_right₀ hNp.ne']
  simpa only [hratio] using bonus_of_actual_two_eigenvalue_complement
    (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q) F W
    (q/(N:ℝ)) (p/(N:ℝ)) c (div_pos hq hNp)
    ((div_lt_div_iff_of_pos_right hNp).mpr hqp) hc hc1
    (C149.TwoEigenvalueGeometricWrapper.repeatedHelper_posDef N hN p q
      (lt_trans hq hqp) hq) hF hW hComp
    (C149.TwoEigenvalueGeometricWrapper.repeatedHelper_quadratic N p q)


end C149.TwoEigenvalueBonus
