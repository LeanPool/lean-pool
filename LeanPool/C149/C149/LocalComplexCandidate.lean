/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalRootScale
public import LeanPool.C149.C149.LocalProjectionUniqueness

/-! Lift the verified real 2x2 candidates to the complex
physical plane. -/

@[expose] public section


noncomputable section
open Matrix

namespace C149.DRE43LocalComplexCandidate
open C149.DRE43LocalCandidate C149.DRE43LocalMatrixDraft
open C149.DRE43LocalPlaneFrame C149.DRE43LocalRootScale
open C149.HelperPlaneWhitening

/-- The entrywise real-to-complex embedding for two-by-two matrices. -/
def lift (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.map Complex.ofRealHom

theorem lift_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lift (A*B)=lift A*lift B := by
  simp [lift, Matrix.map_mul]

theorem lift_one : lift (1 : Matrix (Fin 2) (Fin 2) ℝ)=1 := by
  simp [lift]

theorem lift_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lift (A-B)=lift A-lift B := by
  simp [lift, Matrix.map_sub]

theorem lift_smul (a : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    lift (a • A)=((a:ℂ) • lift A) := by
  ext i j
  simp [lift]

theorem lift_pMat (t r : ℝ) : lift (pMat t r)=pMatC t r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lift, pMat, pMatC]

theorem lift_qMat (p q : ℝ) : lift (qMat p q)=qMatC p q := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lift, qMat, qMatC]

theorem lift_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (lift A)ᴴ=lift Aᵀ := by
  ext i j
  simp [lift, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem pMat_transpose (t r : ℝ) : (pMat t r)ᵀ=pMat t r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [pMat, Matrix.transpose_apply]

theorem qMat_transpose (p q : ℝ) : (qMat p q)ᵀ=qMat p q := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [qMat, Matrix.transpose_apply]

theorem wProj_transpose (p q t r : ℝ) :
    (wProj p q t r)ᵀ=wProj p q t r := by
  dsimp [wProj, wRaw]
  simp only [Matrix.transpose_mul,
    qMat_transpose, pMat_transpose]
  simp only [Matrix.mul_assoc]

theorem fProj_transpose (p q t r : ℝ) :
    (fProj p q t r)ᵀ=fProj p q t r := by
  dsimp [fProj, fRaw]
  simp only [Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_one, qMat_transpose,
    pMat_transpose]
  simp only [Matrix.mul_assoc]

/-- The complex lift of the normalized real rank-one candidate built from the angle projector. -/
def wProjC (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lift (wProj p q t r)

/-- The complex lift of the normalized real rank-one candidate built from the complement of the
angle projector. -/
def fProjC (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lift (fProj p q t r)

theorem wProjC_formula (p q t r : ℝ) :
    wProjC p q t r = ((hOne p q t)⁻¹:ℂ) •
      (qMatC p q*pMatC t r*qMatC p q) := by
  simp [wProjC, wProj, wRaw, lift_smul, lift_mul,
    lift_qMat, lift_pMat]

theorem fProjC_formula (p q t r : ℝ) :
    fProjC p q t r = ((hZero p q t)⁻¹:ℂ) •
      (qMatC p q*(1-pMatC t r)*qMatC p q) := by
  simp [fProjC, fProj, fRaw, lift_smul, lift_mul, lift_sub,
    lift_one, lift_qMat, lift_pMat]

theorem wProjC_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h1 : hOne p q t ≠ 0) :
    wProjC p q t r*wProjC p q t r=wProjC p q t r := by
  have h := congrArg lift (wProj_sq p q t r hp hq hr h1)
  simpa only [lift_mul, wProjC] using h

theorem fProjC_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h0 : hZero p q t ≠ 0) :
    fProjC p q t r*fProjC p q t r=fProjC p q t r := by
  have h := congrArg lift (fProj_sq p q t r hp hq hr h0)
  simpa only [lift_mul, fProjC] using h

theorem wProjC_fixes_qP (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h1 : hOne p q t ≠ 0) :
    wProjC p q t r*(qMatC p q*pMatC t r)=
      qMatC p q*pMatC t r := by
  have h := congrArg lift (wProj_fixes_qP p q t r hp hq hr h1)
  simpa only [lift_mul, lift_qMat, lift_pMat, wProjC] using h

theorem fProjC_fixes_qComplement (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h0 : hZero p q t ≠ 0) :
    fProjC p q t r*(qMatC p q*(1-pMatC t r))=
      qMatC p q*(1-pMatC t r) := by
  have h := congrArg lift (fProj_fixes_qComplement p q t r hp hq hr h0)
  simpa only [lift_mul, lift_sub, lift_one,
    lift_qMat, lift_pMat, fProjC] using h

theorem wProjC_range (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h1 : hOne p q t ≠ 0) :
    matRange (wProjC p q t r)=matRange (qMatC p q*pMatC t r) := by
  have hfac : wProjC p q t r = (qMatC p q*pMatC t r)*
      (((hOne p q t)⁻¹:ℂ) • qMatC p q) := by
    rw [wProjC_formula]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  apply le_antisymm
  · rw [hfac]
    exact range_mul_le _ _
  · rw [← wProjC_fixes_qP p q t r hp hq hr h1]
    exact range_mul_le _ _

theorem fProjC_range (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h0 : hZero p q t ≠ 0) :
    matRange (fProjC p q t r)=matRange (qMatC p q*(1-pMatC t r)) := by
  have hfac : fProjC p q t r = (qMatC p q*(1-pMatC t r))*
      (((hZero p q t)⁻¹:ℂ) • qMatC p q) := by
    rw [fProjC_formula]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  apply le_antisymm
  · rw [hfac]
    exact range_mul_le _ _
  · rw [← fProjC_fixes_qComplement p q t r hp hq hr h0]
    exact range_mul_le _ _

theorem wProjC_hermitian (p q t r : ℝ) :
    (wProjC p q t r).IsHermitian := by
  change (wProjC p q t r)ᴴ=wProjC p q t r
  simp only [wProjC, lift_conjTranspose, wProj_transpose]

theorem fProjC_hermitian (p q t r : ℝ) :
    (fProjC p q t r).IsHermitian := by
  change (fProjC p q t r)ᴴ=fProjC p q t r
  simp only [fProjC, lift_conjTranspose, fProj_transpose]

end C149.DRE43LocalComplexCandidate
