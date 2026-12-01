/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalMatrixScalar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp

/-!
The real candidate projectors are identified with the actual physical W/F
projectors in `LocalPhysicalProjector`. No global optimizer statement occurs here.
-/

@[expose] public section

noncomputable section
open Matrix

namespace C149.DRE43LocalCandidate
open C149.DRE43LocalMatrixDraft

/-- The diagonal square root in the two-dimensional local model, with entries in reversed order. -/
def qMat (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt q, 0; 0, Real.sqrt p]

/-- The diagonal matrix of the two local weights. -/
def dMat (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, 0; 0, q]

theorem qMat_sq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    qMat p q * qMat p q = jMat p q := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [qMat, jMat, Matrix.mul_apply, Fin.sum_univ_two,
    Real.mul_self_sqrt hp, Real.mul_self_sqrt hq]

theorem qMat_dMat_qMat (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    qMat p q * dMat p q * qMat p q =
      (p * q) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Real.sqrt q * p * Real.sqrt q = p * q by
      simpa [qMat, dMat, Matrix.mul_apply, Fin.sum_univ_two] using this
    calc
      Real.sqrt q * p * Real.sqrt q = (Real.sqrt q) ^ 2 * p := by ring
      _ = p * q := by rw [Real.sq_sqrt hq]; ring
  · simp [qMat, dMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [qMat, dMat, Matrix.mul_apply, Fin.sum_univ_two]
  · suffices Real.sqrt p * q * Real.sqrt p = p * q by
      simpa [qMat, dMat, Matrix.mul_apply, Fin.sum_univ_two] using this
    calc
      Real.sqrt p * q * Real.sqrt p = (Real.sqrt p) ^ 2 * q := by ring
      _ = p * q := by rw [Real.sq_sqrt hp]

/-- The unnormalized local matrix obtained by sandwiching the projection with qMat. -/
def wRaw (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  qMat p q * pMat t r * qMat p q

/-- The unnormalized local matrix obtained by sandwiching the complementary projection with qMat. -/
def fRaw (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  qMat p q * (1 - pMat t r) * qMat p q

theorem wRaw_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) :
    wRaw p q t r * wRaw p q t r = hOne p q t • wRaw p q t r := by
  dsimp [wRaw]
  calc
    (qMat p q * pMat t r * qMat p q) *
        (qMat p q * pMat t r * qMat p q) =
      qMat p q * (pMat t r * (qMat p q * qMat p q) * pMat t r) * qMat p q := by
        simp only [Matrix.mul_assoc]
    _ = qMat p q * (hOne p q t • pMat t r) * qMat p q := by
      rw [qMat_sq p q hp hq, pjp p q t r hr]
    _ = hOne p q t • (qMat p q * pMat t r * qMat p q) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem fRaw_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) :
    fRaw p q t r * fRaw p q t r = hZero p q t • fRaw p q t r := by
  dsimp [fRaw]
  calc
    (qMat p q * (1 - pMat t r) * qMat p q) *
        (qMat p q * (1 - pMat t r) * qMat p q) =
      qMat p q * ((1 - pMat t r) * (qMat p q * qMat p q) *
        (1 - pMat t r)) * qMat p q := by simp only [Matrix.mul_assoc]
    _ = qMat p q * (hZero p q t • (1 - pMat t r)) * qMat p q := by
      rw [qMat_sq p q hp hq, complement_j_complement p q t r hr]
    _ = hZero p q t • (qMat p q * (1 - pMat t r) * qMat p q) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem wRaw_fRaw_wRaw (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) :
    wRaw p q t r * fRaw p q t r * wRaw p q t r =
      (hZero p q t * hOne p q t - p * q) • wRaw p q t r := by
  dsimp [wRaw, fRaw]
  calc
    (qMat p q * pMat t r * qMat p q) *
        (qMat p q * (1 - pMat t r) * qMat p q) *
        (qMat p q * pMat t r * qMat p q) =
      qMat p q * (pMat t r * (qMat p q * qMat p q) *
        (1 - pMat t r) * (qMat p q * qMat p q) * pMat t r) *
        qMat p q := by simp only [Matrix.mul_assoc]
    _ = qMat p q * ((hZero p q t * hOne p q t - p * q) • pMat t r) *
        qMat p q := by
      rw [qMat_sq p q hp hq, pjcomplement_jp p q t r hr]
    _ = (hZero p q t * hOne p q t - p * q) •
        (qMat p q * pMat t r * qMat p q) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem fRaw_wRaw_fRaw (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) :
    fRaw p q t r * wRaw p q t r * fRaw p q t r =
      (hZero p q t * hOne p q t - p * q) • fRaw p q t r := by
  dsimp [wRaw, fRaw]
  calc
    (qMat p q * (1 - pMat t r) * qMat p q)*
        (qMat p q * pMat t r * qMat p q)*
        (qMat p q * (1 - pMat t r) * qMat p q) =
      qMat p q * ((1 - pMat t r) * (qMat p q * qMat p q) * pMat t r*
        (qMat p q * qMat p q) * (1 - pMat t r)) * qMat p q := by
          simp only [Matrix.mul_assoc]
    _ = qMat p q * ((hZero p q t * hOne p q t - p * q) • (1 - pMat t r)) * qMat p q := by
      rw [qMat_sq p q hp hq, complement_j_p_j_complement p q t r hr]
    _ = (hZero p q t * hOne p q t - p * q) •
        (qMat p q * (1 - pMat t r) * qMat p q) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The local projection normalized by its nonzero eigenvalue hOne. -/
def wProj (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (hOne p q t)⁻¹ • wRaw p q t r

/-- The complementary local projection normalized by its nonzero eigenvalue hZero. -/
def fProj (p q t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (hZero p q t)⁻¹ • fRaw p q t r

/-- The scalar angle parameter from the product of local weights and the two normalizers. -/
def zAngle (p q t : ℝ) : ℝ := p * q/(hZero p q t * hOne p q t)

theorem wProj_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h1 : hOne p q t ≠ 0) :
    wProj p q t r * wProj p q t r = wProj p q t r := by
  dsimp [wProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, wRaw_sq p q t r hp hq hr]
  simp only [smul_smul]
  congr 1
  field_simp

theorem fProj_sq (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h0 : hZero p q t ≠ 0) :
    fProj p q t r * fProj p q t r = fProj p q t r := by
  dsimp [fProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, fRaw_sq p q t r hp hq hr]
  simp only [smul_smul]
  congr 1
  field_simp

theorem wProj_fixes_qP (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h1 : hOne p q t ≠ 0) :
    wProj p q t r * (qMat p q * pMat t r) = qMat p q * pMat t r := by
  dsimp [wProj, wRaw]
  calc
    ((hOne p q t)⁻¹ • (qMat p q * pMat t r * qMat p q)) *
        (qMat p q * pMat t r) =
      (hOne p q t)⁻¹ •
        (qMat p q * (pMat t r * (qMat p q * qMat p q) * pMat t r)) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (hOne p q t)⁻¹ •
        (qMat p q * (hOne p q t • pMat t r)) := by
      rw [qMat_sq p q hp hq, pjp p q t r hr]
    _ = qMat p q * pMat t r := by
      simp only [Matrix.mul_smul, smul_smul]
      simp [h1]

theorem fProj_fixes_qComplement (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ^ 2 = t * (1 - t)) (h0 : hZero p q t ≠ 0) :
    fProj p q t r * (qMat p q * (1 - pMat t r))=
      qMat p q * (1 - pMat t r) := by
  dsimp [fProj, fRaw]
  calc
    ((hZero p q t)⁻¹ • (qMat p q * (1 - pMat t r) * qMat p q)) *
        (qMat p q * (1 - pMat t r)) =
      (hZero p q t)⁻¹ •
        (qMat p q * ((1 - pMat t r) * (qMat p q * qMat p q)*
          (1 - pMat t r))) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (hZero p q t)⁻¹ •
        (qMat p q * (hZero p q t • (1 - pMat t r))) := by
      rw [qMat_sq p q hp hq, complement_j_complement p q t r hr]
    _ = qMat p q * (1 - pMat t r) := by
      simp only [Matrix.mul_smul, smul_smul]
      simp [h0]

theorem wProj_fProj_wProj (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 = t * (1 - t))
    (h0 : hZero p q t ≠ 0) (h1 : hOne p q t ≠ 0) :
    wProj p q t r * fProj p q t r * wProj p q t r =
      (1 - zAngle p q t) • wProj p q t r := by
  dsimp [wProj, fProj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [wRaw_fRaw_wRaw p q t r hp hq hr]
  simp only [smul_smul]
  congr 1
  dsimp [zAngle]
  field_simp

theorem fProj_wProj_fProj (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 = t * (1 - t))
    (h0 : hZero p q t ≠ 0) (h1 : hOne p q t ≠ 0) :
    fProj p q t r * wProj p q t r * fProj p q t r =
      (1 - zAngle p q t) • fProj p q t r := by
  dsimp [wProj, fProj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [fRaw_wRaw_fRaw p q t r hp hq hr]
  simp only [smul_smul]
  congr 1
  dsimp [zAngle]
  field_simp

theorem pMat_trace (t r : ℝ) : (pMat t r).trace = 1 := by
  simp [pMat, Matrix.trace, Fin.sum_univ_two]

theorem wRaw_physical_mass (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (dMat p q * wRaw p q t r).trace = p * q := by
  dsimp [wRaw]
  calc
    (dMat p q * (qMat p q * pMat t r * qMat p q)).trace =
      ((qMat p q * dMat p q * qMat p q) * pMat t r).trace := by
        calc
          (dMat p q * (qMat p q * pMat t r * qMat p q)).trace =
            ((dMat p q * qMat p q * pMat t r) * qMat p q).trace := by
              simp only [Matrix.mul_assoc]
          _ = (qMat p q * (dMat p q * qMat p q * pMat t r)).trace :=
            Matrix.trace_mul_comm _ _
          _ = ((qMat p q * dMat p q * qMat p q) * pMat t r).trace := by
            simp only [Matrix.mul_assoc]
    _ = p * q := by
      rw [qMat_dMat_qMat p q hp hq]
      simp [pMat_trace]

theorem fRaw_physical_mass (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (dMat p q * fRaw p q t r).trace = p * q := by
  dsimp [fRaw]
  calc
    (dMat p q * (qMat p q * (1 - pMat t r) * qMat p q)).trace =
      ((qMat p q * dMat p q * qMat p q) * (1 - pMat t r)).trace := by
        calc
          (dMat p q * (qMat p q * (1 - pMat t r) * qMat p q)).trace =
            ((dMat p q * qMat p q * (1 - pMat t r)) * qMat p q).trace := by
              simp only [Matrix.mul_assoc]
          _ = (qMat p q * (dMat p q * qMat p q * (1 - pMat t r))).trace :=
            Matrix.trace_mul_comm _ _
          _ = ((qMat p q * dMat p q * qMat p q) * (1 - pMat t r)).trace := by
            simp only [Matrix.mul_assoc]
    _ = p * q := by
      rw [qMat_dMat_qMat p q hp hq]
      simp [pMat_trace, Matrix.trace_sub]
      ring

theorem wProj_physical_mass (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (dMat p q * wProj p q t r).trace = p * q/hOne p q t := by
  simp only [wProj, Matrix.mul_smul, Matrix.trace_smul]
  rw [wRaw_physical_mass p q t r hp hq]
  ring

theorem fProj_physical_mass (p q t r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (dMat p q * fProj p q t r).trace = p * q/hZero p q t := by
  simp only [fProj, Matrix.mul_smul, Matrix.trace_smul]
  rw [fRaw_physical_mass p q t r hp hq]
  ring

end C149.DRE43LocalCandidate
