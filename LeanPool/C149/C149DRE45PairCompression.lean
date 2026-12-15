/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PositivePacket
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! DRE45 PROOF.md G5/C1: actual weighted two-column compression of one
positive principal pair. The comparison C₀,C₁ do not occur here and are not
assumed block diagonal. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE45PairCompression

variable {k : Type*} [Fintype k]

/-- The two columns before normalizing the residual second direction. -/
def pairFrame (U V : Matrix k Unit ℂ) (sigma : ℝ) :
    Matrix k (Unit ⊕ Unit) ℂ :=
  fromCols U (V - (sigma : ℂ) • U)

/-- The source's pair compression before dividing the second column by
sqrt(z), where z=1-sigma². Its ordinary Gram is diag(1,z), and the actual
weighted Gram has the C1 numerator blocks. No helper-coordinate pinching or
comparison commutation is used. -/
theorem weighted_pair_precompression
    (tau : Matrix k k ℂ) (U V : Matrix k Unit ℂ) (sigma : ℝ)
    (hTau : tau.IsHermitian)
    (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1)
    (hUV : Uᴴ * V = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hWUV : Uᴴ * tau * V = 0) :
    (pairFrame U V sigma)ᴴ * pairFrame U V sigma =
      fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
        ((1-(sigma : ℂ)^2) • (1 : Matrix Unit Unit ℂ)) ∧
    (pairFrame U V sigma)ᴴ * tau * pairFrame U V sigma =
      fromBlocks (Uᴴ*tau*U)
        (-((sigma : ℂ) • (Uᴴ*tau*U)))
        (-((sigma : ℂ) • (Uᴴ*tau*U)))
        (Vᴴ*tau*V + (sigma : ℂ)^2 • (Uᴴ*tau*U)) := by
  let s : ℂ := sigma
  let D : Matrix k Unit ℂ := V - s • U
  let A : Matrix Unit Unit ℂ := Uᴴ * tau * U
  let B : Matrix Unit Unit ℂ := Vᴴ * tau * V
  have hVU : Vᴴ * U = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    have h := congrArg Matrix.conjTranspose hUV
    simpa [conjTranspose_mul, conjTranspose_smul] using h
  have hWVU : Vᴴ * tau * U = 0 := by
    have h := congrArg Matrix.conjTranspose hWUV
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
      hTau.eq, conjTranspose_zero, Matrix.mul_assoc] using h
  have hDstar : Dᴴ = Vᴴ - s • Uᴴ := by simp [D, s]
  have hUD : Uᴴ * D = 0 := by
    simp [D, Matrix.mul_sub, Matrix.mul_smul, hUV, hUU, s]
  have hDU : Dᴴ * U = 0 := by
    rw [hDstar]
    simp [Matrix.sub_mul, Matrix.smul_mul, hVU, hUU, s]
  have hDD : Dᴴ * D = (1-s^2) • (1 : Matrix Unit Unit ℂ) := by
    rw [hDstar]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, hVV, hVU, hUV, hUU]
    module
  have hUτD : Uᴴ * tau * D = -(s • A) := by
    simp [D, A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc,
      hWUV]
  have hDτU : Dᴴ * tau * U = -(s • A) := by
    rw [hDstar]
    simp [A, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hWVU]
  have hDτD : Dᴴ * tau * D = B + s^2 • A := by
    rw [hDstar]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    rw [show Vᴴ*tau*V = B from rfl,
      show Uᴴ*tau*U = A from rfl]
    simp only [hWUV, hWVU, zero_sub]
    module
  constructor
  · change (fromCols U D)ᴴ * fromCols U D = _
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, hUU, hUD, hDU, hDD]
  · change (fromCols U D)ᴴ * tau * fromCols U D = _
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose]
    rw [Matrix.mul_assoc, mul_fromCols,
      fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc, hUτD, hDτU, hDτD, A, B, s]


end C149.DRE45PairCompression
