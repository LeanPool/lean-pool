/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryRatio

/-! # Two-dimensional sharp witnesses for boundary leakage -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.BoundarySharpness

/-- The two extreme-eigenspace columns used by the DRE23 fixed-marginal witness. -/
def plusCol (x y : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = 0 then (x : ℂ) else (y : ℂ)

/-- The reference column with opposite signs on the two eigenspaces. -/
def minusCol (x y : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = 0 then (x : ℂ) else -(y : ℂ)

/-- An unnormalized kernel column for the first reference block. -/
def kerPlusCol (x y : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = 0 then (y : ℂ) else -(x : ℂ)

/-- An unnormalized kernel column for the second reference block. -/
def kerMinusCol (x y : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = 0 then (y : ℂ) else (x : ℂ)

/-- The first reference block, half the outer product of the plus column. -/
def refA (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (plusCol x y * (plusCol x y)ᴴ)

/-- The second reference block, half the outer product of the minus column. -/
def refB (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (minusCol x y * (minusCol x y)ᴴ)

/-- The shared helper marginal on the two extreme eigenspaces. -/
def marginal (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((x^2 : ℝ) : ℂ), 0; 0, ((y^2 : ℝ) : ℂ)]

/-- The common signal block of the two-label witness. -/
def signalBlock (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • marginal x y

theorem refA_psd (x y : ℝ) : (refA x y).PosSemidef := by
  simpa [refA] using
    (Matrix.posSemidef_conjTranspose_mul_self ((plusCol x y)ᴴ)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num)

theorem refB_psd (x y : ℝ) : (refB x y).PosSemidef := by
  simpa [refB] using
    (Matrix.posSemidef_conjTranspose_mul_self ((minusCol x y)ᴴ)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num)

theorem reference_sum (x y : ℝ) : refA x y + refB x y = marginal x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refA, refB, marginal, plusCol, minusCol, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply] <;> ring

theorem plus_kernel (x y : ℝ) : refA x y * kerPlusCol x y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refA, plusCol, kerPlusCol, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.smul_apply] <;> ring

theorem minus_kernel (x y : ℝ) : refB x y * kerMinusCol x y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refB, minusCol, kerMinusCol, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.smul_apply] <;> ring

/-- The two unnormalized kernel columns have the same squared norm. -/
theorem kernel_norms (x y : ℝ) :
    (kerPlusCol x y)ᴴ * kerPlusCol x y =
      !![((x^2+y^2 : ℝ) : ℂ)] ∧
    (kerMinusCol x y)ᴴ * kerMinusCol x y =
      !![((x^2+y^2 : ℝ) : ℂ)] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kerPlusCol, kerMinusCol, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply] <;> ring

/-- The overlap saturates the condition-number Wielandt angle. -/
theorem kernel_overlap (x y : ℝ) :
    (kerPlusCol x y)ᴴ * kerMinusCol x y =
      !![((y^2-x^2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [kerPlusCol, kerMinusCol, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  ring

/-- Both unnormalized signal compressions are the same strictly positive
extreme-eigenvalue product when x,y are positive. -/
theorem kernel_signal_weights (x y : ℝ) :
    (kerPlusCol x y)ᴴ * signalBlock x y * kerPlusCol x y =
      !![((x^2*y^2 : ℝ) : ℂ)] ∧
    (kerMinusCol x y)ᴴ * signalBlock x y * kerMinusCol x y =
      !![((x^2*y^2 : ℝ) : ℂ)] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [signalBlock, marginal, kerPlusCol, kerMinusCol,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply] <;> ring

/-- The reference column and its kernel column resolve the full two-dimensional
helper space. This is the rank-one input-kernel identification step. -/
theorem plus_resolution (x y : ℝ) :
    plusCol x y * (plusCol x y)ᴴ +
      kerPlusCol x y * (kerPlusCol x y)ᴴ =
      (x^2+y^2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusCol, kerPlusCol, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> ring

theorem minus_resolution (x y : ℝ) :
    minusCol x y * (minusCol x y)ᴴ +
      kerMinusCol x y * (kerMinusCol x y)ᴴ =
      (x^2+y^2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minusCol, kerMinusCol, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> ring

/-- The orthogonal projection onto the first reference kernel for positive parameters. -/
def kerPlusProj (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((x^2+y^2)⁻¹ : ℝ) • (kerPlusCol x y * (kerPlusCol x y)ᴴ)

/-- The rank-one witness direction is the actual spectral kernel projection,
not merely a vector annihilated by the reference. -/
theorem refA_spectral_kernel (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    C149.SchurGraph.K (refA_psd x y).isHermitian = kerPlusProj x y := by
  have hs : 0 < x^2+y^2 := by positivity
  have hP : (kerPlusProj x y).IsHermitian := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self
      ((kerPlusCol x y)ᴴ)).smul (inv_nonneg.mpr hs.le)
    simpa [kerPlusProj] using hp.isHermitian
  have hFP : refA x y * kerPlusProj x y = 0 := by
    calc
      refA x y * kerPlusProj x y = ((x^2+y^2)⁻¹ : ℝ) •
          ((refA x y * kerPlusCol x y) * (kerPlusCol x y)ᴴ) := by
            simp [kerPlusProj, Matrix.mul_assoc]
      _ = 0 := by rw [plus_kernel]; simp
  have hfix (z : Fin 2 → ℂ) (hz : refA x y *ᵥ z = 0) :
      kerPlusProj x y *ᵥ z = z := by
    have hpzero : (plusCol x y * (plusCol x y)ᴴ) *ᵥ z = 0 := by
      have h := congrArg (fun w : Fin 2 → ℂ => (2:ℝ) • w) hz
      simpa [refA, Matrix.smul_mulVec, smul_smul] using h
    have hres := congrArg
      (fun T : Matrix (Fin 2) (Fin 2) ℂ => T *ᵥ z)
      (plus_resolution x y)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hpzero, zero_add] at hres
    calc
      kerPlusProj x y *ᵥ z = ((x^2+y^2)⁻¹ : ℝ) •
          ((kerPlusCol x y * (kerPlusCol x y)ᴴ) *ᵥ z) := by
            simp [kerPlusProj, Matrix.smul_mulVec]
      _ = ((x^2+y^2)⁻¹ : ℝ) • ((x^2+y^2 : ℝ) • z) := by rw [hres]
      _ = z := by simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hs)]
  exact C149.BoundaryGeometry.kernel_projection_unique
    (refA_psd x y).isHermitian hP hFP hfix

/-- The orthogonal projection onto the second reference kernel for positive parameters. -/
def kerMinusProj (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((x^2+y^2)⁻¹ : ℝ) • (kerMinusCol x y * (kerMinusCol x y)ᴴ)

theorem refB_spectral_kernel (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    C149.SchurGraph.K (refB_psd x y).isHermitian = kerMinusProj x y := by
  have hs : 0 < x^2+y^2 := by positivity
  have hP : (kerMinusProj x y).IsHermitian := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self
      ((kerMinusCol x y)ᴴ)).smul (inv_nonneg.mpr hs.le)
    simpa [kerMinusProj] using hp.isHermitian
  have hFP : refB x y * kerMinusProj x y = 0 := by
    calc
      refB x y * kerMinusProj x y = ((x^2+y^2)⁻¹ : ℝ) •
          ((refB x y * kerMinusCol x y) * (kerMinusCol x y)ᴴ) := by
            simp [kerMinusProj, Matrix.mul_assoc]
      _ = 0 := by rw [minus_kernel]; simp
  have hfix (z : Fin 2 → ℂ) (hz : refB x y *ᵥ z = 0) :
      kerMinusProj x y *ᵥ z = z := by
    have hpzero : (minusCol x y * (minusCol x y)ᴴ) *ᵥ z = 0 := by
      have h := congrArg (fun w : Fin 2 → ℂ => (2:ℝ) • w) hz
      simpa [refB, Matrix.smul_mulVec, smul_smul] using h
    have hres := congrArg
      (fun T : Matrix (Fin 2) (Fin 2) ℂ => T *ᵥ z)
      (minus_resolution x y)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hpzero, zero_add] at hres
    calc
      kerMinusProj x y *ᵥ z = ((x^2+y^2)⁻¹ : ℝ) •
          ((kerMinusCol x y * (kerMinusCol x y)ᴴ) *ᵥ z) := by
            simp [kerMinusProj, Matrix.smul_mulVec]
      _ = ((x^2+y^2)⁻¹ : ℝ) • ((x^2+y^2 : ℝ) • z) := by rw [hres]
      _ = z := by simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hs)]
  exact C149.BoundaryGeometry.kernel_projection_unique
    (refB_psd x y).isHermitian hP hFP hfix

theorem leakage_plus (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (trace (signalBlock x y * kerPlusProj x y)).re =
      x^2*y^2/(x^2+y^2) := by
  have hs : x^2+y^2 ≠ 0 := ne_of_gt (by positivity)
  let U := kerPlusCol x y
  change C003B.BlockGap.rTr (signalBlock x y * kerPlusProj x y) = _
  calc
    C003B.BlockGap.rTr (signalBlock x y * kerPlusProj x y) =
        (x^2+y^2)⁻¹ * C003B.BlockGap.rTr
          ((Uᴴ * signalBlock x y) * U) := by
      rw [kerPlusProj]
      simp only [Matrix.mul_smul, C003B.BlockGap.rTr_smul]
      congr 1
      calc
        C003B.BlockGap.rTr (signalBlock x y * (U * Uᴴ)) =
            C003B.BlockGap.rTr ((signalBlock x y * U) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = C003B.BlockGap.rTr (Uᴴ * (signalBlock x y * U)) :=
          C003B.BlockGap.rTr_mul_comm _ _
        _ = C003B.BlockGap.rTr ((Uᴴ * signalBlock x y) * U) := by
          simp only [Matrix.mul_assoc]
    _ = (x^2+y^2)⁻¹ * (x^2*y^2) := by
      rw [(kernel_signal_weights x y).1]
      simp [C003B.BlockGap.rTr, Matrix.trace, -Complex.ofReal_pow, -Complex.ofReal_mul]
    _ = x^2*y^2/(x^2+y^2) := by ring

theorem leakage_minus (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (trace (signalBlock x y * kerMinusProj x y)).re =
      x^2*y^2/(x^2+y^2) := by
  have hs : x^2+y^2 ≠ 0 := ne_of_gt (by positivity)
  let V := kerMinusCol x y
  change C003B.BlockGap.rTr (signalBlock x y * kerMinusProj x y) = _
  calc
    C003B.BlockGap.rTr (signalBlock x y * kerMinusProj x y) =
        (x^2+y^2)⁻¹ * C003B.BlockGap.rTr
          ((Vᴴ * signalBlock x y) * V) := by
      rw [kerMinusProj]
      simp only [Matrix.mul_smul, C003B.BlockGap.rTr_smul]
      congr 1
      calc
        C003B.BlockGap.rTr (signalBlock x y * (V * Vᴴ)) =
            C003B.BlockGap.rTr ((signalBlock x y * V) * Vᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = C003B.BlockGap.rTr (Vᴴ * (signalBlock x y * V)) :=
          C003B.BlockGap.rTr_mul_comm _ _
        _ = C003B.BlockGap.rTr ((Vᴴ * signalBlock x y) * V) := by
          simp only [Matrix.mul_assoc]
    _ = (x^2+y^2)⁻¹ * (x^2*y^2) := by
      rw [(kernel_signal_weights x y).2]
      simp [C003B.BlockGap.rTr, Matrix.trace, -Complex.ofReal_pow, -Complex.ofReal_mul]
    _ = x^2*y^2/(x^2+y^2) := by ring

/-- Exact input kernel leakage of the source's two-label witness on the
two-dimensional extreme-eigenspace slice. -/
theorem witness_input_leakage (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    C003B.BlockGap.rTr
      (C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) *
        C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).isHermitian) =
      2 * x^2*y^2/(x^2+y^2) := by
  rw [C149.BoundaryGeometry.reference_kernel_blocks
    (refA x y) (refB x y) (refA_psd x y) (refB_psd x y)]
  rw [refA_spectral_kernel x y hx hy, refB_spectral_kernel x y hx hy]
  simp only [C149.PhysicalHS.reference, Matrix.fromBlocks_multiply,
    C003B.BlockGap.rTr_fromBlocks]
  simp only [mul_zero, add_zero, zero_add]
  unfold C003B.BlockGap.rTr
  rw [leakage_plus x y hx hy, leakage_minus x y hx hy]
  ring

theorem witness_input_leakage_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < C003B.BlockGap.rTr
      (C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) *
        C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).isHermitian) := by
  rw [witness_input_leakage x y hx hy]
  positivity

theorem marginal_trace (x y : ℝ) : (trace (marginal x y)).re = x^2+y^2 := by
  simp [marginal, Matrix.trace, Fin.sum_univ_succ, -Complex.ofReal_pow]


end C149.BoundarySharpness
