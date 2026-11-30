/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45DiagonalTrace

/-! DRE45 PROOF.md Section 3: normalize the positive singular partners of
an arbitrary rectangular complex cross Gram. The zero singular columns stay
zero; repeated singular values require no special choice or distinctness. -/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE45PositivePacket

variable {I J K : Type*} [Fintype I] [Fintype J]
  [Fintype K] [DecidableEq K]

private theorem square_mul_inv (s : ℂ) : s^2 * s⁻¹ = s := by
  by_cases hs : s = 0
  · simp [hs]
  · simp [pow_two, hs]

private theorem inv_square_inv (s : ℂ) :
    s⁻¹ * s^2 * s⁻¹ = if s = 0 then 0 else 1 := by
  by_cases hs : s = 0
  · simp [hs]
  · simp [pow_two, hs]

/-- A positive cross-Gram packet in one isometric eigenframe of R Rᴴ.
The given eigenframe may have repeated eigenvalues or zero eigenvalues.
Positive columns of the constructed Y are orthonormal and have real
nonnegative cross overlap sigma; zero columns remain zero. No completed
ambient basis, common cut decomposition, or comparison commutation is assumed. -/
theorem positive_crossGram_packet
    (R : Matrix I J ℂ) (X : Matrix I K ℂ) (sigma : K → ℝ)
    (hX : Xᴴ * X = 1) (_hsigma : ∀ i, 0 ≤ sigma i)
    (hEig : (R * Rᴴ) * X =
      X * diagonal (fun i => (sigma i : ℂ) ^ 2)) :
    ∃ Y : Matrix J K ℂ,
      R * Y = X * diagonal (fun i => (sigma i : ℂ)) ∧
      Xᴴ * R * Y = diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ * Y = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1) := by
  let Dinv : Matrix K K ℂ := diagonal (fun i => (sigma i : ℂ)⁻¹)
  let Dsq : Matrix K K ℂ := diagonal (fun i => (sigma i : ℂ)^2)
  let Y : Matrix J K ℂ := Rᴴ * X * Dinv
  have hEig' : (R * Rᴴ) * X = X * Dsq := hEig
  have hprod : Dsq * Dinv = diagonal (fun i => (sigma i : ℂ)) := by
    simp only [Dsq, Dinv, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact square_mul_inv (sigma i : ℂ)
  have hR : R * Y = X * diagonal (fun i => (sigma i : ℂ)) := by
    calc
      R * Y = ((R * Rᴴ) * X) * Dinv := by simp [Y, Matrix.mul_assoc]
      _ = (X * Dsq) * Dinv := hEig' ▸ rfl
      _ = X * diagonal (fun i => (sigma i : ℂ)) := by
        rw [Matrix.mul_assoc, hprod]
  have hXY : Xᴴ * R * Y = diagonal (fun i => (sigma i : ℂ)) := by
    calc
      Xᴴ * R * Y = Xᴴ * (R * Y) := by rw [Matrix.mul_assoc]
      _ = Xᴴ * (X * diagonal (fun i => (sigma i : ℂ))) := by rw [hR]
      _ = diagonal (fun i => (sigma i : ℂ)) := by
        rw [← Matrix.mul_assoc, hX, Matrix.one_mul]
  refine ⟨Y, hR, hXY, ?_⟩
  have hDinvs : Dinvᴴ = Dinv := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Dinv, Matrix.conjTranspose_apply]
    · simp [Dinv, Matrix.conjTranspose_apply,
        hij, Ne.symm hij]
  calc
    Yᴴ * Y = Dinvᴴ * (Xᴴ * ((R * Rᴴ) * X)) * Dinv := by
      simp [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Dinv * (Xᴴ * X) * Dsq * Dinv := by
      rw [hDinvs, hEig']
      simp only [Matrix.mul_assoc]
    _ = Dinv * Dsq * Dinv := by rw [hX]; simp
    _ = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1) := by
      simp only [Dinv, Dsq, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hz : sigma i = 0
      · simp [hz]
      · have hzc : (sigma i : ℂ) ≠ 0 := by exact_mod_cast hz
        simp [hz, hzc, pow_two]

variable [DecidableEq I]

/-- Spectral construction of the positive principal packet for every
rectangular complex R. The unitary high eigenframe is chosen from the
Hermitian spectral theorem, so repeated eigenvalues are allowed. Zero
singular modes have zero partner columns; they are not normalized or divided
by zero. Completion of the zero-side kernel basis remains a later step. -/
theorem actual_rectangular_crossGram_packet (R : Matrix I J ℂ) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ,
      ∃ Y : Matrix J I ℂ,
        (∀ i, 0 ≤ sigma i) ∧
        R * Y = (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)) ∧
        (X : Matrix I I ℂ)ᴴ * R * Y = diagonal (fun i => (sigma i : ℂ)) ∧
        Yᴴ * Y = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1) := by
  let hP : (R * Rᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose R
  let hH : (R * Rᴴ).IsHermitian := hP.isHermitian
  let X : Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary
  let sigma : I → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hnonneg (i : I) : 0 ≤ sigma i := Real.sqrt_nonneg _
  have hX : (X : Matrix I I ℂ)ᴴ * X = 1 :=
    Unitary.coe_star_mul_self X
  have hSpec : R * Rᴴ = (X : Matrix I I ℂ) *
      diagonal (fun i => (hH.eigenvalues i : ℂ)) * Xᴴ := by
    simpa [X, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hDiag : diagonal (fun i => (hH.eigenvalues i : ℂ)) =
      diagonal (fun i => (sigma i : ℂ)^2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply, ↓reduceIte]
      exact_mod_cast (Real.sq_sqrt (hP.eigenvalues_nonneg i)).symm
    · simp [hij]
  have hEig : (R * Rᴴ) * (X : Matrix I I ℂ) =
      (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)^2) := by
    calc
      (R * Rᴴ) * (X : Matrix I I ℂ) =
          ((X : Matrix I I ℂ) *
            diagonal (fun i => (hH.eigenvalues i : ℂ)) * Xᴴ) *
            (X : Matrix I I ℂ) :=
        congrArg (fun A : Matrix I I ℂ => A * (X : Matrix I I ℂ)) hSpec
      _ =
          (X : Matrix I I ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            ((X : Matrix I I ℂ)ᴴ * (X : Matrix I I ℂ)) := by
        rw [Matrix.mul_assoc]
      _ = (X : Matrix I I ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
        rw [hX]
        simp
      _ = (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)^2) := by rw [hDiag]
  obtain ⟨Y, hRY, hXRY, hYY⟩ :=
    positive_crossGram_packet R (X : Matrix I I ℂ) sigma hX hnonneg hEig
  exact ⟨X, sigma, Y, hnonneg, hRY, hXRY, hYY⟩


end C149.DRE45PositivePacket
