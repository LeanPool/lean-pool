/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfileIntegral
public import LeanPool.C149.C149.ProfileTrace
public import LeanPool.C149.C149.SpectralGap

/-! Matrix spectral profiles and their cross-entropy layer-cake formula. -/

@[expose] public section

noncomputable section
open Matrix Unitary MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace C149.ProfileIntegral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real comparison trace against the reference low-spectral projection. -/
def matrixLowProfile {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) (E : ℝ) : ℝ :=
  C003B.PositiveTrace.rTr
    (C * C149.SpectralGap.lowSpectralProjection hS (Real.exp (-E)))

theorem matrixLowProfile_eq_sum {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) (E : ℝ) :
    matrixLowProfile hS C E =
      ∑ i, if hS.eigenvalues i ≤ Real.exp (-E) then
        (((hS.eigenvectorUnitary : Matrix n n ℂ)ᴴ * C *
          (hS.eigenvectorUnitary : Matrix n n ℂ)) i i).re else 0 := by
  unfold matrixLowProfile C003B.PositiveTrace.rTr
    C149.SpectralGap.lowSpectralProjection C003B.BlockGap.spectralProjection
  rw [Unitary.conjStarAlgAut_apply]
  simp only [star_eq_conjTranspose, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [trace_mul_conj_diagonal]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The negative real trace of the comparison matrix against the reference logarithm. -/
def matrixCrossEntropy (S C : Matrix n n ℂ) : ℝ :=
  -C003B.PositiveTrace.rTr (C * cfc Real.log S)

theorem matrixCrossEntropy_eq_sum {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (C : Matrix n n ℂ) :
    matrixCrossEntropy S C =
      ∑ i, (((hS.eigenvectorUnitary : Matrix n n ℂ)ᴴ * C *
        (hS.eigenvectorUnitary : Matrix n n ℂ)) i i).re *
          (-Real.log (hS.eigenvalues i)) := by
  unfold matrixCrossEntropy C003B.PositiveTrace.rTr
  rw [hS.cfc_eq Real.log]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  simp only [star_eq_conjTranspose]
  rw [trace_mul_conj_diagonal]
  simp only [Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re]

/-- Source equation (5.1), for an arbitrary comparison matrix and a faithful
reference whose eigenvalues lie in (0,1]. The projector and logarithm are the
actual finite matrix spectral projector and CFC logarithm. -/
theorem matrixLowProfile_integral_eq_crossEntropy
    {S : Matrix n n ℂ} (hS : S.PosDef) (C : Matrix n n ℂ)
    (hSle : ∀ i, hS.isHermitian.eigenvalues i ≤ 1) :
    (∫ E in Ici (0 : ℝ), matrixLowProfile hS.isHermitian C E) =
      matrixCrossEntropy S C := by
  let w : n → ℝ := fun i =>
    (((hS.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * C *
      (hS.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i i).re
  have hpoint (E : ℝ) :
      matrixLowProfile hS.isHermitian C E =
        weightedLowProfile hS.isHermitian.eigenvalues w E := by
    rw [matrixLowProfile_eq_sum]
    simp only [weightedLowProfile, scalarLowProfile, w, mul_ite, mul_one, mul_zero]
  calc
    (∫ E in Ici (0 : ℝ), matrixLowProfile hS.isHermitian C E) =
        ∫ E in Ici (0 : ℝ), weightedLowProfile hS.isHermitian.eigenvalues w E := by
      congr 1
      funext E
      exact hpoint E
    _ = ∑ i, w i * (-Real.log (hS.isHermitian.eigenvalues i)) :=
      weightedLowProfile_integral _ _ (fun i => hS.eigenvalues_pos i) hSle
    _ = matrixCrossEntropy S C := by
      rw [matrixCrossEntropy_eq_sum hS.isHermitian]

/-- The physical density normalization discharges the upper spectral bound
used by the layer-cake formula. -/
theorem density_eigenvalues_le_one
    {S : Matrix n n ℂ} (hS : S.PosDef)
    (hTr : C003B.PositiveTrace.rTr S = 1) :
    ∀ i, hS.isHermitian.eigenvalues i ≤ 1 := by
  have hsum : C003B.PositiveTrace.rTr S =
      ∑ i, hS.isHermitian.eigenvalues i := by
    simp [C003B.PositiveTrace.rTr, hS.isHermitian.trace_eq_sum_eigenvalues]
  rw [hsum] at hTr
  intro i
  calc
    hS.isHermitian.eigenvalues i ≤
        ∑ j, hS.isHermitian.eigenvalues j :=
      Finset.single_le_sum
        (fun j _ => hS.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = 1 := hTr

theorem densityLowProfile_integral_eq_crossEntropy
    {S : Matrix n n ℂ} (hS : S.PosDef)
    (C : Matrix n n ℂ) (hTr : C003B.PositiveTrace.rTr S = 1) :
    (∫ E in Ici (0 : ℝ), matrixLowProfile hS.isHermitian C E) =
      matrixCrossEntropy S C :=
  matrixLowProfile_integral_eq_crossEntropy hS C
    (density_eigenvalues_le_one hS hTr)


end C149.ProfileIntegral
