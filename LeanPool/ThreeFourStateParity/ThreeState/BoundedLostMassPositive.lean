/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassCoordinates

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The lost-mass analytic limit is nonnegative at z=1 without physical tightness -/

@[expose] public section

noncomputable section
open Matrix Filter Set Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedLostMass
open C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- Real two-by-two matrices for the unmarked slow block. -/
abbrev RealMat := Matrix (Fin 2) (Fin 2) ℝ

/-- The unmarked slow block with the true negative escape diagonal. -/
def realSlowBlock (M : PhysicalThree) : RealMat :=
  fun i j => unsignedRate M i.succ j.succ - if i = j then M.exitRate j.succ else 0

/-- The two actual initial masses in the surviving slow states. -/
def slowPreparation (M : PhysicalThree) : Vec := fun i => (M.preparation i.succ : ℂ)

private theorem exit_as_unsigned (M : PhysicalThree) (j : Fin 3) :
    M.exitRate j = ∑ i : Fin 3, unsignedRate M i j := by
  have hmarks : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  unfold Model.exitRate
  apply Finset.sum_congr rfl
  intro i _
  norm_num [unsignedRate, hmarks, Finset.sum_insert]
  ring

theorem realSlowBlock_metzler (M : PhysicalThree) (i j : Fin 2) (h : i ≠ j) :
    0 ≤ realSlowBlock M i j := by
  simpa only [realSlowBlock, ite_eq_right h, sub_zero] using unsignedRate_nonneg M i.succ j.succ

theorem realSlowBlock_column_le_zero (M : PhysicalThree) (j : Fin 2) :
    (∑ i : Fin 2, realSlowBlock M i j) = -unsignedRate M 0 j.succ := by
  have he : (∑ i : Fin 2, if i = j then M.exitRate j.succ else 0) = M.exitRate j.succ := by
    simp
  unfold realSlowBlock
  rw [Finset.sum_sub_distrib, he, exit_as_unsigned]
  have h0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, h0, h1]
  ring

/-- Entrywise complexification of the real unmarked slow matrix. -/
def realToComplexMatrix : RealMat →+* Mat := Complex.ofRealHom.mapMatrix

@[simp] theorem realToComplexMatrix_apply (A : RealMat) (i j : Fin 2) :
    realToComplexMatrix A i j = (A i j : ℂ) := rfl

theorem actualE_at_one_real (M : PhysicalThree) :
    actualE M 1 = realToComplexMatrix (realSlowBlock M) := by
  ext i j
  have hmarks : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hs : i.succ = j.succ ↔ i = j := ⟨fun h => Fin.succ_injective 2 h, congrArg Fin.succ⟩
  by_cases h : i = j <;>
    norm_num [actualE, Model.tilted, unsignedRate, hs, h, hmarks, realSlowBlock, Finset.sum_insert,
      Complex.ofReal_add, Complex.ofReal_sub] <;> ring

private def realEntry (i j : Fin 2) : RealMat →L[ℝ] ℝ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : RealMat →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private theorem realEntry_apply (i j : Fin 2) (A : RealMat) :
    realEntry i j A = A i j := rfl

theorem exp_matrix_entry_nonneg (A : RealMat) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ NormedSpace.exp A i j := by
  have hpow : ∀ n : ℕ, ∀ i j, 0 ≤ (A^n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      by_cases h : i = j <;> simp [h]
    | succ n hn =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hn i l) (hA l j)
  intro i j
  change 0 ≤ realEntry i j (NormedSpace.exp A)
  rw [NormedSpace.exp_eq_tsum ℝ]
  rw [(realEntry i j).map_tsum (NormedSpace.expSeries_summable' A)]
  exact tsum_nonneg fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow n i j)

private theorem exp_real_scalarMatrix (x : ℝ) :
    NormedSpace.exp (x • (1 : RealMat)) = Real.exp x • (1 : RealMat) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  simp only [Pi.exp_def, ← Real.exp_eq_exp_ℝ]

/-- Positivity of the exact real Metzler exponential; scalar shift only
moves the diagonal by a positive amount and does not change the state. -/
theorem exp_metzler_entry_nonneg (A : RealMat) (hA : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, 0 ≤ NormedSpace.exp A i j := by
  let x := max (-A 0 0) (-A 1 1)
  let B : RealMat := A + x • 1
  have hB : ∀ i j, 0 ≤ B i j := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      fin_cases i
      · exact neg_le_iff_add_nonneg'.mp (le_max_left _ _)
      · exact neg_le_iff_add_nonneg'.mp (le_max_right _ _)
    · simpa [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h] using hA i j h
  have heq : A = B + (-x) • 1 := by
    simp only [B, neg_smul]
    abel
  have hcomm : Commute B ((-x) • (1 : RealMat)) := (Commute.one_right B).smul_right _
  have hexp : NormedSpace.exp A = Real.exp (-x) • NormedSpace.exp B := by
    rw [heq, Matrix.exp_add_of_commute B _ hcomm, exp_real_scalarMatrix, Matrix.mul_smul, mul_one]
  intro i j
  rw [hexp]
  exact mul_nonneg (Real.exp_pos _).le (exp_matrix_entry_nonneg B hB i j)

theorem slow_exp_at_one_real (M : PhysicalThree) :
    NormedSpace.exp (actualE M 1) = realToComplexMatrix (NormedSpace.exp (realSlowBlock M)) := by
  have hc : Continuous realToComplexMatrix :=
    continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  rw [actualE_at_one_real]
  exact (NormedSpace.map_exp realToComplexMatrix hc (realSlowBlock M)).symm

/-- The actual analytically extended slow scalar has nonnegative real part
at 1, using only the two surviving nonnegative preparation coordinates.
No assumed convergence of the physical sequence at 1 is used. -/
theorem slow_visible_at_one_nonneg (M : PhysicalThree) :
    0 ≤ ((fun _ : Fin 2 => (1 : ℂ)) ⬝ᵥ
      (NormedSpace.exp (actualE M 1) *ᵥ slowPreparation M)).re := by
  rw [slow_exp_at_one_real]
  simp only [dotProduct, Matrix.mulVec_apply, one_mul, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  simp only [Matrix.row_apply, realToComplexMatrix_apply, slowPreparation,
    Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (exp_metzler_entry_nonneg _ (realSlowBlock_metzler M) i j)
    (M.preparation_nonneg j.succ)

end C153.BoundedLostMass
