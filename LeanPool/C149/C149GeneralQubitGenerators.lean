/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitFrameGeometry

/-!
Rank and spectral cases for the qubit rate generators and their singleton representations.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitGenerators
open C149.DRE43ThresholdSupport C149.GeneralActiveRates
open C149.DRE41.PhysicalWitness C149.DRE44OnePlane
open C149.DRE41.InputLog

/-- One original eigenvector, retained as a genuine unit singleton frame. -/
def columnFrame (F : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 1) ℂ := fun j _ => (F : Matrix (Fin 2) (Fin 2) ℂ) j i

theorem columnFrame_isometry (F : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    (columnFrame F i)ᴴ*columnFrame F i=1 := by
  ext a b
  have hab : a=b := Subsingleton.elim _ _
  subst b
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i)
    (Unitary.coe_star_mul_self F)
  simpa [columnFrame,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

/-- A nonnegative two-point spectrum is zero, singleton, or faithful. -/
theorem spectrum_cases (g : Fin 2 → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∀ i,g i=0) ∨ (∃ i,0< g i ∧ ∀ j,j≠i → g j=0) ∨ (∀ i,0< g i) := by
  by_cases h0 : g 0=0
  · by_cases h1 : g 1=0
    · exact Or.inl (by intro i; fin_cases i <;> assumption)
    · exact Or.inr (Or.inl ⟨1,lt_of_le_of_ne (hg 1) (Ne.symm h1),by
        intro j hj
        fin_cases j
        · exact h0
        · exact (hj rfl).elim⟩)
  · by_cases h1 : g 1=0
    · exact Or.inr (Or.inl ⟨0,lt_of_le_of_ne (hg 0) (Ne.symm h0),by
        intro j hj
        fin_cases j
        · exact (hj rfl).elim
        · exact h1⟩)
    · exact Or.inr (Or.inr (by
        intro i
        fin_cases i
        · exact lt_of_le_of_ne (hg 0) (Ne.symm h0)
        · exact lt_of_le_of_ne (hg 1) (Ne.symm h1)))

theorem rateMatrix_isUnit_of_positive (F : Matrix.unitaryGroup (Fin 2) ℂ)
    (g : Fin 2 → ℝ) (hg : ∀ i, 0 < g i) : IsUnit (rateMatrix F g) := by
  apply IsUnit.mul
  · apply IsUnit.mul
    · exact Unitary.isUnit_coe
    · apply Matrix.isUnit_diagonal.mpr
      apply Pi.isUnit_iff.mpr
      intro i
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (hg i).ne')
  · exact (Matrix.isUnit_conjTranspose _).mpr Unitary.isUnit_coe

theorem rateMatrix_zero_iff (F : Matrix.unitaryGroup (Fin 2) ℂ)
    (g : Fin 2 → ℝ) : rateMatrix F g=0 ↔ ∀ i,g i=0 := by
  constructor
  · intro h i
    have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      (F : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*A*(F : Matrix (Fin 2) (Fin 2) ℂ)) h
    have he : (F : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*rateMatrix F g*
        (F : Matrix (Fin 2) (Fin 2) ℂ)=Matrix.diagonal (fun j => (g j:ℂ)) := by
      calc
        _ = ((F : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*F)*
            Matrix.diagonal (fun j => (g j:ℂ))*
            ((F : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*F) := by simp only [rateMatrix,Matrix.mul_assoc]
        _ = _ := by
          rw [show (F : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*F=1 from Unitary.coe_star_mul_self F]
          simp
    rw [he] at hh
    have hi := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A i i).re) hh
    simpa using hi
  · intro h
    simp [rateMatrix,h]

/-- Compatibility with a faithful generator forces the other label to vanish. -/
theorem faithful_left_forces_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (F0 F1 : Matrix.unitaryGroup (Fin 2) ℂ) (g0 g1 : Fin 2 → ℝ)
    (hg0 : ∀ i, 0 < g0 i) (hcompat : rateMatrix F0 g0 * tau p q * rateMatrix F1 g1 = 0) :
    ∀ i,g1 i=0 := by
  have htau := (C149.DRE44.QubitFaithfulExactLower.tau_faithful p q hp hq hpq).1.isUnit
  exact (rateMatrix_zero_iff F1 g1).mp
    (((rateMatrix_isUnit_of_positive F0 g0 hg0).mul htau).mul_left_cancel (by
      simpa using hcompat))

/-- The singleton source generator uses its original complex eigenvector. -/
theorem rateMatrix_eq_singleton (F : Matrix.unitaryGroup (Fin 2) ℂ)
    (g : Fin 2 → ℝ) (i : Fin 2) (h : ∀ j, j ≠ i → g j = 0) :
    rateMatrix F g=rawExponent (columnFrame F i) (fun _ => g i) := by
  ext a b
  simp only [rateMatrix,rawExponent,Matrix.mul_apply,Matrix.diagonal_apply,
    Matrix.conjTranspose_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Fin.sum_univ_one,columnFrame]
  have ht (j : Fin 2) :
      (F : Matrix (Fin 2) (Fin 2) ℂ) a j*(g j:ℂ)*star ((F : Matrix (Fin 2) (Fin 2) ℂ) b j)=
        if j=i then (F : Matrix (Fin 2) (Fin 2) ℂ) a i*(g i:ℂ)*
          star ((F : Matrix (Fin 2) (Fin 2) ℂ) b i) else 0 := by
    by_cases hj : j=i
    · subst j; simp
    · simp [h j hj,hj]
  calc
    _ = ∑ j : Fin 2, if j=i then (F : Matrix (Fin 2) (Fin 2) ℂ) a i*(g i:ℂ)*
          star ((F : Matrix (Fin 2) (Fin 2) ℂ) b i) else 0 :=
      Finset.sum_congr rfl (fun j _ => ht j)
    _ = _ := by simp

end C149.GeneralQubitGenerators
