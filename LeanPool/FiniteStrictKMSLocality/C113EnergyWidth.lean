/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiagonalGibbs

/-! Exact energy-range commutator bound used by source Theorem A.
Real energy bounds are explicit; no assumed commutator estimate or spectral
width inequality is used. This is standard norm algebra, credited as such. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace C113.EnergyWidth
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The commutator of the diagonal Hamiltonian with an operator. -/
def commutator (E : n → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  C113.diagonalHamiltonian E * A - A * C113.diagonalHamiltonian E

theorem centered_hamiltonian_norm (E : n → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hE : ∀ i, lo ≤ E i ∧ E i ≤ hi) :
    ‖C113.diagonalHamiltonian (fun i => E i - (lo+hi)/2)‖ ≤ (hi-lo)/2 := by
  rw [C113.diagonalHamiltonian, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ (hi-lo)/2)).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith [(hE i).1,(hE i).2]

theorem commutator_energy_range (E : n → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hE : ∀ i, lo ≤ E i ∧ E i ≤ hi) (A : Matrix n n ℂ) :
    ‖commutator E A‖ ≤ (hi-lo)*‖A‖ := by
  let C := C113.diagonalHamiltonian (fun i => E i-(lo+hi)/2)
  have he : C = C113.diagonalHamiltonian E - (((lo+hi)/2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [C,C113.diagonalHamiltonian]
    · simp [C,C113.diagonalHamiltonian,h]
  have hc : commutator E A = C*A-A*C := by
    rw [he,commutator,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    simp only [one_mul,mul_one]
    abel
  have hn := centered_hamiltonian_norm E lo hi hlh hE
  change ‖C‖ ≤ (hi-lo)/2 at hn
  rw [hc]
  calc
    ‖C*A-A*C‖ ≤ ‖C*A‖+‖A*C‖ := norm_sub_le _ _
    _ ≤ ‖C‖*‖A‖+‖A‖*‖C‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (hi-lo)*‖A‖ := by
      have h := mul_le_mul_of_nonneg_right hn (norm_nonneg A)
      nlinarith

end C113.EnergyWidth
