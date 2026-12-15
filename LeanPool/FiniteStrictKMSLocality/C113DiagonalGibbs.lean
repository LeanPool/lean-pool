/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113KMSCompletion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Actual diagonal Hamiltonian exponential and normalized Gibbs bridge.
The Hamiltonian eigenbasis is explicit; arbitrary unitary transport and
complete positivity/primitivity of the generated semigroup remain separate.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder
namespace C113
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal Hamiltonian for the given basis energies. -/
def diagonalHamiltonian (E : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ (E i : ℂ))
/-- The square-root Boltzmann weight of a basis state. -/
def gibbsMass (β : ℝ) (E : n → ℝ) (i : n) : ℝ := Real.exp (-β * E i / 2)
/-- The sum of the Boltzmann weights over the basis states. -/
def partitionFunction (β : ℝ) (E : n → ℝ) : ℝ := ∑ i, Real.exp (-β * E i)
/-- The normalized diagonal Gibbs state of the given basis energies. -/
def diagonalGibbs (β : ℝ) (E : n → ℝ) : Matrix n n ℂ :=
  ((partitionFunction β E : ℂ)⁻¹) •
    NormedSpace.exp ((-β : ℂ) • diagonalHamiltonian E)

lemma exp_diagonal_real (f : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i ↦ (f i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.exp (f i) : ℂ)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

theorem modularDiagonal_eq_hamiltonian_exp (β : ℝ) (E : n → ℝ) :
    modularDiagonal (gibbsMass β E) =
      NormedSpace.exp ((-β / 2 : ℂ) • diagonalHamiltonian E) := by
  have hd : (-β / 2 : ℂ) • diagonalHamiltonian E =
      Matrix.diagonal (fun i ↦ ((-β * E i / 2 : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalHamiltonian]
      ring
    · simp [diagonalHamiltonian, h]
  rw [hd, exp_diagonal_real]
  rfl

lemma exp_ratio_tanh (a b : ℝ) :
    (Real.exp b - Real.exp a) / (Real.exp a + Real.exp b) =
      Real.tanh ((b - a) / 2) := by
  let c := (a + b) / 2
  let t := (b - a) / 2
  have ha : Real.exp a = Real.exp c * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c, t]
    ring
  have hb : Real.exp b = Real.exp c * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c, t]
    ring
  rw [ha, hb, Real.tanh_eq]
  change (Real.exp c * Real.exp t - Real.exp c * Real.exp (-t)) /
      (Real.exp c * Real.exp (-t) + Real.exp c * Real.exp t) =
    (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))
  have hc := (Real.exp_pos c).ne'
  have hsum : Real.exp t + Real.exp (-t) ≠ 0 := (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne'
  have hsum' : Real.exp c * Real.exp (-t) + Real.exp c * Real.exp t ≠ 0 :=
    (add_pos (mul_pos (Real.exp_pos c) (Real.exp_pos (-t)))
      (mul_pos (Real.exp_pos c) (Real.exp_pos t))).ne'
  field_simp
  ring

omit [Fintype n] [DecidableEq n] in
theorem thermalCompletion_eq_tanh (β : ℝ) (E : n → ℝ) (Q : Matrix n n ℂ) :
    thermalCompletion (gibbsMass β E) Q =
      fun i j ↦ (Complex.I / 2) *
        (Real.tanh (β * (E i - E j) / 4) : ℂ) * Q i j := by
  ext i j
  have h := exp_ratio_tanh (-β * E i / 2) (-β * E j / 2)
  have ht : ((-β * E j / 2) - (-β * E i / 2)) / 2 = β * (E i - E j) / 4 := by ring
  rw [ht] at h
  dsimp [thermalCompletion, gibbsMass]
  congr 2
  exact_mod_cast h

lemma gibbs_weight_square (β : ℝ) (E : n → ℝ) :
    modularDiagonal (gibbsMass β E) * modularDiagonal (gibbsMass β E) =
      NormedSpace.exp ((-β : ℂ) • diagonalHamiltonian E) := by
  have hd : (-β : ℂ) • diagonalHamiltonian E =
      Matrix.diagonal (fun i ↦ ((-β * E i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalHamiltonian]
    · simp [diagonalHamiltonian, h]
  rw [hd, exp_diagonal_real]
  simp only [modularDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp only [gibbsMass, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

omit [DecidableEq n] in
lemma partitionFunction_pos [Nonempty n] (β : ℝ) (E : n → ℝ) :
    0 < partitionFunction β E := by
  unfold partitionFunction
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

omit [DecidableEq n] in
lemma generator_smul (B : Matrix n n ℂ) {k : Type*} [Fintype k]
    (L : k → Matrix n n ℂ) (a : ℂ) (X : Matrix n n ℂ) :
    generator B L (a • X) = a • generator B L X := by
  simp only [generator, noiseMap, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, smul_sub, smul_add, smul_smul]
  module

theorem diagonal_gibbs_stationary {k : Type*} [Fintype k]
    (β : ℝ) (E : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ a, modularDiagonal (gibbsMass β E) * (L a)ᴴ =
      L a * modularDiagonal (gibbsMass β E)) :
    generator (thermalCompletion (gibbsMass β E) (jumpIntensity L)) L
      (diagonalGibbs β E) = 0 := by
  obtain ⟨_, _, _, _, hs⟩ := diagonal_kms_completion (gibbsMass β E)
    (fun i ↦ Real.exp_pos _) L hL
  rw [gibbs_weight_square] at hs
  rw [diagonalGibbs, generator_smul, hs, smul_zero]

lemma diagonalGibbs_eq_diagonal (β : ℝ) (E : n → ℝ) :
    diagonalGibbs β E = Matrix.diagonal
      (fun i ↦ ((Real.exp (-β * E i) / partitionFunction β E : ℝ) : ℂ)) := by
  have hd : (-β : ℂ) • diagonalHamiltonian E =
      Matrix.diagonal (fun i ↦ ((-β * E i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalHamiltonian]
    · simp [diagonalHamiltonian, h]
  rw [diagonalGibbs, hd, exp_diagonal_real]
  ext i j
  by_cases h : i = j
  · subst j
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · simp [h]

theorem diagonalGibbs_posDef [Nonempty n] (β : ℝ) (E : n → ℝ) :
    (diagonalGibbs β E).PosDef := by
  rw [diagonalGibbs_eq_diagonal]
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast div_pos (Real.exp_pos _) (partitionFunction_pos β E)

theorem diagonalGibbs_trace [Nonempty n] (β : ℝ) (E : n → ℝ) :
    Matrix.trace (diagonalGibbs β E) = 1 := by
  rw [diagonalGibbs_eq_diagonal, Matrix.trace_diagonal]
  norm_cast
  rw [← Finset.sum_div]
  exact div_self (partitionFunction_pos β E).ne'

/-- Actual positive normalized Gibbs state is stationary for the centered positive lift. -/
theorem positive_intensity_gibbs_stationary [Nonempty n]
    (β : ℝ) (E : n → ℝ) {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    let m := gibbsMass β E
    let C := centeredLift (modularDiagonal m) Q
    (diagonalGibbs β E).PosDef ∧ Matrix.trace (diagonalGibbs β E) = 1 ∧
      generator (thermalCompletion m (Cᴴ * C)) (fun _ : Unit ↦ C)
        (diagonalGibbs β E) = 0 := by
  dsimp only
  have hM := modularDiagonal_posDef (gibbsMass β E) (fun i ↦ Real.exp_pos _)
  refine ⟨diagonalGibbs_posDef β E, diagonalGibbs_trace β E, ?_⟩
  have hs := diagonal_gibbs_stationary β E
    (fun _ : Unit ↦ centeredLift (modularDiagonal (gibbsMass β E)) Q)
    (fun _ ↦ centeredLift_modular hM hQ.posSemidef)
  simpa only [jumpIntensity, Finset.univ_unique, Finset.sum_singleton] using hs

end
end C113
