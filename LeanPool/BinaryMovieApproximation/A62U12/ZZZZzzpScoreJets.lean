/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzoRecordCost
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZdOrderedMesh
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Supports the binary-movie formalization, beginning with `shiftJet`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
/-- Matrix implementing translation of a quadratic polynomial’s argument by `a`. -/
def shiftJet (a : ℝ) : Mat (Fin 3) := !![1,a,a^2;0,1,2*a;0,0,1]
/-- Matrix implementing differentiation on degree-two polynomial coefficients. -/
def diffJet : Mat (Fin 3) := !![0,1,0;0,0,2;0,0,0]
theorem jet_shift_zero : shiftJet 0=1 := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [shiftJet,Matrix.one_apply]
theorem jet_shift_add (a b : ℝ) : shiftJet a*shiftJet b=shiftJet (a+b) := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [shiftJet,Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring
theorem shift_exp (a : ℝ) : exp (a • diffJet)=shiftJet a := by
  let Q := a • diffJet
  have nil : Q^3=0 := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [Q,diffJet,pow_succ,Matrix.mul_apply,
        Fin.sum_univ_succ]
  have vanish (n : ℕ) (hn : n ∉ Finset.range 3) : ((n.factorial:ℝ)⁻¹) • Q^n=0 := by
    have h : 3≤n := Nat.le_of_not_gt (by simpa using hn)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [pow_add,nil]
  change exp Q = shiftJet a
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Q ^ n) = shiftJet a
  rw [tsum_eq_sum vanish]
  ext i j;fin_cases i <;> fin_cases j <;>
    norm_num [Q,shiftJet,diffJet,Finset.sum_range_succ,pow_succ,Matrix.mul_apply,
        Fin.sum_univ_succ,Matrix.one_apply] <;> ring
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Augment each hidden state with a coefficient index of a quadratic polynomial. -/
abbrev JetSite (X : Type*) := Σ _ : X, Fin 3
/-- No-jump operator for the three polynomial coefficients at a state. -/
def stillBlock (i : X) : Mat (Fin 3) := (-exitSlope C i) • diffJet+(-exits C i) • 1
/-- Block-diagonal no-jump generator on the augmented state and polynomial coefficients. -/
def stillGen : Mat (JetSite X) := blockDiagonal' (fun i => stillBlock C i)
theorem still_flow (t : ℝ) :
    propM (stillGen C) t=blockDiagonal' (fun i => Real.exp (-exits C i*t) • shiftJet
      (-exitSlope C i*t)) := by
  rw [propM, stillGen, ← blockDiagonal'_smul, Matrix.exp_blockDiagonal']
  apply congrArg blockDiagonal'
  funext i
  refine (Pi.coe_exp _ i).trans ?_
  simp only [Pi.smul_apply, stillBlock, smul_add, smul_smul]
  have h₁ : t * -exitSlope C i = -exitSlope C i * t := mul_comm _ _
  have h₂ : t * -exits C i = -exits C i * t := mul_comm _ _
  rw [h₁, h₂]
  exact (exp_shift _ _).trans (congrArg _ (shift_exp _))
end A62U12.Ideal
