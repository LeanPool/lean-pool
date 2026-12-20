/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorAdditiveDynkin

/-! # Native Selector Quadratic Symbol -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

/-- The frequency vector assembled from the horizontal functional and selector frequency. -/
def freq : Axis → ℝ :=
  Sum.elim (fun i => θ (Pi.single i 1)) (fun _ => l)
/-- The linear pairing between a frequency vector and a drift vector. -/
def lin (w v : Axis → ℝ) :=
  ∑ i, v i * w i
/-- The quadratic form of a matrix evaluated on the frequency vector. -/
def quad (w : Axis → ℝ) (M : A3) :=
  ∑ i, ∑ j, M i j * w i * w j

theorem theta_expansion (x : CellVector) : (∑ i, x i * θ (Pi.single i 1)) = θ x := by
  have e : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [_root_.map_sum, _root_.map_smul, smul_eq_mul] using congrArg θ e

theorem linear_block (s : SelectorCircle) :
    lin (freq θ l) (R.b s) = ∑ k, R.rate s k * θ (R.J k) := by
  simp only [lin, Fintype.sum_sum_type, Recipe.b, selectorFlux, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, freq, mixedFlux,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_assoc, ← Finset.mul_sum, theta_expansion]

theorem quad_one (k : ι) :
    (∑ i, ∑ j, blockA R.σ k i j * θ (Pi.single i 1) * θ (Pi.single j 1)) =
      ∑ a, θ (R.σ k a) ^ 2 / 2 := by
  unfold blockA
  simp only [Matrix.of_apply, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [show
      ∀ j : Fin 2,
        (∑ i, ∑ a, R.σ k a i * R.σ k a j / 2 * θ (Pi.single i 1) * θ (Pi.single j 1)) =
          (∑ a, ∑ i, R.σ k a i * R.σ k a j / 2 * θ (Pi.single i 1) * θ (Pi.single j 1))
      from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← theta_expansion θ (R.σ k a), pow_two, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intros
  ring

theorem quad_block (s : SelectorCircle) :
    quad (freq θ l) (R.A s) = (∑ k, R.rate s k * ∑ a, θ (R.σ k a) ^ 2 / 2) + R.γ * l ^ 2 := by
  simp only [quad, Fintype.sum_sum_type, Recipe.A, selectorBlock, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.of_apply,
    Fintype.sum_unique, freq, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · simp_rw [← quad_one R θ, Finset.mul_sum]
    change (∑ i, ∑ j, mixedMatrix _ _ i j * _ * _) = _
    simp only [mixedMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    simp only [mul_assoc]
  · ring

theorem symbol_eq (z : SelectorCircle) :
    symbol R θ l z = (lin (freq θ l) (R.b z) : ℂ) * I - (quad (freq θ l) (R.A z) : ℂ) := by
  rw [linear_block, quad_block]
  have hγ : (Real.sqrt (2 * R.γ) * l) ^ 2 = 2 * R.γ * l ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) R.hγ.le)]
  unfold symbol amount
  rw [← Complex.ofReal_pow, hγ]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  ring

theorem phi_eq (q : Pt) :
    phi R θ l q = (lin (freq θ l) (R.v q) : ℂ) * I - (quad (freq θ l) (R.M q) : ℂ) := by
  rw [phi, symbol_eq, Complex.real_smul]
  simp only [Recipe.M, Recipe.v, lin, quad, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul]
  ring
end Restart
end C201.AppendixB.Selector.Common
