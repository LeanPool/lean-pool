/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeGaussianWick
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-dimensional centered Gaussian moments from native repeated-label
Wick, without a Gamma integral or an extra cached project. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Nat

namespace C173

private theorem chooseOne_same {A : Type} (a : A) (n : ℕ) :
    Call17.chooseOne (List.replicate (n+1) a) =
      List.replicate (n+1) (a,List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Call17.chooseOne, ih, List.map_replicate]
    simp only [List.replicate_succ]

private theorem occurrence_same {A : Type} (x : A → ℝ) (a : A) (n : ℕ) :
    Call29.occurrenceProduct x (List.replicate n a) = (x a)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ, mul_comm]

/-- Scalar centered Gaussian moment in the same probability measure as
the normalized static readout. -/
def centeredGaussianPowerIntegral (v : ℝ≥0) (n : ℕ) : ℝ :=
  ∫ x : ℝ, x^n ∂gaussianReal 0 v

private theorem occurrenceSingleton_eq_scalar (v : ℝ≥0) (n : ℕ) :
    gaussianOccurrenceMoment (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.diagonal fun _ ↦ (v:ℝ)) (List.replicate n 0) =
        centeredGaussianPowerIntegral v n := by
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (v:ℝ)
  have hC : C.PosSemidef := Matrix.posSemidef_diagonal_iff.2 (fun _ ↦ v.coe_nonneg)
  have hP := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (i := 0) hC
  have hL : HasLaw (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (gaussianReal 0 v) (multivariateGaussian 0 C) := by
    refine ⟨hP.measurable.aemeasurable,?_⟩
    simpa only [C, Pi.zero_apply, WithLp.ofLp_zero, Matrix.diagonal_apply_eq, Real.toNNReal_coe]
      using hP.map_eq
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ y^n) (gaussianReal 0 v) :=
    (measurable_id.pow_const n).aestronglyMeasurable
  change (∫ x, Call29.occurrenceProduct (fun i ↦ x i) (List.replicate n 0)
    ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) C) = _
  simp_rw [occurrence_same]
  exact hL.integral_comp hm

/-- Repeated physical occurrence recursion specializes to the standard
scalar Gaussian moment step. It counts all n+1 repeated choices. -/
theorem centered_gaussian_power_step (v : ℝ≥0) (n : ℕ) :
    centeredGaussianPowerIntegral v (n+2) =
      ((n+1 : ℕ):ℝ) * v * centeredGaussianPowerIntegral v n := by
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (v:ℝ)
  let z : EuclideanSpace ℝ (Fin 1) := 0
  have hC : C.PosSemidef := Matrix.posSemidef_diagonal_iff.2 (fun _ ↦ v.coe_nonneg)
  have hC00 : C 0 0 = v := Matrix.diagonal_apply_eq _ _
  have hz : z 0 = 0 := rfl
  have h := gaussian_occurrence_moment_recurrence z hC 0 (List.replicate (n+1) 0)
  rw [chooseOne_same, List.map_replicate, List.sum_replicate, hz, zero_mul, zero_add, hC00,
    ← List.replicate_succ] at h
  change gaussianOccurrenceMoment (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.diagonal fun _ ↦ (v:ℝ)) (List.replicate (n+2) 0) =
    (n+1) • ((v:ℝ)*gaussianOccurrenceMoment (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.diagonal fun _ ↦ (v:ℝ)) (List.replicate n 0)) at h
  rw [occurrenceSingleton_eq_scalar, occurrenceSingleton_eq_scalar, nsmul_eq_mul] at h
  rw [mul_assoc]
  exact h

private theorem gaussian_even_nonzero (v : ℝ≥0) (n : ℕ) :
    centeredGaussianPowerIntegral v (2*(n+1)) =
      (((2*n+1)‼ : ℕ):ℝ) * (v:ℝ)^(n+1) := by
  induction n with
  | zero =>
    simpa [centeredGaussianPowerIntegral, Nat.doubleFactorial] using
      centered_gaussian_power_step v 0
  | succ n ih =>
    have hidx : 2*(n+1+1) = 2*(n+1)+2 := by omega
    have hodd : 2*(n+1)+1 = 2*n+1+2 := by omega
    change centeredGaussianPowerIntegral v (2*(n+1+1)) =
      (((2*(n+1)+1)‼ : ℕ):ℝ) * (v:ℝ)^(n+1+1)
    rw [hidx, centered_gaussian_power_step, ih, hodd, Nat.doubleFactorial_add_two, Nat.cast_mul]
    simp only [pow_succ]
    ring

/-- Closed even Gaussian moment, already valid for zero variance, from the
verified native labeled-occurrence recurrence. -/
theorem centered_gaussian_even_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x^(2*n) ∂gaussianReal 0 v) =
      (((2*n-1)‼ : ℕ):ℝ) * (v:ℝ)^n := by
  cases n with
  | zero => simp [Nat.doubleFactorial]
  | succ n =>
    have hodd : 2*(n+1)-1 = 2*n+1 := by omega
    change centeredGaussianPowerIntegral v (2*(n+1)) =
      (((2*(n+1)-1)‼ : ℕ):ℝ) * (v:ℝ)^(n+1)
    rw [hodd]
    exact gaussian_even_nonzero v n

end C173
