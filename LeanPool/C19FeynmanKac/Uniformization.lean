/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Exact Poisson uniformization of the imaginary-time semigroup -/

@[expose] public section

open scoped Matrix.Norms.Operator

namespace C19FeynmanKac

noncomputable section

/-- The Poisson coefficient for the number of trial jumps. -/
def poissonWeight (s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-s) * (s ^ n / (n.factorial : ℝ))

/-- These are the normalized Poisson masses at every nonnegative time. -/
theorem poissonWeight_hasSum_one {s : ℝ} (hs : 0 ≤ s) :
    HasSum (poissonWeight s) 1 := by
  unfold poissonWeight
  let r : NNReal := ⟨s, hs⟩
  have hr : (r : ℝ) = s := rfl
  have hh := ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [hr] at hh
  simpa only [mul_div_assoc] using hh

theorem poissonWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ poissonWeight s n := by
  unfold poissonWeight
  positivity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Independent of positivity, an operator of the form λ(P − 1) exponentiates
to a Poisson mixture of the fixed-length transition operators. -/
theorem poisson_uniformization_hasSum (P : A) (s : ℝ) :
    HasSum (fun n : ℕ => poissonWeight s n • P ^ n)
      (NormedSpace.exp (s • (P - 1))) := by
  have hc : Commute (s • P) (algebraMap ℝ A (-s)) := Algebra.commute_algebraMap_right _ _
  have hsplit : s • (P - 1) = s • P + algebraMap ℝ A (-s) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]
  have hball (x : A) :
      x ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℝ A).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hr (x : ℝ) :
      x ∈ Metric.eball (0 : ℝ) (NormedSpace.expSeries ℝ ℝ).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have he : NormedSpace.exp (algebraMap ℝ A (-s)) =
      algebraMap ℝ A (NormedSpace.exp (-s)) :=
    (NormedSpace.algebraMap_exp_comm_of_mem_ball (-s) (hr (-s))).symm
  have hseries := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (s • P) (hball _)
  rw [hsplit, NormedSpace.exp_add_of_commute_of_mem_ball hc (hball _) (hball _),
    he, ← Algebra.commutes, ← Algebra.smul_def]
  convert hseries.const_smul (NormedSpace.exp (-s)) using 1
  funext n
  rw [smul_pow, smul_smul, smul_smul, ← Real.exp_eq_exp_ℝ]
  congr 1
  unfold poissonWeight
  ring

theorem poisson_uniformization (P : A) (s : ℝ) :
    NormedSpace.exp (s • (P - 1)) =
      ∑' n : ℕ, poissonWeight s n • P ^ n :=
  (poisson_uniformization_hasSum P s).tsum_eq.symm

end
end C19FeynmanKac
