/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Moments
public import Mathlib.Probability.Moments.Variance

/-!
# Finite-range variance bound for local column costs

Local costs separated by at least four rows depend on disjoint edge strips.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A covariance is bounded above by a shared second-moment bound. -/
theorem covariance_le_secondMoment {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {K : ℝ} (hXK : ∫ ω, X ω ^ 2 ∂P ≤ K) (hYK : ∫ ω, Y ω ^ 2 ∂P ≤ K) :
    covariance X Y P ≤ K := by
  have hx := variance_le_expectation_sq hX.aestronglyMeasurable
  have hy := variance_le_expectation_sq hY.aestronglyMeasurable
  have hz := variance_nonneg (X := X - Y) (μ := P)
  rw [variance_sub hX hY] at hz
  simp only [Pi.pow_apply] at hx hy
  linarith only [hx, hy, hz, hXK, hYK]

/-- The variance of `N` variables with dependence range three is at most `7 N K`. -/
theorem variance_sum_le {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {K : ℝ}
    (hK : 0 ≤ K) (hXK : ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ K)
    (hind : ∀ i j, i + 4 ≤ j → IndepFun (X i) (X j) P) (N : ℕ) :
    variance (fun ω => ∑ i ∈ Finset.range N, X i ω) P ≤ 7 * N * K := by
  classical
  rw [variance_fun_sum' (fun i _ => hX i)]
  have hrow i : (∑ j ∈ Finset.range N, covariance (X i) (X j) P) ≤ 7 * K := by
    let S := (Finset.range N).filter fun j => ¬ (i + 4 ≤ j ∨ j + 4 ≤ i)
    have hzero j (hjN : j ∈ Finset.range N) (hj : j ∉ S) : covariance (X i) (X j) P = 0 := by
      have hfar : i + 4 ≤ j ∨ j + 4 ≤ i := by
        by_contra hfar
        exact hj (Finset.mem_filter.2 ⟨hjN, hfar⟩)
      rcases hfar with h | h
      · exact (hind i j h).covariance_eq_zero (hX i) (hX j)
      · exact (hind j i h).symm.covariance_eq_zero (hX i) (hX j)
    have hcard : S.card ≤ 7 := by
      have hsub : S ⊆ Finset.Icc (i - 3) (i + 3) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_Icc]
        omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc ∑ j ∈ Finset.range N, covariance (X i) (X j) P
        = ∑ j ∈ S, covariance (X i) (X j) P :=
          (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
      _ ≤ ∑ _j ∈ S, K := Finset.sum_le_sum fun j _ =>
        covariance_le_secondMoment (hX i) (hX j) (hXK i) (hXK j)
      _ = S.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 7 * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK
  calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, covariance (X i) (X j) P
      ≤ ∑ _i ∈ Finset.range N, 7 * K := Finset.sum_le_sum fun i _ => hrow i
    _ = 7 * N * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

variable {Q : Measure AhlbergHoffman.Config} {F : Measure ℝ≥0}

/-- Vertical bypass costs on disjoint row strips are independent, with atoms allowed. -/
theorem indepFun_vCost (hQ : IsIIDWeights Q F) (i j k : ℤ) (hjk : j + 4 ≤ k) :
    IndepFun (fun ω => (Shape.vCost ω (i, j) : ℝ))
      (fun ω => (Shape.vCost ω (i, k) : ℝ)) Q := by
  have hj := Shape.measurable_cylinderEvents_of_dependsOn
    (Shape.measurable_vCost (i, j)) (Shape.dependsOn_vCost (i, j))
  have hk := Shape.measurable_cylinderEvents_of_dependsOn
    (Shape.measurable_vCost (i, k)) (Shape.dependsOn_vCost (i, k))
  apply indepFun_iff_measure_inter_preimage_eq_mul.2
  intro s t hs ht
  exact (Indep_iff _ _ _).1 (Shape.indep_cylinderEvents hQ (Shape.disjoint_rowStrip hjk))
    _ _ ((measurable_coe_nnreal_real.comp hj) hs) ((measurable_coe_nnreal_real.comp hk) ht)

end AhlbergHoffman.Strict.BoundaryMean
