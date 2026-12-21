/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Stationary bounded observations and converging node samples -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace C201.AppendixB.Path

private theorem norm_finite_average_le {n : ℕ} (hn : 0 < n)
    (f : Fin n → ℝ) {C : ℝ} (hC : ∀ k, ‖f k‖ ≤ C) :
    ‖(∑ k, f k) / (n : ℝ)‖ ≤ C := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_div, Real.norm_eq_abs (n : ℝ), abs_of_pos hnR, div_le_iff₀ hnR]
  calc
    ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ ↦ hC k
    _ = C * (n : ℝ) := by simp [mul_comm]

/-- Uniform convergence at all sampled dates gives convergence of the
expected observations. The matching samples from the stationary limit
have exactly the same mean at every mesh size. -/
theorem native_stationary_sampled_observation_mean_tendsto {Ω S E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [CompactSpace S] [PseudoMetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ → ℕ)
    (hn : ∀ j, 0 < n j) (τ : ∀ j, Fin (n j) → S) (A : ∀ j, Fin (n j) → Ω → E) (X : S → Ω → E)
    (hA : ∀ j k, Measurable (A j k)) (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hU : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k, dist (X (τ j k) ω) (A j k ω) < ε)
    (energy : E → ℝ) (hcont : Continuous energy) {C m : ℝ} (hC : ∀ x, ‖energy x‖ ≤ C)
    (hm : ∀ t, (∫ ω, energy (X t ω) ∂P) = m) :
    Tendsto (fun j ↦ (∫ ω, ∑ k, energy (A j k ω) ∂P) / (n j : ℝ)) atTop (𝓝 m) := by
  let D (j : ℕ) (k : Fin (n j)) (ω : Ω) := energy (A j k ω) - energy (X (τ j k) ω)
  let R (j : ℕ) (ω : Ω) := (∑ k, D j k ω) / (n j : ℝ)
  have aMeas (j : ℕ) (k : Fin (n j)) : Measurable (fun ω ↦ energy (A j k ω)) :=
    hcont.measurable.comp (hA j k)
  have xMeas (t : S) : Measurable (fun ω ↦ energy (X t ω)) := hcont.measurable.comp (hX t)
  have aInt (j : ℕ) (k : Fin (n j)) : Integrable (fun ω ↦ energy (A j k ω)) P :=
    (integrable_const C).mono' (aMeas j k).aestronglyMeasurable (.of_forall fun _ ↦ hC _)
  have xInt (t : S) : Integrable (fun ω ↦ energy (X t ω)) P :=
    (integrable_const C).mono' (xMeas t).aestronglyMeasurable (.of_forall fun _ ↦ hC _)
  have dInt (j : ℕ) (k : Fin (n j)) : Integrable (D j k) P := (aInt j k).sub (xInt (τ j k))
  have rMeas (j : ℕ) : Measurable (R j) := by
    apply Measurable.div _ measurable_const
    exact Finset.measurable_fun_sum _ fun k _ ↦ (aMeas j k).sub (xMeas (τ j k))
  have rBound (j : ℕ) (ω : Ω) : ‖R j ω‖ ≤ C + C :=
    norm_finite_average_le (hn j) _ fun k ↦
      (norm_sub_le _ _).trans (add_le_add (hC (A j k ω)) (hC (X (τ j k) ω)))
  have rLimit : ∀ᵐ ω ∂P, Tendsto (fun j ↦ R j ω) atTop (𝓝 0) := by
    filter_upwards [hXc, hU] with ω hωc hωu
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨r, hr⟩ := (isCompact_range hωc).isBounded.subset_closedBall (X (τ 0 ⟨0, hn 0⟩) ω)
    let x₀ := X (τ 0 ⟨0, hn 0⟩) ω
    let K := Metric.closedBall x₀ (r + 1)
    have hK : IsCompact K := isCompact_closedBall _ _
    obtain ⟨δ, hδ, hEt⟩ :=
      Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous hcont.continuousOn) (ε / 2) (by positivity)
    filter_upwards [hωu (min δ 1) (lt_min hδ zero_lt_one)] with j hj
    rw [dist_zero_right]
    refine (norm_finite_average_le (hn j) (C := ε / 2) _ fun k ↦ ?_).trans_lt (by linarith)
    have hxr : dist (X (τ j k) ω) x₀ ≤ r := hr (mem_range_self (τ j k))
    have hxK : X (τ j k) ω ∈ K := Metric.mem_closedBall.2 (by linarith)
    have haK : A j k ω ∈ K :=
      Metric.mem_closedBall.2
        (by
          have hd := (hj k).trans_le (min_le_right δ 1)
          have ht := dist_triangle (A j k ω) (X (τ j k) ω) x₀
          rw [dist_comm (A j k ω) (X (τ j k) ω)] at ht
          linarith)
    have he := hEt _ hxK _ haK ((hj k).trans_le (min_le_left δ 1))
    simpa only [D, ← dist_eq_norm, dist_comm] using he.le
  have rIntegral : Tendsto (fun j ↦ ∫ ω, R j ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (f := fun _ ↦ 0) (fun _ ↦ C + C)
        (fun j ↦ (rMeas j).aestronglyMeasurable) (integrable_const _)
        (fun j ↦ .of_forall (rBound j)) rLimit)
  have integral_readback (j : ℕ) :
    (∫ ω, R j ω ∂P) = (∫ ω, ∑ k, energy (A j k ω) ∂P) / (n j : ℝ) - m := by
    dsimp only [R]
    rw [integral_div, integral_finsetSum _ (fun k _ ↦ dInt j k),
      integral_finsetSum _ (fun k _ ↦ aInt j k)]
    have hd (k : Fin (n j)) : (∫ ω, D j k ω ∂P) = (∫ ω, energy (A j k ω) ∂P) - m :=
      (integral_sub (aInt j k) (xInt (τ j k))).trans (congrArg (_ - ·) (hm (τ j k)))
    simp_rw [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (hn j).ne']
  have h := rIntegral.add (tendsto_const_nhds (x := m))
  simpa only [integral_readback, sub_add_cancel, zero_add] using h

end C201.AppendixB.Path
