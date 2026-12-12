/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Exceptional
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # Metric simultaneous approximation on the exponential graph -/

public section
namespace ExponentialGraph
open MeasureTheory Set
open scoped ENNReal

/-- Theorem 1 of the manuscript. A single positive constant works in the
given dimension for both Lebesgue measures and all complex algebraic approximants. -/
theorem metric_simultaneous_approximation (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ x : Fin n → ℝ ∂volume, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
        ∀ (γ : AlgebraicTuple n) (μ : ℝ),
          max (M₀ : ℝ) (max (tupleDegree γ : ℝ) ((tupleDegree γ : ℝ) * maxHeight γ)) ≤ μ →
          Real.exp (-c * (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤
            graphError (fun i ↦ (x i : ℂ)) γ) ∧
      (∀ᵐ x : Fin n → ℂ ∂volume, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
        ∀ (γ : AlgebraicTuple n) (μ : ℝ),
          max (M₀ : ℝ) (max (tupleDegree γ : ℝ) ((tupleDegree γ : ℝ) * maxHeight γ)) ≤ μ →
          Real.exp (-c * (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤ graphError x γ) := by
  obtain ⟨C, hC, hE⟩ := exceptional_bounds hn
  let A := distanceLoss n C
  have hA : 0 < A := by
    have h := distanceLoss_ge n hC
    have h' := loss_ge n C
    change 0 < distanceLoss n C
    linarith
  have hp (γ : AlgebraicTuple n) : 0 < boxClass hn γ := (boxClass_spec hn γ).1
  have hk (γ : AlgebraicTuple n) : boxClass hn γ ^ (2 * n) ≤ (2 * n).factorial * tupleDegree γ :=
    (boxClass_spec hn γ).2.2.2.1.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  refine ⟨2 * A * ((2 * n).factorial : ℝ) ^ (1 / (2 * (n : ℝ))), by positivity, ?_, ?_⟩
  · have hcover (x : Fin n → ℝ) : ∃ j : ℕ, x ∈ realCube n j := by
      obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
      have hnorm (i : Fin n) : |x i| ≤ (j : ℝ) := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hj
      exact ⟨j, fun i ↦ (abs_le.mp (hnorm i)).1, fun i ↦ (abs_le.mp (hnorm i)).2⟩
    apply ae_graph_bound_of_exceptional volume hn realEmbed (fun j ↦ realCube n j)
      hcover A hA (boxClass hn) hp hk
    intro j
    obtain ⟨K, hK, hh⟩ := hE j (Nat.cast_nonneg j)
    exact ⟨2 * j, K, hK, fun a b hb ↦ (hh a b (by exact_mod_cast Nat.succ_le_succ hb)).1⟩
  · let S : ℕ → Set (Fin n → ℂ) := fun j ↦ {x | inCube j x}
    have hcover (x : Fin n → ℂ) : ∃ j : ℕ, x ∈ S j := by
      obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
      exact ⟨j, fun i ↦ (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm x i).trans hj),
        fun i ↦ (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm x i).trans hj)⟩
    apply ae_graph_bound_of_exceptional volume hn id S hcover A hA (boxClass hn) hp hk
    intro j
    obtain ⟨K, hK, hh⟩ := hE j (Nat.cast_nonneg j)
    exact ⟨2 * j, K, hK, fun a b hb ↦ (hh a b (by exact_mod_cast Nat.succ_le_succ hb)).2⟩

end ExponentialGraph
