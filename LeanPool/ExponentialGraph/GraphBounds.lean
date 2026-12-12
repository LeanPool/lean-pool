/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Definitions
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

/-! # Bounds for the graph and nearby points -/

public section
namespace ExponentialGraph

/-- The exponential coordinate has a uniform strictly positive modulus in a vertical strip. -/
theorem exp_norm_ge_of_re_ge {R : ℝ} {z : ℂ} (h : -R ≤ z.re) :
    Real.exp (-R) ≤ ‖Complex.exp z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr h

/-- The two blocks of the graph lie in the radius `exp (2R)` polydisc over the standard real
  cube. -/
theorem graph_norm_le_exp {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin n → ℂ}
    (hre : ∀ i, |(x i).re| ≤ R) (him : ∀ i, |(x i).im| ≤ R) :
    ‖graph x‖ ≤ Real.exp (2 * R) := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).2
  intro j
  cases j with
  | inl i =>
    change ‖x i‖ ≤ Real.exp (2 * R)
    calc
      ‖x i‖ ≤ |(x i).re| + |(x i).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * R := by linarith only [hre i, him i]
      _ ≤ Real.exp (2 * R) := (Real.add_one_le_exp _).trans' (by linarith)
  | inr i =>
    change ‖Complex.exp (x i)‖ ≤ Real.exp (2 * R)
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hre i)).2, hR])

/-- Any tuple closer than `exp (-R)` on the real cube has no zero exponential coordinate. -/
theorem exponential_coordinate_ne_zero {n : ℕ} {R : ℝ} {x : Fin n → ℂ}
    (hre : ∀ i, -R ≤ (x i).re) {γ : AlgebraicTuple n}
    (hγ : graphError x γ < Real.exp (-R)) (i : Fin n) : (γ (Sum.inr i) : ℂ) ≠ 0 := by
  intro h0
  have h := norm_le_pi_norm (graph x - fun j ↦ (γ j : ℂ)) (Sum.inr i)
  change ‖Complex.exp (x i) - (γ (Sum.inr i) : ℂ)‖ ≤ graphError x γ at h
  rw [h0, sub_zero] at h
  exact ((exp_norm_ge_of_re_ge (hre i)).trans h).not_gt hγ

end ExponentialGraph
