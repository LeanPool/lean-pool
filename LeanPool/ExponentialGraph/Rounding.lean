/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.TupleField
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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # Rounding the real height parameter

This is the last, purely numerical step of the manuscript. It is not the
statement of the main theorem: the integer-scale exclusion must be proved
by the arithmetic and measure argument.
-/

public section
namespace ExponentialGraph

/-- An exclusion at every positive integer scale transfers to every real scale.
`k` is the least relation degree in the manuscript's application. -/
theorem bound_of_integer_scales {n : ℕ} (hn : 0 < n) (A : ℝ) (hA : 0 < A)
    (k : AlgebraicTuple n → ℕ) (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (x : Fin n → ℂ)
    (hk : ∀ γ, k γ ^ (2 * n) ≤ (2 * n).factorial * tupleDegree γ)
    (hscale : ∀ γ (M : ℕ), M₀ ≤ M → tupleDegree γ ≤ M →
      (tupleDegree γ : ℝ) * maxHeight γ ≤ M →
      Real.exp (-A * (k γ : ℝ) * M) ≤ graphError x γ) :
    ∀ γ (μ : ℝ), (M₀ : ℝ) ≤ μ → (tupleDegree γ : ℝ) ≤ μ →
      (tupleDegree γ : ℝ) * maxHeight γ ≤ μ →
      Real.exp (-(2 * A * ((2 * n).factorial : ℝ) ^ (1 / (2 * (n : ℝ)))) *
        (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤ graphError x γ := by
  intro γ μ hμ₀ hμd hμh
  have hμone : (1 : ℝ) ≤ μ := (by exact_mod_cast hM₀ : (1 : ℝ) ≤ M₀).trans hμ₀
  let M := ⌈μ⌉₊
  have hp : μ ≤ (M : ℝ) := Nat.le_ceil _
  have hM : (M : ℝ) ≤ 2 * μ := by
    have ht : (M : ℝ) < μ + 1 := Nat.ceil_lt_add_one (by linarith only [hμone])
    linarith only [hμone, ht]
  refine le_trans ?_ (hscale γ M (by exact_mod_cast hμ₀.trans hp)
    (by exact_mod_cast hμd.trans hp) (hμh.trans hp))
  apply Real.exp_le_exp.mpr
  let m := 2 * n
  have hm : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := Nat.mul_pos (by decide) hn
    exact_mod_cast this
  have hkn : (0 : ℝ) ≤ k γ := Nat.cast_nonneg _
  have hkp : (k γ : ℝ) ^ ((m : ℝ)) ≤ (m.factorial : ℝ) * (tupleDegree γ : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hk γ
  have hroot := (Real.le_rpow_inv_iff_of_pos hkn (by positivity) hm).2 hkp
  rw [Real.mul_rpow (by positivity) (by positivity), ← one_div] at hroot
  push_cast [m] at hroot
  have h2 : A * (k γ : ℝ) * (M : ℝ) ≤
      A * (((2 * n).factorial : ℝ) ^ (1 / (2 * (n : ℝ))) *
        (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ)))) * (2 * μ) := by gcongr
  linarith only [h2]

end ExponentialGraph
