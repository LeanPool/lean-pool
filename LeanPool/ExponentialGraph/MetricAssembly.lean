/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Tail
public import LeanPool.ExponentialGraph.Rounding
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
import Mathlib.Tactic.TypeStar

/-! # Measure-theoretic assembly of the final metric inequality

This module is a proof combinator. Its input is the summable exceptional-set
estimate, which has to be furnished by the arithmetic and analytic estimates.
It is not a proof of the manuscript's main theorem on its own.
-/

public section
namespace ExponentialGraph
open MeasureTheory Set
open scoped ENNReal

/-- At scale `M + 1`, a tuple of class `k + 1` is admissible if its joint degree
and degree times maximum height do not exceed that scale. -/
@[expose] def exceptionalSet {X : Type*} {n : ℕ} (Z : X → Fin n → ℂ) (S : Set X)
    (A : ℝ) (k : AlgebraicTuple n → ℕ) (a b : ℕ) : Set X :=
  {x ∈ S | ∃ γ : AlgebraicTuple n, k γ = a + 1 ∧ tupleDegree γ ≤ b + 1 ∧
    (tupleDegree γ : ℝ) * maxHeight γ ≤ (b + 1 : ℝ) ∧
    graphError (Z x) γ < Real.exp (-A * (a + 1 : ℝ) * (b + 1 : ℝ))}

/-- Bounds on the outer measures of exceptional sets over a countable cover
give an almost-everywhere bound for all algebraic tuples and all real scales. -/
theorem ae_graph_bound_of_exceptional {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {n : ℕ} (hn : 0 < n) (Z : X → Fin n → ℂ)
    (S : ℕ → Set X) (hcover : ∀ x, ∃ j, x ∈ S j)
    (A : ℝ) (hA : 0 < A) (k : AlgebraicTuple n → ℕ)
    (hkpos : ∀ γ, 0 < k γ)
    (hk : ∀ γ, k γ ^ (2 * n) ≤ (2 * n).factorial * tupleDegree γ)
    (hE : ∀ j, ∃ (J₀ : ℕ) (K : ℝ≥0∞), K ≠ ∞ ∧ ∀ a b, J₀ ≤ b →
      ν (exceptionalSet Z (S j) A k a b) ≤ K * ENNReal.ofReal
        (Real.exp (-2 * (a + 1 : ℝ) * (b + 1 : ℝ)))) :
    ∀ᵐ x ∂ν, ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (γ : AlgebraicTuple n) (μ : ℝ),
      max (M₀ : ℝ) (max (tupleDegree γ : ℝ) ((tupleDegree γ : ℝ) * maxHeight γ)) ≤ μ →
      Real.exp (-(2 * A * ((2 * n).factorial : ℝ) ^ (1 / (2 * (n : ℝ)))) *
        (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤ graphError (Z x) γ := by
  have htail : ∀ j, ∀ᵐ x ∂ν, ∃ J : ℕ, ∀ a b, J ≤ b →
      x ∉ exceptionalSet Z (S j) A k a b := by
    intro j
    obtain ⟨J₀, K, hK, h⟩ := hE j
    let E := fun a b ↦ if J₀ ≤ b then exceptionalSet Z (S j) A k a b else ∅
    have hb a b : ν (E a b) ≤ K * ENNReal.ofReal
        (Real.exp (-2 * (a + 1 : ℝ) * (b + 1 : ℝ))) := by
      by_cases hj : J₀ ≤ b
      · simpa only [E, ite_eq_left hj] using h a b hj
      · simp [E, hj]
    filter_upwards [ae_double_tail ν E K hK hb] with x hx
    obtain ⟨J, hJ⟩ := hx
    refine ⟨max J J₀, fun a b hb' ↦ ?_⟩
    simpa only [E, ite_eq_left ((le_max_right J J₀).trans hb')] using
      hJ a b ((le_max_left J J₀).trans hb')
  filter_upwards [ae_all_iff.mpr htail] with x hx
  obtain ⟨j, hj⟩ := hcover x
  obtain ⟨J, hJ⟩ := hx j
  have hscale (γ : AlgebraicTuple n) (M : ℕ) (hM : J + 1 ≤ M)
      (hMd : tupleDegree γ ≤ M) (hMh : (tupleDegree γ : ℝ) * maxHeight γ ≤ M) :
      Real.exp (-A * (k γ : ℝ) * M) ≤ graphError (Z x) γ := by
    apply le_of_not_gt
    intro hbad
    have hkk : k γ - 1 + 1 = k γ := by have := hkpos γ; omega
    have hMM : M - 1 + 1 = M := by omega
    apply hJ (k γ - 1) (M - 1) (by omega)
    refine ⟨hj, γ, hkk.symm, ?_, ?_, ?_⟩
    · simpa only [hMM] using hMd
    · norm_cast
      simpa only [hMM, Nat.cast_add, Nat.cast_one] using hMh
    · have hkkR : ((k γ - 1 : ℕ) : ℝ) + 1 = (k γ : ℝ) := by exact_mod_cast hkk
      have hMMR : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hMM
      rwa [hkkR, hMMR]
  refine ⟨J + 1, by omega, fun γ μ hμ ↦ ?_⟩
  exact bound_of_integer_scales hn A hA k (J + 1) (by omega) (Z x) hk hscale γ μ
    (le_max_left _ _ |>.trans hμ)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))

end ExponentialGraph
