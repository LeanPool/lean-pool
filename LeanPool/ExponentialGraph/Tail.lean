/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar

/-! # Double Borel–Cantelli estimate

The indices are `k + 1` and `M + 1`, so both are positive. The lemma
requires no measurability assumption on the events: the Mathlib bound
uses their outer measures.
-/

public section

namespace ExponentialGraph

open MeasureTheory Filter
open scoped ENNReal

/-- Exponential bounds in the product of two positive indices are summable.
Consequently, almost surely no event occurs with its second index large,
uniformly in its first index. -/
theorem ae_double_tail {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (E : ℕ → ℕ → Set α) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hE : ∀ k M, ν (E k M) ≤ K * ENNReal.ofReal
       (Real.exp (-2 * (k + 1 : ℝ) * (M + 1 : ℝ)))) :
    ∀ᵐ x ∂ν, ∃ J : ℕ, ∀ k M, J ≤ M → x ∉ E k M := by
  let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1))
  have hr : r < 1 := by
    dsimp [r]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum : (∑' k : ℕ, r ^ k) < ∞ := tsum_geometric_lt_top.mpr hr
  have hpair : (∑' p : ℕ × ℕ, ν (E p.1 p.2)) < ∞ := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, K * (r ^ p.1 * r ^ p.2) := by
        apply tsum_le_tsum
        rintro ⟨k, M⟩
        refine (hE k M).trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ K from zero_le))
        change ENNReal.ofReal (Real.exp (-2 * (k + 1 : ℝ) * (M + 1 : ℝ))) ≤ r ^ k * r ^ M
        rw [← pow_add]
        dsimp [r]
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) M)]
      _ = K * ((∑' k : ℕ, r ^ k) * ∑' M : ℕ, r ^ M) := by
        rw [ENNReal.tsum_mul_left, tsum_prod (f := fun k M : ℕ ↦ r ^ k * r ^ M)]
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
      _ < ∞ := ENNReal.mul_lt_top hK.lt_top (ENNReal.mul_lt_top hsum hsum)
  have hfinite := ae_finite_setOfPred_mem (μ := ν) (s := fun p : ℕ × ℕ ↦ E p.1 p.2)
    hpair.ne
  filter_upwards [hfinite] with x hx
  let s := hx.toFinset
  refine ⟨s.sup Prod.snd + 1, fun k M hM hmem ↦ ?_⟩
  have hp : (k, M) ∈ s := hx.mem_toFinset.mpr hmem
  have hp' : M ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
  omega

end ExponentialGraph
