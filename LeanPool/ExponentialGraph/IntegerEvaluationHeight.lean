/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.EvaluationMinorHeight
public import LeanPool.ExponentialGraph.Liouville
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar

/-! # Height and modulus of integral sums of monomials -/

public section
namespace ExponentialGraph
open NumberField Finset

/-- The height of an integral sum of monomials is bounded by the logarithm
of its coefficient one-norm and the heights of the input coordinates. -/
theorem logHeight_integral_monomial_sum {K J V : Type*} [Field K] [NumberField K]
    [Fintype J] [Fintype V] [Nonempty J]
    (z : V → K) (e : J → V → ℕ) (a : ℕ) (he : ∀ j v, e j v ≤ a)
    (c : J → ℤ) (H : ℝ) (hH : 1 ≤ H) (hc : ∑ j, |(c j : ℝ)| ≤ H) :
    Height.logHeight₁ (∑ j, (c j : K) * ∏ v, z v ^ e j v) ≤
      (Module.finrank ℚ K : ℝ) * Real.log H + a * ∑ v, Height.logHeight₁ (z v) := by
  classical
  let y : K := ∑ j, (c j : K) * ∏ v, z v ^ e j v
  let x : Fin 2 → K := ![y, 1]
  have hx : x ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [x]⟩
  have ha (v : InfinitePlace K) (i : Fin 2) : v (x i) ≤ H * ∏ j, max (v (z j)) 1 ^ a := by
    fin_cases i
    · change v y ≤ _
      calc
        _ ≤ ∑ j, v ((c j : K) * ∏ k, z k ^ e j k) := v.val.sum_le _ _
        _ ≤ ∑ j, |(c j : ℝ)| * ∏ k, max (v (z k)) 1 ^ a := by
          apply Finset.sum_le_sum
          intro j _
          rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (local_monomial_bound v.val z (e j) a (he j))
            (abs_nonneg _)
        _ = _ * _ := Finset.sum_mul .. |>.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    · change v (1 : K) ≤ _
      rw [map_one]
      exact one_le_mul_of_one_le_of_one_le hH (Finset.one_le_prod₀ fun j _ ↦
        one_le_pow₀ (le_max_right _ _))
  have hf (v : FinitePlace K) (i : Fin 2) : v (x i) ≤ ∏ j, max (v (z j)) 1 ^ a := by
    fin_cases i
    · change v y ≤ _
      have hv : IsNonarchimedean v.val := FinitePlace.add_le v
      apply hv.apply_sum_univ_le.trans (ciSup_le fun j ↦ ?_)
      rw [v.val.map_mul]
      have hcj : v.val (c j : K) ≤ 1 := hv.apply_intCast_le_one
        (by rw [v.val.map_zero, v.val.map_one]; exact zero_le_one) v.val.map_one v.val.map_neg
      exact (mul_le_of_le_one_left (v.val.nonneg _) hcj).trans
        (local_monomial_bound v.val z (e j) a (he j))
    · change v (1 : K) ≤ _
      rw [map_one]
      exact Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ (le_max_right _ _)
  have hb := mulHeight_le_of_local x hx z a H (zero_le_one.trans hH) ha hf
  change Height.mulHeight ![y, (1 : K)] ≤ _ at hb
  rw [← Height.mulHeight₁_eq_mulHeight] at hb
  have hlog := Real.log_le_log (Height.mulHeight₁_pos y) hb
  rw [Real.log_mul (pow_ne_zero _ (zero_lt_one.trans_le hH).ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Height.mulHeight₁_ne_zero (z j))),
    Real.log_pow, Real.log_prod (fun j _ ↦ pow_ne_zero _ (Height.mulHeight₁_ne_zero (z j)))] at hlog
  simp_rw [Real.log_pow, ← Height.logHeight₁_eq_log_mulHeight₁, ← Finset.mul_sum] at hlog
  exact hlog

end ExponentialGraph
