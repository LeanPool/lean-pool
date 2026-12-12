/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.HeightExtension
import Mathlib.Tactic.ReduceModChar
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
import Mathlib.Tactic.TypeStar

/-! # Lower bound at a fixed complex embedding -/

public section
namespace ExponentialGraph
open NumberField

/-- The modulus at any complex embedding is bounded by the exponential of the
unnormalized height. The archimedean term is nonnegative and occurs with
multiplicity at least one. -/
theorem norm_embedding_le_exp_height {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ Real.exp (Height.logHeight₁ z) := by
  classical
  by_cases hz : φ z = 0
  · simp [hz, Real.exp_nonneg]
  have hp : 0 < ‖φ z‖ := norm_pos_iff.mpr hz
  let v := InfinitePlace.mk φ
  have ha : Real.posLog (v z) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) := by
    calc
      _ = 1 * Real.posLog (v z) := (one_mul _).symm
      _ ≤ (v.mult : ℝ) * Real.posLog (v z) :=
        mul_le_mul_of_nonneg_right InfinitePlace.one_le_mult Real.posLog_nonneg
      _ ≤ _ := Finset.single_le_sum (f := fun w : InfinitePlace K ↦
          (w.mult : ℝ) * Real.posLog (w z)) (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
            Real.posLog_nonneg)
        (Finset.mem_univ v)
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace K, Real.posLog (w z) :=
    finsum_nonneg (fun _ ↦ Real.posLog_nonneg)
  suffices h : Real.log ‖φ z‖ ≤ Height.logHeight₁ z by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr h
  rw [NumberField.logHeight₁_eq]
  exact (le_max_right 0 (Real.log ‖φ z‖)).trans (ha.trans (le_add_of_nonneg_right hfin))

/-- For a nonzero element, applying the upper bound to its inverse gives the
Liouville lower bound at the chosen complex embedding. -/
theorem exp_neg_height_le_norm_embedding {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {z : K} (hz : z ≠ 0) :
    Real.exp (-Height.logHeight₁ z) ≤ ‖φ z‖ := by
  have h := norm_embedding_le_exp_height φ z⁻¹
  rw [map_inv₀, norm_inv, Height.logHeight₁_inv] at h
  have hp : 0 < ‖φ z‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hz)
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hp).2 h

end ExponentialGraph
