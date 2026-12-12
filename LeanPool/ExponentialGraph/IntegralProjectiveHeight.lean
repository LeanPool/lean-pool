/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.MinorPlaces
public import LeanPool.ExponentialGraph.ProjectiveHeightBound
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar

/-! # Height of a primitive integral family of maximal minors -/

public section
namespace ExponentialGraph
open Matrix NumberField Finset

/-- The projective height of the maximal minors over a number field is the
largest absolute minor raised to the absolute field degree. -/
theorem mulHeight_integral_minors {K I J : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty (I → J)]
    (A : Matrix I J ℤ) (hA : Function.Surjective A.mulVec)
    (p₀ : I → J) (hp₀ : (A.submatrix id p₀).det ≠ 0)
    (hmax : ∀ p : I → J, (A.submatrix id p).det.natAbs ≤ (A.submatrix id p₀).det.natAbs) :
    Height.mulHeight (fun p : I → J ↦ ((A.submatrix id p).det : K)) =
      ((A.submatrix id p₀).det.natAbs : ℝ) ^ Module.finrank ℚ K := by
  classical
  let x : (I → J) → K := fun p ↦ ((A.submatrix id p).det : K)
  have hx : x ≠ 0 := by
    apply Function.ne_iff.mpr
    exact ⟨p₀, by change ((A.submatrix id p₀).det : K) ≠ 0; exact_mod_cast hp₀⟩
  have harch (v : InfinitePlace K) (p : I → J) :
      v (x p) = ((A.submatrix id p).det.natAbs : ℝ) := by
    rw [show x p = ((A.submatrix id p).det : K) from rfl, InfinitePlace.map_intCast,
      Int.norm_eq_abs,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [NumberField.mulHeight_eq hx]
  have hf (v : FinitePlace K) : (⨆ p, v (x p)) = 1 :=
    finitePlace_primitive_minors v A hA
  simp_rw [hf, finprod_one, mul_one]
  have hs (v : InfinitePlace K) : (⨆ p, v (x p)) = ((A.submatrix id p₀).det.natAbs : ℝ) := by
    apply le_antisymm
    · apply ciSup_le
      intro p
      rw [harch]
      exact_mod_cast hmax p
    · exact Finite.le_ciSup_of_le p₀ (harch v p₀).ge
  simp_rw [hs]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

end ExponentialGraph
