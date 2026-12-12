/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.DeterminantBounds
public import LeanPool.ExponentialGraph.PrimitiveMinors
public import Mathlib.NumberTheory.Height.NumberField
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

/-! # Primitive minors at finite places -/

public section
namespace ExponentialGraph
open Matrix NumberField

private theorem finitePlace_int_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (b : ℤ) : v (b : K) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

/-- For a primitive system of integer minors, the maximum at each finite place is one. -/
theorem finitePlace_primitive_minors {K I J : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty (I → J)]
    (v : FinitePlace K) (A : Matrix I J ℤ) (hA : Function.Surjective A.mulVec) :
    (⨆ p : I → J, v ((A.submatrix id p).det : K)) = 1 := by
  classical
  apply le_antisymm (ciSup_le fun p ↦ finitePlace_int_le_one v _)
  obtain ⟨c, hc⟩ := exists_minors_sum_eq_one A hA
  have hcast : (∑ p : I → J, (c p : K) * ((A.submatrix id p).det : K)) = 1 := by
    exact_mod_cast hc
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  calc
    1 = v (∑ p : I → J, (c p : K) * ((A.submatrix id p).det : K)) := by rw [hcast, map_one]
    _ ≤ ⨆ p : I → J, v ((c p : K) * ((A.submatrix id p).det : K)) :=
      hv.apply_sum_univ_le
    _ ≤ _ := by
      apply ciSup_le
      intro p
      rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v _) (finitePlace_int_le_one v _)).trans
        (Finite.le_ciSup_of_le p le_rfl)

end ExponentialGraph
