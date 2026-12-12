/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Integral maximal minors of a surjective matrix -/

public section
namespace ExponentialGraph
open Matrix Finset

/-- Expansion of a rectangular matrix product by multilinearity in its
columns. Repeated columns contribute zero, so no ordering on column subsets
is needed. -/
theorem det_rectangular_product {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [CommRing R] (A : Matrix I J R) (B : Matrix J I R) :
    (A * B).det = ∑ p : I → J, (∏ i, B (p i) i) * (A.submatrix id p).det := by
  classical
  calc
    (A * B).det = ∑ p : I → J, ∑ σ : Equiv.Perm I,
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
        Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.prod_mul_distrib]
      simp only [Matrix.submatrix_apply, id_eq]
      ring

/-- The maximal minors of an integer matrix surjective on integer vectors
admit an integer linear combination equal to one. -/
theorem exists_minors_sum_eq_one {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (hA : Function.Surjective A.mulVec) :
    ∃ c : (I → J) → ℤ, ∑ p, c p * (A.submatrix id p).det = 1 := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  refine ⟨fun p ↦ ∏ i, B (p i) i, ?_⟩
  rw [← det_rectangular_product, hB, Matrix.det_one]

end ExponentialGraph
