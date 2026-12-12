/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.NumberTheory.Height.MvPolynomial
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

/-! # Local bounds for determinants with different bounds in each row -/

public section
namespace ExponentialGraph
open Matrix Finset Equiv

private theorem abv_det_term_le {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (v : AbsoluteValue K ℝ) (A : Matrix I I K) (B : I → NNReal)
    (hA : ∀ i j, v (A i j) ≤ B i) (σ : Perm I) :
    v (Perm.sign σ • ∏ i, A (σ i) i) ≤ ∏ i, (B i : ℝ) := by
  rw [v.map_units_int_smul, v.map_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) (fun i _ ↦ hA (σ i) i)).trans_eq
    (Equiv.prod_comp σ (fun i ↦ (B i : ℝ)))

/-- The ordinary triangle inequality costs a factorial in the local estimate. -/
theorem abv_det_le_rowBounds {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (v : AbsoluteValue K ℝ) (A : Matrix I I K) (B : I → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hA : ∀ i j, v (A i j) ≤ B i) :
    v A.det ≤ ((Fintype.card I).factorial : ℝ) * ∏ i, B i := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Perm I, v (Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Perm I, ∏ i, B i :=
      Finset.sum_le_sum (fun σ _ ↦ abv_det_term_le v A (fun i ↦ ⟨B i, hB i⟩) hA σ)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- At a nonarchimedean absolute value the same estimate has no factorial. -/
theorem nonarch_det_le_rowBounds {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (A : Matrix I I K) (B : I → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hA : ∀ i j, v (A i j) ≤ B i) :
    v A.det ≤ ∏ i, B i := by
  rw [Matrix.det_apply]
  exact (hv.apply_sum_univ_le).trans (ciSup_le (abv_det_term_le v A (fun i ↦ ⟨B i, hB i⟩) hA))

end ExponentialGraph
