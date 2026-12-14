/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool to share analysis across Lean Pool modules.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Ellipticity and entry bounds for a two-dimensional matrix of the form `A * A.transpose`. -/

@[expose] public section

namespace AVRegularity.Analysis

/-- Algebraic ellipticity: if `A F = 1` and the entries of `F` are bounded by `M`, then
`ξ·(AAᵀ)ξ ≥ (4M²+1)⁻¹|ξ|²`. -/
theorem metric_elliptic {F A : Matrix (Fin 2) (Fin 2) ℝ} (hAF : A * F = 1) {M : ℝ}
    (hM : ∀ i j, |F i j| ≤ M) (ξ : Fin 2 → ℝ) :
    (4 * M ^ 2 + 1)⁻¹ * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, (A * A.transpose) i j * ξ i * ξ j := by
  set η : Fin 2 → ℝ := fun k => ∑ i, A i k * ξ i with hη
  have hquad : ∑ i, ∑ j, (A * A.transpose) i j * ξ i * ξ j = ∑ k, η k ^ 2 := by
    simp only [hη, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  -- `ξ = Fᵀη`
  have hE : ∀ l i, A l 0 * F 0 i + A l 1 * F 1 i = if l = i then 1 else 0 := by
    intro l i
    have := congrFun (congrFun hAF l) i
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have e00 := hE 0 0
  have e01 := hE 0 1
  have e10 := hE 1 0
  have e11 := hE 1 1
  simp only [ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ite_false] at e00 e01 e10 e11
  have hξ0 : ξ 0 = ∑ k, F k 0 * η k := by
    simp only [hη, Fin.sum_univ_two]
    linear_combination (-(ξ 0)) * e00 - ξ 1 * e10
  have hξ1 : ξ 1 = ∑ k, F k 1 * η k := by
    simp only [hη, Fin.sum_univ_two]
    linear_combination (-(ξ 0)) * e01 - ξ 1 * e11
  have hξ : ∀ i, ξ i = ∑ k, F k i * η k := Fin.forall_fin_two.mpr ⟨hξ0, hξ1⟩
  have hMsq : ∀ i j, F i j ^ 2 ≤ M ^ 2 := fun i j => by
    have := hM i j
    have h0 : 0 ≤ |F i j| := abs_nonneg _
    nlinarith [sq_abs (F i j)]
  have hcs : ∀ i, ξ i ^ 2 ≤ 2 * M ^ 2 * ∑ k, η k ^ 2 := by
    intro i
    rw [hξ i]
    simp only [Fin.sum_univ_two]
    have h0 := hMsq 0 i
    have h1 := hMsq 1 i
    nlinarith [sq_nonneg (F 0 i * η 1 - F 1 i * η 0), sq_nonneg (η 0), sq_nonneg (η 1)]
  have hsum : ∑ i, ξ i ^ 2 ≤ 4 * M ^ 2 * ∑ k, η k ^ 2 := by
    simp only [Fin.sum_univ_two] at hcs ⊢
    nlinarith [hcs 0, hcs 1]
  rw [hquad]
  have hpos : 0 < 4 * M ^ 2 + 1 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  have hη0 : 0 ≤ ∑ k, η k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  nlinarith

/-- Entry bound of `AAᵀ` from an entry bound of `A`. -/
theorem metric_entry_le {A : Matrix (Fin 2) (Fin 2) ℝ} {N : ℝ} (hN : ∀ i j, |A i j| ≤ N)
    (i j : Fin 2) : |(A * A.transpose) i j| ≤ 2 * N ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0)
  calc |A i 0 * A j 0 + A i 1 * A j 1| ≤ |A i 0| * |A j 0| + |A i 1| * |A j 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ N * N + N * N := by
        gcongr <;> exact hN _ _
    _ = 2 * N ^ 2 := by ring

end AVRegularity.Analysis
