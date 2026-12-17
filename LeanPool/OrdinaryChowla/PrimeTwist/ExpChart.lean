/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ExpPoly

/-!
# Replacing exponential charts by polynomial charts

Taylor truncation at the coefficient growth exponent gives an error
depending only on that exponent and the number of frequencies.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A : ℕ} {Y u : ℝ} {f : ℝ → ℝ}

/-- A finite sum of affine multiples of real exponentials with
polynomially bounded coefficients away from the zero frequency. -/
def ExpChart (N A : ℕ) (Y : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    (∀ i ∈ range (N + 1), i ≠ 0 → |a i| ≤ Y ^ A ∧ |b i| ≤ Y ^ A) ∧
    ∀ u, f u = ∑ i ∈ range (N + 1), (a i + b i * u) * Real.exp ((i : ℝ) / Y * u)

/-- Total error bound for replacing the chart exponentials by polynomials. -/
def chartApproxError (N A : ℕ) : ℝ := ((N + 1 : ℕ) : ℝ) * expPolyCost N A

theorem chartApproxError_nonneg (N A : ℕ) : 0 ≤ chartApproxError N A :=
  mul_nonneg (Nat.cast_nonneg _) (expPolyCost_nonneg _ _)

theorem ExpChart.approximate (h : ExpChart N A Y f) (hY : 1 ≤ Y)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ p : ℝ[X], p.natDegree ≤ A + 2 ∧ ∀ u, |u| ≤ ((A + 3 : ℕ) : ℝ) →
      |f u - p.eval u| ≤ chartApproxError N A := by
  obtain ⟨a, b, hab, he⟩ := h
  let g := fun i : ℕ => affineExpPoly A (a i) (b i) ((i : ℝ) / Y)
  refine ⟨∑ i ∈ range (N + 1), g i, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => affineExpPoly_degree _ _ _ _
  · intro u hu
    rw [he, eval_finsetSum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (N + 1), expPolyCost N A := by
        refine sum_le_sum fun i hi => affineExp_error hY hN
          (Nat.le_of_lt_succ (mem_range.mp hi)) ?_ ?_ hu
        · exact fun h => (hab i hi h).1
        · exact fun h => (hab i hi h).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, chartApproxError]

end Chowla.PrimeTwist.Spectrum
