/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartEdge

/-!
# Lowering the degree of a translated chart

Once both top coefficients are small, removing them changes the
sampled edge error by a controlled amount. The sampling range decreases
by one, so all translated evaluation points remain in the previous range.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R A x : ℝ}

/-- Remove the term of degree `d` from a polynomial. -/
def withoutTop (d : ℕ) (p : ℝ[X]) := p - C (p.coeff d) * X ^ d

theorem degree_withoutTop (hp : p.natDegree ≤ d) : (withoutTop d p).natDegree ≤ d - 1 := by
  have hd : (C (p.coeff d) * X ^ d).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (by simp)
  refine natDegree_le_pred ((natDegree_sub_le_iff_left hd).mpr hp) ?_
  simp [withoutTop, coeff_C_mul]

theorem eval_withoutTop (d : ℕ) (p : ℝ[X]) (x : ℝ) :
    (withoutTop d p).eval x = p.eval x - p.coeff d * x ^ d := by
  simp [withoutTop]

theorem eval_top_le (hd : 1 ≤ d) (ha : |upperCoeff d p| ≤ A) (hx : |x| ≤ d) :
    |p.coeff d * x ^ d| ≤ A * (d : ℝ) ^ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [upperCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at ha
  have hp := (le_mul_of_one_le_left (abs_nonneg _) hd').trans ha
  rw [abs_mul, abs_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hx d)
    (by positivity) ((abs_nonneg _).trans hp)

/-- Threshold for treating the scaled top coefficient as small. -/
def chartCutoff (d : ℕ) (R F : ℝ) : ℝ := 130 * (R + 1) * (coefficientLoss d * F)

/-- Error allowance after removing the top coefficient. -/
def nextError (d : ℕ) (R F : ℝ) : ℝ :=
  F + 2 * chartCutoff d R F * (d : ℝ) ^ d

theorem chartCutoff_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < chartCutoff d R F := by
  have := coefficientLoss_pos d
  unfold chartCutoff
  positivity

theorem nextError_pos (hR : 0 ≤ R) (hF : 0 < F) (d : ℕ) :
    0 < nextError d R F := by
  have := chartCutoff_pos hR hF d
  unfold nextError
  positivity

theorem ChartEdge.lower (h : ChartEdge d W L K F Δ p q)
    (hd : 1 ≤ d) (hΔ : |Δ| ≤ 1)
    (hp : |upperCoeff d p| ≤ chartCutoff d R F)
    (hq : |upperCoeff d q| ≤ chartCutoff d R F) :
    ChartEdge (d - 1) W L K (nextError d R F) Δ (withoutTop d p) (withoutTop d q) := by
  obtain ⟨v, b, hv, he⟩ := h
  refine ⟨v, b, hv, ?_⟩
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ d := by
    have := mem_range.mp hi
    exact_mod_cast (show i + 1 ≤ d by omega)
  have hi₁ : |(i : ℝ)| ≤ d := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hi₂ : |(i : ℝ) - Δ| ≤ d := (abs_sub _ _).trans
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  have hx := eval_top_le hd hp hi₁
  have hy := eval_top_le hd hq hi₂
  have hei := he i (mem_range.mpr (by have := mem_range.mp hi; omega))
  rw [eval_withoutTop, eval_withoutTop, nextError, abs_le]
  rw [abs_le] at hx hy hei
  constructor <;> linarith

end Chowla.PrimeTwist.Spectrum
