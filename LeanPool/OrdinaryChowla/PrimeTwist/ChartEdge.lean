/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartInterpolation
public import LeanPool.OrdinaryChowla.PrimeTwist.StripBins

/-!
# From a chart edge to a coefficient layer

For degree two the prescribed slope enters the next coefficient.
At larger degrees the affine drift drops out of both tested coefficients.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {α : Type*} [Fintype α] {d : ℕ} {p q : ℝ[X]}
  {W L : α → ℝ} {K F Δ R : ℝ}

/-- Translated local charts agree up to an affine correction, with
the slope fixed by a lift of the displacement. -/
def ChartEdge (d : ℕ) (W L : α → ℝ) (K F Δ : ℝ) (p q : ℝ[X]) : Prop :=
  ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K Δ v ∧ ∀ i ∈ range (d + 1),
    |p.eval (i : ℝ) - q.eval ((i : ℝ) - Δ) - b - (∑ t, L t * v t) * i| ≤ F

/-- Loss in estimating the two highest coefficients from row evaluations. -/
def coefficientLoss (d : ℕ) : ℝ :=
  1 + (d : ℝ) * rowWeight d d + rowWeight d (d - 1)

theorem coefficientLoss_pos (d : ℕ) : 0 < coefficientLoss d := by
  have ht := rowWeight_nonneg d d
  have hn := rowWeight_nonneg d (d - 1)
  unfold coefficientLoss
  positivity

/-- Top coefficient multiplied by its degree. -/
def upperCoeff (d : ℕ) (p : ℝ[X]) : ℝ := d * p.coeff d

/-- Coefficient one degree below the top. -/
def lowerCoeff (d : ℕ) (p : ℝ[X]) : ℝ := p.coeff (d - 1)

/-- Linear contribution present only in the quadratic case. -/
def rowAt (d : ℕ) (L : α → ℝ) : α → ℝ := if d = 2 then L else 0

theorem ChartEdge.upper (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F) :
    |upperCoeff d p - upperCoeff d q| ≤ coefficientLoss d * F := by
  obtain ⟨v, b, _, hh⟩ := h
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d + 1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he d
  rw [chartError_top hd hq] at ht
  rw [upperCoeff, upperCoeff, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hF.le
  unfold coefficientLoss
  linarith [rowWeight_nonneg d (d - 1)]

theorem ChartEdge.layer (h : ChartEdge d W L K F Δ p q)
    (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hF : 0 < F)
    (hl : 128 * (R + 1) * (coefficientLoss d * F) ≤ |upperCoeff d p| ∨
      ∃ t, 128 * (R + 1) * (coefficientLoss d * F) ≤ |rowAt d L t|) :
    LayerTest W (rowAt d L) K R (coefficientLoss d * F) Δ
      (lowerCoeff d p - lowerCoeff d q) (upperCoeff d p) (upperCoeff d q) := by
  refine ⟨h.upper hd hp hq hF, hl, ?_⟩
  obtain ⟨v, b, hv, hh⟩ := h
  refine ⟨v, hv, ?_⟩
  let e := chartError p q Δ (∑ t, L t * v t) b
  have he : ∀ i ∈ range (d + 1), |e.eval (i : ℝ)| ≤ F := by
    simpa only [e, chartError_eval] using hh
  have ht := interpolate_coeff (chartError_degree hd hp hq) he (d - 1)
  rw [chartError_next hd hq] at ht
  have hid : ∑ t, rowAt d L t * v t = if d = 2 then ∑ t, L t * v t else 0 := by
    by_cases h : d = 2 <;> simp [rowAt, h]
  rw [hid]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hF.le)
  exact le_add_of_nonneg_left (by have := rowWeight_nonneg d d; positivity)

end Chowla.PrimeTwist.Spectrum
