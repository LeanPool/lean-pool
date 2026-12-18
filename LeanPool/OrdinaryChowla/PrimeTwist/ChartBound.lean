/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartGraph

/-!
# A polynomial bound on the central drift

The proof descends in the degree. Each step discards only edges
touching large coefficients. The explicit loss in the drift threshold
is polynomial in the strip height and linear in the original error.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

/-- Constants depending only on the excess degree over two. -/
def chartConstant : ℕ → ℝ
  | 0 => 130 * coefficientLoss 2
  | n + 1 => chartConstant n *
      (1 + 260 * coefficientLoss (n + 3) * ((n + 3 : ℕ) : ℝ) ^ (n + 3))

theorem chartConstant_pos (n : ℕ) : 0 < chartConstant n := by
  induction n with
  | zero => exact mul_pos (by norm_num) (coefficientLoss_pos _)
  | succ n ih =>
    rw [chartConstant]
    have := coefficientLoss_pos (n + 3)
    positivity

/-- Margin controlling the chart estimate as a function of degree, radius and error. -/
def chartMargin (n : ℕ) (R F : ℝ) : ℝ :=
  chartConstant n * (R + 1) ^ (n + 1) * F

theorem margin_step (n : ℕ) (hR : 0 ≤ R) (hF : 0 < F) :
    chartMargin n R (nextError (n + 3) R F) ≤ chartMargin (n + 1) R F := by
  have hc := chartConstant_pos n
  have hh : nextError (n + 3) R F ≤
      (1 + 260 * coefficientLoss (n + 3) * ((n + 3 : ℕ) : ℝ) ^ (n + 3)) * (R + 1) * F := by
    unfold nextError chartCutoff
    linear_combination mul_nonneg hR hF.le
  rw [chartMargin, chartMargin, chartConstant]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq ?_)
  ring

theorem ChartGraph.bound (h : ChartGraph (n + 2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartMargin n R F ≤ |L t|) :
    edgeMass Q E V ≤ ((n : ℝ) + 1) * (6 * stripCost Q J) * (V.card : ℝ) := by
  classical
  induction n generalizing F V P with
  | zero =>
    obtain ⟨t, ht⟩ := hl
    have hh : chartMargin 0 R F = chartCutoff 2 R F := by
      rw [chartMargin, chartConstant, chartCutoff]; ring
    rw [hh] at ht
    simpa only [Nat.cast_zero, zero_add, one_mul] using h.base hp hs hF ⟨t, ht⟩
  | succ n ih =>
    let f := lowVertex (n + 3) R F P
    obtain ⟨t, ht⟩ := hl
    have hhi := h.high hp hs (by omega) hF
    have hlow := ih (h.lower hp (by omega) R) (nextError_pos hs.R_nonneg hF (n + 3))
      ⟨t, (margin_step n hs.R_nonneg hF).trans ht⟩
    rw [edgeMass_split Q E V f]
    refine (add_le_add hhi hlow).trans ?_
    have hV : ((V.filter f).card : ℝ) ≤ V.card := Nat.cast_le.mpr (card_filter_le _ _)
    have hc := stripCost_nonneg Q J
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (by positivity))).trans
      (le_of_eq ?_)
    push_cast
    ring

/-- A large drift on a graph with a polynomial correction forces a
small horizontal integer linear form as soon as the edge count exceeds
the strip bound. -/
theorem ChartGraph.small_drift (h : ChartGraph (n + 2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    ∀ t, |L t| < chartMargin n R F := by
  intro t
  by_contra! hlarge
  have hh := h.bound hp hs hF ⟨t, hlarge⟩
  have hc := stripCost_nonneg Q J
  apply hd.not_ge
  exact (hh.trans (mul_le_mul_of_nonneg_left (hp.card_bound V) (by positivity))).trans
    (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
