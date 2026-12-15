/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Moments
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A uniform exponential moment for walks joining columns at distance at most three scales. -/

@[expose] public section

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

/-- A lattice walk together with both of its endpoint vertices. -/
abbrev VariationWalk := Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y

/-- Walks whose initial cut, transverse interval and longitudinal displacement are prescribed.
-/
def variationCell (μ : PtNorm 1) (t l a b d : ℝ) : Set VariationWalk :=
  {π | (π.1.1 : ℝ) = a ∧ b ≤ lineOffset t 0 π.1 ∧
    lineOffset t 0 π.1 ≤ b + scaleW μ l t ∧ ((π.2.1 - π.1).1 : ℝ) = d}

/-- Positive part of the normalized cost deficit plus the transverse displacement charge. -/
noncomputable def variationScore (μ : PtNorm 1) (t l c : ℝ) (π : VariationWalk) (T : ℝ) : ℝ :=
  max 0 ((tangentLine μ t (deriv (slopeCost μ) t) (π.2.1 - π.1) - T) / scaleR μ l t +
    c * |lineOffset t 0 (π.2.1 - π.1)| / scaleW μ l t)

/-- Exponential weight assigned to the score of a walk in the variation estimate. -/
noncomputable def variationWeight (μ : PtNorm 1) (t l c lam : ℝ) (π : VariationWalk) (T : ℝ) : ℝ≥0∞
  :=
  ENNReal.ofReal (Real.exp (lam * variationScore μ t l c π T))

theorem variation_weight_antitone (μ : PtNorm 1) (t l c lam : ℝ) (π : VariationWalk)
    (hq : 0 < scaleR μ l t) (hlam : 0 < lam) :
    Antitone (variationWeight μ t l c lam π) := by
  intro T U h
  unfold variationWeight variationScore
  gcongr

theorem variation_cell_moment (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ lam K : ℝ, 0 < lam ∧ 1 ≤ K ∧
    ∀ (μ : PtNorm 1) (t l : ℝ), 1 ≤ l → 0 < scaleR μ l t →
    (∀ a b v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + l ∧ b ≤ lineOffset t 0 x ∧
        lineOffset t 0 x ≤ b + scaleW μ l t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π <
          c * |lineOffset t 0 (y - x)| / scaleR μ l t +
          c * (max (-((y - x).1 : ℝ)) 0 / l) * scaleR μ l t -
          C * (v + max ((y - x).1 : ℝ) 0 / l) * scaleR μ l t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v)))) →
    ∀ a b d : ℝ, 0 ≤ d → d ≤ 3 * l →
      (∫⁻ ω, ⨆ (π : VariationWalk) (_ : π ∈ variationCell μ t l a b d),
        variationWeight μ t l c lam π (walkCost ω π.2.2 : ℝ) ∂P) ≤ ENNReal.ofReal K := by
  obtain ⟨lam, K, hlam, hK, hmoment⟩ := variation_lintegral_exp_le P hC hc hC
  refine ⟨lam, K, hlam, hK, ?_⟩
  intro μ t l hl hq htail a b d hd hd'
  apply hmoment
  · apply Measurable.iSup
    intro π
    apply Measurable.iSup
    intro _
    have hT := CurvatureVariance.Infra.FPP.measurable_walkCost_real π.2.2
    unfold variationWeight variationScore
    exact (measurable_const.mul (measurable_const.max
      (((measurable_const.sub hT).div_const _).add_const _))).exp.ennreal_ofReal
  · intro n
    have hv : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    refine (measure_mono ?_).trans (htail a b (n + 1) hv)
    intro ω hω
    simp only [Set.mem_ofPred_eq, lt_iSup_iff] at hω
    obtain ⟨π, hπ, hbig⟩ := hω
    rcases π with ⟨x, y, π⟩
    rcases hπ with ⟨ha, hb, hb', hdx⟩
    have hV : C * ((n : ℝ) + 4) < variationScore μ t l c ⟨x, y, π⟩ (walkCost ω π : ℝ) := by
      exact (mul_lt_mul_iff_right₀ hlam).1
        (Real.exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hbig))
    have hC4 : 0 ≤ C * ((n : ℝ) + 4) := by positivity
    rw [variationScore, max_def] at hV
    split at hV
    · dsimp only at ha hb hb' hdx hV
      refine ⟨x, y, π, ha.ge, ?_, hb, hb', ?_⟩
      · linarith only [ha, hl]
      have hforward : d / l ≤ 3 := (div_le_iff₀ (by linarith : 0 < l)).2 (by linarith)
      have hh := mul_lt_mul_of_pos_right hV hq
      have hcancel (Y : ℝ) : c * Y / scaleW μ l t * scaleR μ l t = c * Y / scaleR μ l t := by
        unfold scaleW
        field_simp
      rw [add_mul, div_mul_cancel₀ _ hq.ne', hcancel] at hh
      rw [reducedCost, hdx, max_eq_right (neg_nonpos.mpr hd), max_eq_left hd,
        zero_div, mul_zero, zero_mul, add_zero]
      have hcost := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hforward ((n : ℝ) + 1)) hC.le) hq.le
      linarith only [hh, hcost,
        show (n : ℝ) + 1 + 3 = n + 4 by ring]
    · linarith only [hV, hC4]

end FPPCurvature
