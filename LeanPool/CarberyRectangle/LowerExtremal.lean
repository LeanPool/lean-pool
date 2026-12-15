/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Extrema
public import LeanPool.CarberyRectangle.OverlapSecond
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Lower bound over all Lebesgue-measurable sets

The Fubini argument can be applied to a Borel subset of full measure. The
rectangle bound for the original set also bounds every rectangle in that
subset. This preserves the full class in the infimum.
-/

public section
namespace Carbery
open Set MeasureTheory Real

/-- A scale-free area bound for every positive-measure subset of the square. -/
theorem rectangle_log_bound {E : Set (ℝ × ℝ)} (hm : NullMeasurableSet E volume)
    (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1) (hα : 0 < (volume E).toReal) :
    0 < maxRectangleArea E ∧ (volume E).toReal ^ 2 ≤
      maxRectangleArea E * (log (1 / maxRectangleArea E) + 6) := by
  obtain ⟨S, hSE, hS, hmass⟩ := hm.exists_measurable_subset_ae_eq
  have hsub := hSE.trans hs
  have he : volume.real S = (volume E).toReal := congrArg ENNReal.toReal (measure_congr hmass)
  have hc : Overlap.cap S (maxRectangleArea E) :=
    fun _ _ _ _ h ↦ area_le_maxRectangleArea hs (h.trans hSE)
  refine Lower.integral_bound (Overlap.beta S) hα (maxRectangleArea_nonneg hs)
    (maxRectangleArea_le_one hs) (fun t _ _ ↦ Overlap.nonneg S t)
    (Overlap.integrable_beta hS hsub _ _) ?_ (fun t ht _ ↦ ?_) (fun hA t ht _ ↦ ?_)
  · rw [← he]; exact Overlap.first hS hsub
  · exact Overlap.pointwise hS hsub (maxRectangleArea_nonneg hs) hc ht
  · exact Overlap.second hS hsub hA hc ht

/-- The admissible family for the infimum has a member of every mass up to one. -/
private theorem masses_realized {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ E : Set (ℝ × ℝ), NullMeasurableSet E volume ∧ E ⊆ Icc 0 1 ×ˢ Icc 0 1 ∧
      (volume E).toReal = α := by
  let E := Ioo 0 α ×ˢ Ioo (0 : ℝ) 1
  refine ⟨E, (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, ?_, ?_⟩
  · exact fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le.trans hα₁⟩, hp.2.1.le, hp.2.2.le⟩
  · change volume.real E = α
    rw [show E = _ by rfl, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
      Real.volume_real_Ioo_of_le hα.le, Real.volume_real_Ioo_of_le zero_le_one]
    ring

/-- The lower inequality of Theorem 1, with explicit constant ten for `log(1/α) ≥ 1`. -/
theorem lower_extremal {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hL : 1 ≤ log (1 / α)) :
    α ^ 2 / (2 * log (1 / α) + log (log (1 / α)) + 10) ≤ extremalArea α := by
  obtain ⟨B, hm, hs, he⟩ := masses_realized hα hα1
  apply le_csInf (show {A | ∃ E : Set (ℝ × ℝ), NullMeasurableSet E volume ∧
    E ⊆ Icc 0 1 ×ˢ Icc 0 1 ∧ (volume E).toReal = α ∧ A = maxRectangleArea E}.Nonempty from
    ⟨maxRectangleArea B, B, hm, hs, he, rfl⟩)
  rintro A ⟨E, hE, hsub, hmass, rfl⟩
  have ha : 0 < (volume E).toReal := hmass ▸ hα
  obtain ⟨hpos, hlog⟩ := rectangle_log_bound hE hsub ha
  rw [hmass] at hlog
  exact Lower.invert hα hpos hL hlog

end Carbery
