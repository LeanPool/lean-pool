/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool to share analysis across Lean Pool modules.
module

public import LeanPool.AnomalousDiffusion.Homogenization.Ambient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp

/-! Joint continuity of a velocity with a positive Hölder exponent. -/

@[expose] public section
open Homogenization

namespace AVRegularity.Analysis

/-- A positive Hölder exponent in time and space implies joint continuity. -/
theorem continuous_of_holder_bound {α : ℝ} (hα : 0 < α)
    {b : ℝ → Vec 2 → Vec 2}
    (hholder : ∃ C, ∀ t u : ℝ, ∀ x y : Vec 2,
      ‖b t x - b u y‖ ≤ C * (|t - u| + Real.sqrt (vecNormSq (x - y))) ^ α) :
    Continuous (fun p : ℝ × Vec 2 => b p.1 p.2) := by
  obtain ⟨C, hC⟩ := hholder
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : ContinuousAt
      (fun q : ℝ × Vec 2 => |q.1 - p.1| + Real.sqrt (vecNormSq (q.2 - p.2))) p := by
    fun_prop [Homogenization.vecNormSq, Homogenization.vecDot]
  have hdp : |p.1 - p.1| + Real.sqrt (vecNormSq (p.2 - p.2)) = 0 := by
    simp [Homogenization.vecNormSq, Homogenization.vecDot]
  have hpow : ContinuousAt
      (fun q : ℝ × Vec 2 =>
        C * (|q.1 - p.1| + Real.sqrt (vecNormSq (q.2 - p.2))) ^ α) p := by
    have hpow' := hd.rpow_const (Or.inr hα.le)
    exact continuousAt_const.mul hpow'
  have hpow_zero :
      C * (|p.1 - p.1| + Real.sqrt (vecNormSq (p.2 - p.2))) ^ α = 0 := by
    rw [hdp]
    simp [hα.ne']
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp hpow ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  have hHolder := hC q.1 p.1 q.2 p.2
  have hle : dist (b q.1 q.2) (b p.1 p.2) ≤
      C * (|q.1 - p.1| + Real.sqrt (vecNormSq (q.2 - p.2))) ^ α := by
    simpa [dist_eq_norm] using hHolder
  have hpow_bound :
      C * (|q.1 - p.1| + Real.sqrt (vecNormSq (q.2 - p.2))) ^ α < ε := by
    have hd' := hδbound hq
    have hnonneg := (dist_nonneg : 0 ≤ dist (b q.1 q.2) (b p.1 p.2)).trans hle
    rw [hpow_zero] at hd'
    have hd0 : |C * (|q.1 - p.1| + Real.sqrt (vecNormSq (q.2 - p.2))) ^ α| < ε := by
      simpa [Real.dist_eq] using hd'
    rw [abs_of_nonneg hnonneg] at hd0
    exact hd0
  exact lt_of_le_of_lt hle hpow_bound

end AVRegularity.Analysis
