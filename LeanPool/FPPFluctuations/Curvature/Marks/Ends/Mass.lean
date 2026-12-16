/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Extracting the cutoff and the lexicographic witnesses from positive site mass. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Positive absolute mass supplies a lag with all the contribution conditions. -/
theorem ends_exists_contribOK_of_siteXabs_pos (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site)
    (h : 0 < siteXabs μ t L d n pr bL ω o) :
    ∃ v ∈ Icc (-bL) bL,
      ContribOK μ t L d n pr bL ω o (levelGap μ t L pr (primaryField ω) + v) ∧
        dStar μ t L d n pr ω o.1 (levelGap μ t L pr (primaryField ω) + v) ≠ 0 := by
  classical
  by_contra! hnone
  have he (v : ℝ) (hv : v ∈ Icc (-bL) bL) : siteR μ t L d n pr bL ω o v = 0 := by
    unfold siteR
    split_ifs with hc
    · exact hnone v hv hc
    · rfl
  have hi : ∫ v in (-bL)..bL, |siteR μ t L d n pr bL ω o v| = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith only [hbL])]
    intro v hv
    change |siteR μ t L d n pr bL ω o v| = 0
    rw [he v hv, abs_zero]
  rw [siteXabs, hi, mul_zero] at h
  exact (lt_irrefl _ h)

/-- A positive mark has either a contributing lag or the lexicographic first common cut. -/
theorem ends_siteLambda_pos_cases (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (ω : RSample) (o : Site)
    (h : 0 < siteLambda μ t L d n pr bL ω o) :
    0 < siteXabs μ t L d n pr bL ω o ∨
      ∃ WA WB : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω WA ∧
        IsLexOptimal μ t L pr .B ω WB ∧
        (∀ c : ℕ, c ≤ o.1 → walkCutHeight L c WA.walk ≠ walkCutHeight L c WB.walk) ∧
        walkCutHeight L (o.1 + 1) WA.walk = walkCutHeight L (o.1 + 1) WB.walk ∧
        walkCutHeight L o.1 WA.walk ∈ siteCell d o.2 := by
  classical
  by_cases hx : 0 < siteXabs μ t L d n pr bL ω o
  · exact Or.inl hx
  · right
    rw [siteLambda, siteY] at h
    split_ifs at h with hy
    · exact hy
    · rw [add_zero] at h
      exact (hx h).elim

/-- Marks are nonnegative for a nonnegative lag radius. -/
theorem ends_siteLambda_nonneg (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    0 ≤ siteLambda μ t L d n pr bL ω o := by
  have hX : 0 ≤ siteXabs μ t L d n pr bL ω o := by
    unfold siteXabs
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith only [hbL])
      (fun _ _ => abs_nonneg _))
  have hY : 0 ≤ siteY μ t L d pr ω o := by
    unfold siteY
    split_ifs <;> norm_num
  exact add_nonneg hX hY

end FPPCurvature
