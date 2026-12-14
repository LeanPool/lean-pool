/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Upper costs between cuts and transverse bounds obtained by splitting walks at a visit. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An upper interval test gives a layered walk with the stated cost up to a positive tolerance. -/
theorem old_exists_cut_connection {μ : PtNorm 1} {t h c u ε C Z : ℝ} {L : ℕ} (hL : 2 ≤ L)
    {a b i j y w : ℤ} {ω : Config 1} (htest : IntervalTests μ t h L a b c u ε C Z ω)
    (hi : a ≤ i) (hij : i < j) (hj : j ≤ b)
    (hangle : |lineOffset t 0 (cutSite L j w - cutSite L i y)| ≤ u * ((j - i) * L))
    {U δ : ℝ} (hδ : 0 < δ)
    (hU : (1 + ε) * profileK μ t ((j - i) * L) (lineOffset t 0 (cutSite L j w - cutSite L i y)) +
      testError μ t h C Z ((b - a) * L) ((j - i) * L) (cutSite L i y) (cutSite L j w) ≤ U) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ U + δ := by
  have hS := compact_cutReduced_eq_real hL hij μ t ω y w
  have h := htest.2.2 i j hi hij hj y w hangle
  rw [hS, EReal.coe_le_coe_iff] at h
  obtain ⟨p, hp, hcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS hδ
  exact ⟨p, hp, hcost.le.trans (add_le_add_left (h.trans hU) _)⟩

/-- Controlling both parts of a walk at a visit bounds its distance from the reference line. -/
theorem old_walk_range {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) {Q c E U B h : ℝ}
    (hQ : 0 < Q) (hc : 0 < c) (hx : |lineOffset t 0 x - h| ≤ B * Q ^ 2)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ U * Q)
    (hparts : ∀ (z) (hz : z ∈ p.support),
      c * |lineOffset t 0 (z - x)| / Q - E * Q ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω (p.takeUntil z hz) ∧
      -(E * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω (p.dropUntil z hz)) :
    ∀ z ∈ p.support, |lineOffset t 0 z - h| ≤ (B + (U + 2 * E) / c) * Q ^ 2 := by
  classical
  intro z hz
  obtain ⟨ha, hb⟩ := hparts z hz
  have hadd := reducedCost_append μ t (deriv (slopeCost μ) t) ω (p.takeUntil z hz) (p.dropUntil z
    hz)
  rw [p.take_spec hz] at hadd
  have hm : c * |lineOffset t 0 (z - x)| / Q ≤ (U + 2 * E) * Q := by
    linarith only [ha, hb, hadd, hcost]
  have hm' : |lineOffset t 0 (z - x)| ≤ ((U + 2 * E) / c) * Q ^ 2 := by
    apply (mul_le_mul_iff_right₀ hc).1
    calc
      _ ≤ ((U + 2 * E) * Q) * Q := (div_le_iff₀ hQ).mp hm
      _ = _ := by field_simp
  calc
    _ ≤ |lineOffset t 0 (z - x)| + |lineOffset t 0 x - h| := by
      rw [← lineOffset_sub t 0 x z, show lineOffset t 0 z - h =
        (lineOffset t 0 z - lineOffset t 0 x) + (lineOffset t 0 x - h) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by rw [add_mul, add_comm (B * Q ^ 2)]; exact add_le_add hm' hx

end FPPCurvature
