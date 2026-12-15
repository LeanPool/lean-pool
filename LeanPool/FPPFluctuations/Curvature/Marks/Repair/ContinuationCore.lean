/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Comparing two suffix values by replacing their first layer. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A one-layer shift of the start costs at most the two crossing bounds plus the slack used
to select a suffix. The visit bound is used only at the first transition site. -/
theorem repair_continuation_one_direction
    {μ : PtNorm 1} {t tq : ℝ} {L c : ℕ} {pr : LayerProblem} {ω : Config 1}
    {y y' : ℤ} {H H' ε B M : ℝ} (hL : 1 ≤ L) (hc : c < pr.m)
    (hq : pr.q = deriv (slopeCost μ) tq) (hε : 0 < ε)
    (hH : continuation μ t L pr ω c y = (H : EReal))
    (hH' : continuation μ t L pr ω c y' = (H' : EReal))
    (hrep : ∀ u : ℤ, continuation μ t L pr ω c u =
      ⨅ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L c u) (cutSite L pr.m v))
          (_ : IsLayeredWalk L c pr.m p),
        ((kernelCost μ t ω p : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * v) : ℝ) : EReal))
    (hvisit : ∀ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m v)),
      IsLayeredWalk L c pr.m p →
      (∀ (v' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m v')),
        IsLayeredWalk L c pr.m p' →
        reducedCost μ tq (deriv (slopeCost μ) tq) ω p ≤
          reducedCost μ tq (deriv (slopeCost μ) tq) ω p' + ε) →
      ∀ z ∈ p.support, (c : ℤ) * L ≤ z.1 → z.1 ≤ ((c : ℤ) + 1) * L →
        |lineOffset tq 0 (z - cutSite L c (walkCutHeight L c p))| ≤ B)
    (hcost : ∀ w : ℤ, |(w : ℝ) - y - tq * L| ≤ B →
      ((-M : ℝ) : EReal) ≤ layerKernel μ t L c ω y w ∧
        layerKernel μ t L c ω y' w ≤ (M : EReal)) :
    H' ≤ H + 2 * M + 2 * ε := by
  let δ := pr.q - deriv (slopeCost μ) t
  have hex : continuation μ t L pr ω c y < ((H + ε : ℝ) : EReal) := by
    rw [hH, EReal.coe_lt_coe_iff]
    linarith
  rw [hrep] at hex
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hex
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hv
  obtain ⟨hl, hnear₀⟩ := iInf_lt_iff.mp hp
  have hnear : kernelCost μ t ω p - δ * v < H + ε := by
    simpa only [δ, ← EReal.coe_add, EReal.coe_lt_coe_iff, sub_eq_add_neg] using hnear₀
  have hfeas (u v' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L c u) (cutSite L pr.m v'))
      (hp' : IsLayeredWalk L c pr.m p') :
      continuation μ t L pr ω c u ≤ ((kernelCost μ t ω p' - δ * v' : ℝ) : EReal) := by
    rw [hrep]
    rw [show (kernelCost μ t ω p' - δ * v' : ℝ) =
      kernelCost μ t ω p' + -(δ * v') by ring, EReal.coe_add]
    exact (iInf_le _ v').trans ((iInf_le _ p').trans (iInf_le _ hp'))
  have hprim (v' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m v'))
      (hp' : IsLayeredWalk L c pr.m p') :
      reducedCost μ tq (deriv (slopeCost μ) tq) ω p ≤
        reducedCost μ tq (deriv (slopeCost μ) tq) ω p' + ε := by
    have hh := hfeas y v' p' hp'
    rw [hH, EReal.coe_le_coe_iff] at hh
    have h₁ := repair_tilted_cost_difference (t := t) (tq := tq) (μ := μ) ω p
    have h₂ := repair_tilted_cost_difference (t := t) (tq := tq) (μ := μ) ω p'
    dsimp only [δ] at hnear hh
    rw [hq] at hnear hh
    linarith only [hnear, hh, h₁, h₂]
  let w := walkCutHeight L ((c : ℤ) + 1) p
  obtain ⟨p₁, p₂, hsplit, hp₁, hp₂⟩ := exists_append_walkCutHeight hL
    (by omega : (c : ℤ) ≤ (c : ℤ) + 1) (by omega : (c : ℤ) + 1 ≤ pr.m) p hl
  have hw : cutSite L ((c : ℤ) + 1) w ∈ p.support := by
    rw [hsplit, Walk.mem_support_append_iff]
    exact Or.inl p₁.end_mem_support
  have hy : walkCutHeight L c p = y := by
    have hn : IsLayeredWalk L c c (.nil : (latticeGraph 1).Walk (cutSite L c y) (cutSite L c y)) :=
    by
      simp [IsLayeredWalk]
    have hh := walkCutHeight_eq_of_append hL .nil p hn hl
    simpa only [Walk.nil_append] using hh
  have hlocal := hvisit v p hl hprim _ hw
    (show (c : ℤ) * L ≤ ((c : ℤ) + 1) * L by
      exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)) le_rfl
  rw [hy, repair_lineOffset_crossing] at hlocal
  obtain ⟨hlower, hupper⟩ := hcost w hlocal
  have hp₁lower : -M ≤ kernelCost μ t ω p₁ :=
    EReal.coe_le_coe_iff.mp (hlower.trans (repair_layerKernel_le_walk ω p₁ hp₁))
  have hupper' : layerKernel μ t L c ω y' w < ((M + ε : ℝ) : EReal) :=
    hupper.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨ρ, hρ, hρcost⟩ := repair_exists_walk_of_layerKernel_lt hupper'
  have hnew := hfeas y' v (ρ.append p₂) (hρ.append (by omega) (by omega) hp₂)
  rw [hH', EReal.coe_le_coe_iff, repair_kernelCost_append] at hnew
  rw [hsplit, repair_kernelCost_append] at hnear
  linarith only [hnear, hnew, hp₁lower, hρcost]

end FPPCurvature
