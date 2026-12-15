/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts

/-! Connect to a site in either layer copy by adjoining a one-layer end to a cut walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An upper bound for the cut minimum and the compactness bound for walks with that budget
give a cut walk with bounded cost and controlled support. -/
theorem encounter_cut_connection {L : ℕ} (μ : PtNorm 1) (t r B B' : ℝ)
    (Qpos : 0 < scaleR μ r t) (ω : Config 1) (o : Vertex 1) {i j y w : ℤ}
    (hcut : ∃ S : ℝ, cutReduced μ t L ω i j y w = (S : EReal) ∧ |S| ≤ B * scaleR μ r t)
    (hwalk : ∀ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j π → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (B + 1) * scaleR μ r t →
      ∀ v ∈ π.support, |scaledY μ t o r v| ≤ B') :
    ∃ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (B + 1) * scaleR μ r t ∧
        ∀ v ∈ π.support, |lineOffset t 0 (v - o)| ≤ B' * scaleW μ r t := by
  obtain ⟨S, hS, hS'⟩ := hcut
  obtain ⟨π, hπ, hc⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS Qpos
  have hc' : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (B + 1) * scaleR μ r t := by
    linarith only [hc, (le_abs_self S).trans hS']
  refine ⟨π, hπ, hc', fun v hv => ?_⟩
  have h := hwalk π hπ hc' v hv
  have hW : 0 < scaleW μ r t := sq_pos_of_pos Qpos
  rw [scaledY, abs_div, abs_of_pos hW] at h
  exact (div_le_iff₀ hW).mp h

theorem encounter_append_connection {L : ℕ} (μ : PtNorm 1) (t : ℝ)
    (ω : Config 1) (z : Vertex 1) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L b c q)
    {cp cq Cp Cq : ℝ}
    (hp' : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ cp)
    (hq' : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ cq)
    (hps : ∀ x ∈ p.support, |lineOffset t 0 (x - z)| ≤ Cp)
    (hqs : ∀ x ∈ q.support, |lineOffset t 0 (x - z)| ≤ Cq) :
    IsLayeredWalk L a c (p.append q) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω (p.append q) ≤ cp + cq ∧
      ∀ x ∈ (p.append q).support, |lineOffset t 0 (x - z)| ≤ max Cp Cq := by
  refine ⟨hp.append hab hbc hq, ?_, ?_⟩
  · rw [reducedCost_append]
    exact add_le_add hp' hq'
  · intro x hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
    · exact (hps _ hx).trans (le_max_left _ _)
    · exact (hqs _ hx).trans (le_max_right _ _)

end FPPCurvature
