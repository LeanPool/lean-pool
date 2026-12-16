/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionGeometry

/-! Local motion and height estimates for options, obtained in their translated fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the visit estimates for a glued walk when an option is nearly optimal in its own
field. The full-scale clause bounds the heights and the layer clause bounds the middle piece. -/
theorem repair_optionWalk_motion_of_visits {μ : PtNorm 1} {t tq : ℝ} {L d n : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} {W : OptionWalk L d pr.m i κ}
    {v m τ R B H : ℝ}
    (hL : 1 ≤ L) (hi : i < pr.m) (hκ : κ.IsExtAdmissible n)
    (hv : optionValue μ t L d pr J ω aux W = (v : EReal))
    (hq : pr.q = deriv (slopeCost μ) tq) :
    let s := boolShift d κ.dispCut + boolShift d κ.dispNext
    let Ω := repairOptionField L t d i κ ω aux
    levelMin μ t L pr J Ω = (m : EReal) →
    v ≤ m + (pr.q - deriv (slopeCost μ) t) * (s : ℝ) + τ →
    (∀ y : ℤ, continuation μ t L pr Ω 0 y =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
          (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t Ω p : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
        →
    (∀ w : ℤ, ∀ π : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w),
      IsLayeredWalk L 0 pr.m π →
      (∀ w' : ℤ, ∀ ρ : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w'),
        IsLayeredWalk L 0 pr.m ρ →
        reducedCost μ tq (deriv (slopeCost μ) tq) Ω π ≤
          reducedCost μ tq (deriv (slopeCost μ) tq) Ω ρ + τ) →
      (∀ z ∈ π.support, (i : ℤ) * L ≤ z.1 → z.1 ≤ ((i : ℤ) + 1) * L →
        |lineOffset tq 0 (z - cutSite L i (walkCutHeight L i π))| ≤ R) ∧
      (∀ z ∈ π.support, |lineOffset tq W.y₀ z| ≤ B)) →
    B + |(W.y₀ : ℝ)| + |tq| * (pr.m * L) + d ≤ H →
      (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ H) ∧
      (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ H) ∧
      (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ H) ∧
      (∀ z ∈ W.mid.support,
        |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R + |tq - t| * L) := by
  dsimp only
  intro hm hn hrep hvisit hbudget
  obtain ⟨π, hπ, hcut, hpre, hmid, hpost, hcost⟩ :=
    repair_optionWalk_glue (μ := μ) hL hi ω aux W
  obtain ⟨hl, hf⟩ := hvisit _ π hπ (repair_option_near_own_start hv hq π hcost hm hn hrep)
  obtain ⟨hp, hq', hr⟩ :=
    repair_option_height_bound hL (by omega) hκ π hπ hpre hmid hpost hf hbudget
  exact ⟨hp, hq', hr, repair_option_mid_motion hL π hcut hmid hl⟩

end FPPCurvature
