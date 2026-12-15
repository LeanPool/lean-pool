/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
public import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Deterministic cost comparisons for a walk and its one-layer modification. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_levelMin_le_walk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω : Config 1} {J : Cls} {y w : ℤ}
    (hrep : continuation μ t L pr ω 0 y =
      ⨅ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m v))
          (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t ω p : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * v) : ℝ) : EReal))
    (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
    (hp : IsLayeredWalk L 0 pr.m p) :
    levelMin μ t L pr J ω ≤ arrival μ t L pr J ω 0 y +
      ((kernelCost μ t ω p - (pr.q - deriv (slopeCost μ) t) * w : ℝ) : EReal) := by
  refine (iInf_le _ y).trans ?_
  rw [hrep, show (kernelCost μ t ω p - (pr.q - deriv (slopeCost μ) t) * w : ℝ) =
    kernelCost μ t ω p + -((pr.q - deriv (slopeCost μ) t) * w) by ring, EReal.coe_add]
  exact add_le_add_right ((iInf_le _ w).trans ((iInf_le _ p).trans (iInf_le _ hp))) _

/-- An ordinary walk through the prescribed layer becomes an option by replacing that crossing.
The new crossing joins the displaced entrance to the exit before the second displacement. -/
theorem repair_ordinary_to_option {μ : PtNorm 1} {t : ℝ} {L d : ℕ}
    {pr : LayerProblem} {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind}
    {y₀ y₁ y₂ y₃ : ℤ} {M η v : ℝ} (hi : i < pr.m) (hy : y₀ ∈ pr.grp J)
    (pre : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L i y₁))
    (mid : (latticeGraph 1).Walk (cutSite L i y₁) (cutSite L (i + 1) y₂))
    (post : (latticeGraph 1).Walk (cutSite L (i + 1) y₂) (cutSite L pr.m y₃))
    (hpre : IsLayeredWalk L 0 i pre) (hmid : IsLayeredWalk L i (i + 1) mid)
    (hpost : IsLayeredWalk L (i + 1) pr.m post) (hη : 0 < η)
    (hv : fullValue μ t L pr J ω
      ⟨y₀, y₃, pre.append (mid.append post),
        hpre.append (by omega) (by omega) (hmid.append (by omega) (by omega) hpost)⟩ = (v : EReal))
    (hlo : ((-M : ℝ) : EReal) ≤ layerKernel μ t L i ω y₁ y₂)
    (hhi : layerKernel μ t L i (κ.field L t d i ω aux) (y₁ - boolShift d κ.dispCut)
        (y₂ + boolShift d κ.dispNext) ≤ (M : EReal)) :
    ∃ W : OptionWalk L d pr.m i κ,
      optionValue μ t L d pr J ω aux W ≤ ((v + 2 * M + η : ℝ) : EReal) := by
  classical
  have hr := hhi.trans_lt (EReal.coe_lt_coe_iff.mpr (show M < M + η by linarith))
  obtain ⟨ρ, hρ, hcost⟩ := repair_exists_walk_of_layerKernel_lt hr
  let pp : (latticeGraph 1).Walk (cutSite L (i + 1)
      (y₂ + boolShift d κ.dispNext - boolShift d κ.dispNext)) (cutSite L pr.m y₃) :=
    post.copy (by rw [add_sub_cancel_right]) rfl
  have hp : IsLayeredWalk L (i + 1) pr.m pp := by
    simpa only [pp, IsLayeredWalk, Walk.darts_copy] using hpost
  let W : OptionWalk L d pr.m i κ :=
    ⟨y₀, y₁, y₂ + boolShift d κ.dispNext, y₃, pre, ρ, pp, hpre, hρ, hp⟩
  have hmidlow := EReal.coe_le_coe_iff.mp (hlo.trans (repair_layerKernel_le_walk ω mid hmid))
  have hpostCost : kernelCost μ t ω pp = kernelCost μ t ω post := by
    simp only [pp, kernelCost, walkCost, Walk.darts_copy, add_sub_cancel_right]
  refine ⟨W, ?_⟩
  simp only [fullValue, repair_kernelCost_append, arrival, ite_eq_left hy, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hv
  simp only [W, optionValue, hpostCost, arrival, ite_eq_left hy, ← EReal.coe_add,
  EReal.coe_le_coe_iff]
  linarith only [hv, hcost, hmidlow]

/-- Passing between the infimum of option arrays and the infimum over option walks. -/
theorem repair_iInf_optionWalk {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind}
    (hrep : ∀ y w : ℤ, optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (W : OptionWalk L d pr.m i κ) (_ : W.y₁ = y ∧ W.y₂ = w),
        optionValue μ t L d pr J ω aux W) :
    (⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J ω aux i κ y w) =
      ⨅ W : OptionWalk L d pr.m i κ, optionValue μ t L d pr J ω aux W := by
  apply le_antisymm
  · apply le_iInf
    intro W
    refine (iInf_le _ W.y₁).trans ((iInf_le _ W.y₂).trans ?_)
    rw [hrep]
    exact (iInf_le _ W).trans (iInf_le _ ⟨rfl, rfl⟩)
  · refine le_iInf₂ fun y w => ?_
    rw [hrep]
    exact le_iInf₂ fun W _ => iInf_le _ W

end FPPCurvature
