/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pricing a glued option and comparing it with an ordinary replacement. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_option_start_mem {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} {W : OptionWalk L d pr.m i κ}
    {v : ℝ} (hv : optionValue μ t L d pr J ω aux W = (v : EReal)) :
    W.y₀ ∈ pr.grp J := by
  classical
  by_contra hm
  simp only [optionValue, arrival, ite_eq_right hm, EReal.top_add_coe] at hv
  exact EReal.coe_ne_top v hv.symm

/-- Under the field translation, the endpoint price supplies the only change in cost. -/
theorem repair_option_value_eq_glue {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} {W : OptionWalk L d pr.m i κ}
    {π : (latticeGraph 1).Walk (cutSite L 0 W.y₀)
      (cutSite L pr.m (W.y₃ + (boolShift d κ.dispCut + boolShift d κ.dispNext)))}
    (hy : W.y₀ ∈ pr.grp J)
    (hcost : kernelCost μ t (repairOptionField L t d i κ ω aux) π =
      kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid + kernelCost μ t ω
        W.post) :
    optionValue μ t L d pr J ω aux W =
      ((pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ +
        kernelCost μ t (repairOptionField L t d i κ ω aux) π -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ + (boolShift d κ.dispCut + boolShift d κ.dispNext) :
          ℤ) +
        (pr.q - deriv (slopeCost μ) t) * (boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)
          : EReal) := by
  classical
  simp only [optionValue, arrival, ite_eq_left hy, hcost, Int.cast_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  ring

/-- If the original and the replacement crossings satisfy the respective one-layer kernel
bounds, the option's price increases by at most their sum plus the approximation allowance. -/
theorem repair_replace_middle {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} {W : OptionWalk L d pr.m i κ}
    {v M η : ℝ} (hv : optionValue μ t L d pr J ω aux W = (v : EReal)) (hη : 0 < η)
    (hlo : ((-M : ℝ) : EReal) ≤
      layerKernel μ t L i (κ.field L t d i ω aux) (W.y₁ - boolShift d κ.dispCut) W.y₂)
    (hhi : layerKernel μ t L i ω W.y₁ (W.y₂ - boolShift d κ.dispNext) ≤ (M : EReal)) :
    ∃ ρ : (latticeGraph 1).Walk (cutSite L i W.y₁)
        (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)),
      IsLayeredWalk L i (i + 1) ρ ∧
        arrival μ t L pr J ω 0 W.y₀ +
          ((kernelCost μ t ω W.pre + kernelCost μ t ω ρ + kernelCost μ t ω W.post -
            (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
          ((v + 2 * M + η : ℝ) : EReal) := by
  classical
  have hm := repair_option_start_mem hv
  have hm' : -M ≤ kernelCost μ t (κ.field L t d i ω aux) W.mid :=
    EReal.coe_le_coe_iff.mp (hlo.trans (repair_layerKernel_le_walk _ W.mid W.mid_layered))
  have hr := hhi.trans_lt (EReal.coe_lt_coe_iff.mpr (show M < M + η by linarith))
  obtain ⟨ρ, hρ, hcost⟩ := repair_exists_walk_of_layerKernel_lt hr
  refine ⟨ρ, hρ, ?_⟩
  simp only [optionValue, arrival, ite_eq_left hm, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hv
  simp only [arrival, ite_eq_left hm, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hv, hm', hcost]

end FPPCurvature
