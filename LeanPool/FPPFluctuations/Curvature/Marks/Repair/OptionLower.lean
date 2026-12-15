/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionCompare
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The ordinary minimum bounds the price of a repaired option. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_levelMin_le_replacement {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {ω : Config 1} {J : Cls} {i : ℕ} {κ : OptionKind}
    (hi : i < pr.m) (W : OptionWalk L d pr.m i κ)
    (hrep : continuation μ t L pr ω 0 W.y₀ =
      ⨅ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m v))
          (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t ω p : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * v) : ℝ) : EReal))
    (ρ : (latticeGraph 1).Walk (cutSite L i W.y₁)
      (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)))
    (hρ : IsLayeredWalk L i (i + 1) ρ) :
    levelMin μ t L pr J ω ≤ arrival μ t L pr J ω 0 W.y₀ +
      ((kernelCost μ t ω W.pre + kernelCost μ t ω ρ + kernelCost μ t ω W.post -
        (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) := by
  have hp := W.pre_layered.append (by omega) (by omega)
    (hρ.append (by omega) (by omega) W.post_layered)
  have hh := repair_levelMin_le_walk (J := J) hrep _ hp
  simpa only [repair_kernelCost_append, add_assoc] using hh

end FPPCurvature
