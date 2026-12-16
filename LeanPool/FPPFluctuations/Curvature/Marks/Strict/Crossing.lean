/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace

/-! Upper bounds obtained by inserting an explicit layer crossing in the plus or minus minimum. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem strict_arrival_le_walk {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {J : Cls} {ω : Config 1} {a z : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z)) (hp : IsLayeredWalk L 0 i p) :
    arrival μ t L pr J ω i z ≤ arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) := by
  rw [arrival_eq_iInf_layeredWalk]
  exact iInf_le_of_le a (iInf₂_le p hp)

theorem strict_continuation_le_walk {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {y w : ℤ} (hi : i ≤ pr.m)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L pr.m w)) (hp : IsLayeredWalk L i pr.m p) :
    continuation μ t L pr ω i y ≤
      (kernelCost μ t ω p : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal) := by
  rw [continuation_eq_iInf_layeredWalk μ t L pr ω i hi y]
  exact iInf_le_of_le w (iInf₂_le p hp)

theorem strict_classMin_succ_le_kernel {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} (b : ℝ) (y w : ℤ) :
    classMin μ t L pr ω (i + 1) b w ≤
      classMin μ t L pr ω i b y + layerKernel μ t L i ω y w := by
  let A := arrival μ t L pr .A ω i y
  let B := arrival μ t L pr .B ω i y
  let K := layerKernel μ t L i ω y w
  have ha : arrival μ t L pr .A ω (i + 1) w ≤ A + K := iInf_le _ y
  have hb : arrival μ t L pr .B ω (i + 1) w ≤ B + K := iInf_le _ y
  change classMin μ t L pr ω (i + 1) b w ≤ min A (B + (b : EReal)) + K
  by_cases h : A ≤ B + (b : EReal)
  · exact (min_le_left ..).trans (by simpa only [classMin, min_eq_left h] using ha)
  · calc
      _ ≤ arrival μ t L pr .B ω (i + 1) w + (b : EReal) := min_le_right ..
      _ ≤ B + K + (b : EReal) := add_le_add hb le_rfl
      _ = _ := by simp only [min_eq_right (le_of_not_ge h), add_right_comm B K]

/-- At prescribed entrance and exit heights the minus minimum is no greater than the
charged price of a crossing in the modified field plus its continuation. -/
theorem strict_vMinus_le_crossing {μ : PtNorm 1} {t : ℝ} {L d n i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {y w : ℤ}
    (p : (latticeGraph 1).Walk
      (cutSite L i (y - labelShift μ t L d pr (primaryField ω) i b y)) (cutSite L (i + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p) :
    vMinus μ t L d n pr ω i b ≤
      classMin μ t L pr (primaryField ω) i b y +
        (kernelCost μ t (lagModField μ t L d n pr ω i b) p : EReal) +
        continuation μ t L pr (primaryField ω) (i + 1) w := by
  exact (iInf_le_of_le y (iInf_le _ w)).trans
    (add_le_add (add_le_add le_rfl (repair_layerKernel_le_walk _ p hp)) le_rfl)

/-- At prescribed heights the plus minimum is bounded by an ordinary crossing followed
by continuation from the label-displaced exit. -/
theorem strict_vPlus_le_crossing {μ : PtNorm 1} {t : ℝ} {L d i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p) :
    vPlus μ t L d pr ω i b ≤
      classMin μ t L pr (primaryField ω) i b y + (kernelCost μ t (primaryField ω) p : EReal) +
        continuation μ t L pr (primaryField ω) (i + 1)
          (w - labelShift μ t L d pr (primaryField ω) (i + 1) b w) :=
  (iInf_le _ w).trans (add_le_add
    ((strict_classMin_succ_le_kernel b y w).trans
      (add_le_add le_rfl (repair_layerKernel_le_walk _ p hp))) le_rfl)

end FPPCurvature
