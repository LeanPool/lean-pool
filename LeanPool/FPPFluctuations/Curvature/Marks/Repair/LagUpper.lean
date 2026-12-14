/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper bounds obtained by evaluating the displaced lag arrays along an ordinary optimizer. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The extra charge in the lag problem for the chosen class. -/
@[expose] def repairLagCharge (J : Cls) (b : ℝ) : ℝ :=
  match J with
  | .A => 0
  | .B => b

theorem repair_classMin_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (i : ℕ) (y : ℤ) (J : Cls) (b : ℝ) :
    classMin μ t L pr ω i b y ≤ arrival μ t L pr J ω i y + (repairLagCharge J b : EReal) := by
  cases J with
  | A =>
    simp only [repairLagCharge, EReal.coe_zero, add_zero, classMin]
    exact min_le_left _ _
  | B => exact min_le_right _ _

private theorem repair_arrival_le_prefix {μ : PtNorm 1} {t : ℝ} {L c : ℕ} {pr : LayerProblem}
    {J : Cls} {ω : Config 1} {y z : ℤ}
    (harr : arrival μ t L pr J ω c z =
      ⨅ (a : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c z))
        (_ : IsLayeredWalk L 0 c p),
          arrival μ t L pr J ω 0 a + ((kernelCost μ t ω p : ℝ) : EReal))
    (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L c z)) (hp : IsLayeredWalk L 0 c p) :
    arrival μ t L pr J ω c z ≤ arrival μ t L pr J ω 0 y + (kernelCost μ t ω p : EReal) := by
  rw [harr]
  exact (iInf_le _ y).trans ((iInf_le _ p).trans (iInf_le _ hp))

private theorem repair_continuation_le_suffix {μ : PtNorm 1} {t : ℝ} {L c : ℕ} {pr : LayerProblem}
    {ω : Config 1} {y z : ℤ}
    (hcont : continuation μ t L pr ω c y =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w))
        (_ : IsLayeredWalk L c pr.m p),
          ((kernelCost μ t ω p : ℝ) : EReal) +
            ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
    (p : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m z)) (hp : IsLayeredWalk L c pr.m p) :
    continuation μ t L pr ω c y ≤ ((kernelCost μ t ω p - (pr.q - deriv (slopeCost μ) t) * z : ℝ) :
      EReal) := by
  rw [hcont, show (kernelCost μ t ω p - (pr.q - deriv (slopeCost μ) t) * z : ℝ) =
    kernelCost μ t ω p + -((pr.q - deriv (slopeCost μ) t) * z) by ring, EReal.coe_add]
  exact (iInf_le _ z).trans ((iInf_le _ p).trans (iInf_le _ hp))

private theorem repair_lag_kernelCost_copy {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u' v'
  rw [Walk.copy_rfl_rfl]

/-- At the next cut, evaluate the plus value at the optimizer's height and apply the
continuation comparison for the assigned displacement. -/
theorem repair_vPlus_upper {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {ω : RSample} {J : Cls} {i : ℕ} (b : ℝ) {v E : ℝ}
    (W : OptionWalk L d pr.m i repairOrdinaryKind)
    (hv : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal))
    (harr : arrival μ t L pr J (primaryField ω) (i + 1) W.y₂ =
      ⨅ (a : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L (i + 1) W.y₂))
        (_ : IsLayeredWalk L 0 (i + 1) p),
          arrival μ t L pr J (primaryField ω) 0 a + ((kernelCost μ t (primaryField ω) p : ℝ) :
          EReal))
    (hcont : continuation μ t L pr (primaryField ω) (i + 1) W.y₂ =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L (i + 1) W.y₂) (cutSite L pr.m w))
        (_ : IsLayeredWalk L (i + 1) pr.m p),
          ((kernelCost μ t (primaryField ω) p : ℝ) : EReal) +
            ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
    (hshift : continuation μ t L pr (primaryField ω) (i + 1)
        (W.y₂ - labelShift μ t L d pr (primaryField ω) (i + 1) b W.y₂) ≤
      continuation μ t L pr (primaryField ω) (i + 1) W.y₂ + (E : EReal)) :
    vPlus μ t L d pr ω i b ≤ ((v + repairLagCharge J b + E : ℝ) : EReal) := by
  let Ω := primaryField ω
  have hy₁ : cutSite L i (W.y₁ - boolShift d repairOrdinaryKind.dispCut) = cutSite L i W.y₁ := by
    change cutSite L i (W.y₁ - 0) = cutSite L i W.y₁
    rw [sub_zero]
  have hy₂ : cutSite L (i + 1) (W.y₂ - boolShift d repairOrdinaryKind.dispNext) =
      cutSite L (i + 1) W.y₂ := by
    change cutSite L (i + 1) (W.y₂ - 0) = cutSite L (i + 1) W.y₂
    rw [sub_zero]
  let mid := W.mid.copy hy₁ rfl
  let post := W.post.copy hy₂ rfl
  have hmid : IsLayeredWalk L i (i + 1) mid := by
    simpa only [mid, IsLayeredWalk, Walk.darts_copy] using W.mid_layered
  have hpost : IsLayeredWalk L (i + 1) pr.m post := by
    simpa only [post, IsLayeredWalk, Walk.darts_copy] using W.post_layered
  have hm : kernelCost μ t Ω mid = kernelCost μ t Ω W.mid :=
    repair_lag_kernelCost_copy W.mid hy₁ rfl
  have hp : kernelCost μ t Ω post = kernelCost μ t Ω W.post :=
    repair_lag_kernelCost_copy W.post hy₂ rfl
  have hpre' := repair_arrival_le_prefix harr (W.pre.append mid)
    (W.pre_layered.append (by omega) (by omega) hmid)
  have hc := repair_continuation_le_suffix hcont post hpost
  change _ ≤ arrival μ t L pr J Ω 0 W.y₀ + (kernelCost μ t Ω (W.pre.append mid) : EReal) at hpre'
  rw [repair_kernelCost_append, hm, EReal.coe_add] at hpre'
  change _ ≤ ((kernelCost μ t Ω post - (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) at hc
  rw [hp, EReal.coe_sub] at hc
  have hcharge := (repair_classMin_le μ t L pr Ω (i + 1) W.y₂ J b).trans
    (add_le_add_left hpre' (repairLagCharge J b : EReal))
  have hcost := add_le_add hcharge (hshift.trans (add_le_add_left hc (E : EReal)))
  unfold vPlus dispMin
  refine (iInf_le _ W.y₂).trans (hcost.trans ?_)
  rw [EReal.coe_add, EReal.coe_add, ← hv, optionValue, repair_ordinaryKind_field]
  simp only [Ω, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, add_comm, add_left_comm]
  exact le_rfl

/-- At the current cut, evaluate the minus value with the original exit and the
modified crossing from the assigned shifted entrance. -/
theorem repair_vMinus_upper {μ : PtNorm 1} {t : ℝ} {L d n : ℕ} {pr : LayerProblem}
    {ω : RSample} {J : Cls} {i : ℕ} (b : ℝ) {v E : ℝ}
    (W : OptionWalk L d pr.m i repairOrdinaryKind)
    (hv : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal))
    (harr : arrival μ t L pr J (primaryField ω) i W.y₁ =
      ⨅ (a : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i W.y₁))
        (_ : IsLayeredWalk L 0 i p),
          arrival μ t L pr J (primaryField ω) 0 a + ((kernelCost μ t (primaryField ω) p : ℝ) :
          EReal))
    (hcont : continuation μ t L pr (primaryField ω) (i + 1) W.y₂ =
      ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L (i + 1) W.y₂) (cutSite L pr.m w))
        (_ : IsLayeredWalk L (i + 1) pr.m p),
          ((kernelCost μ t (primaryField ω) p : ℝ) : EReal) +
            ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal))
    (hlo : ((-E : ℝ) : EReal) ≤ layerKernel μ t L i (primaryField ω) W.y₁ W.y₂)
    (hhi : layerKernel μ t L i (lagModField μ t L d n pr ω i b)
      (W.y₁ - labelShift μ t L d pr (primaryField ω) i b W.y₁) W.y₂ ≤ (E : EReal)) :
    vMinus μ t L d n pr ω i b ≤ ((v + repairLagCharge J b + 2 * E : ℝ) : EReal) := by
  let Ω := primaryField ω
  have hy₁ : cutSite L i (W.y₁ - boolShift d repairOrdinaryKind.dispCut) = cutSite L i W.y₁ := by
    change cutSite L i (W.y₁ - 0) = cutSite L i W.y₁
    rw [sub_zero]
  have hy₂ : cutSite L (i + 1) (W.y₂ - boolShift d repairOrdinaryKind.dispNext) =
      cutSite L (i + 1) W.y₂ := by
    change cutSite L (i + 1) (W.y₂ - 0) = cutSite L (i + 1) W.y₂
    rw [sub_zero]
  let mid := W.mid.copy hy₁ rfl
  let post := W.post.copy hy₂ rfl
  have hmid : IsLayeredWalk L i (i + 1) mid := by
    simpa only [mid, IsLayeredWalk, Walk.darts_copy] using W.mid_layered
  have hpost : IsLayeredWalk L (i + 1) pr.m post := by
    simpa only [post, IsLayeredWalk, Walk.darts_copy] using W.post_layered
  have hm : kernelCost μ t Ω mid = kernelCost μ t Ω W.mid :=
    repair_lag_kernelCost_copy W.mid hy₁ rfl
  have hp : kernelCost μ t Ω post = kernelCost μ t Ω W.post :=
    repair_lag_kernelCost_copy W.post hy₂ rfl
  have hpre' := repair_arrival_le_prefix harr W.pre W.pre_layered
  have hc := repair_continuation_le_suffix hcont post hpost
  change _ ≤ ((kernelCost μ t Ω post - (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) at hc
  rw [hp] at hc
  have hmidlo := EReal.coe_le_coe_iff.mp (hlo.trans (repair_layerKernel_le_walk Ω mid hmid))
  rw [hm] at hmidlo
  have hcharge := (repair_classMin_le μ t L pr Ω i W.y₁ J b).trans
    (add_le_add_left hpre' (repairLagCharge J b : EReal))
  have hcost := add_le_add (add_le_add hcharge hhi) hc
  unfold vMinus
  refine (iInf_le _ W.y₁).trans ((iInf_le _ W.y₂).trans (hcost.trans ?_))
  rw [EReal.coe_add, EReal.coe_add, ← hv, optionValue, repair_ordinaryKind_field]
  have hh : kernelCost μ t (primaryField ω) W.pre + repairLagCharge J b + E +
      (kernelCost μ t Ω W.post - (pr.q - deriv (slopeCost μ) t) * W.y₃) ≤
        kernelCost μ t (primaryField ω) W.pre + kernelCost μ t Ω W.mid +
          kernelCost μ t Ω W.post + -((pr.q - deriv (slopeCost μ) t) * W.y₃) +
          repairLagCharge J b + 2 * E := by linarith only [hmidlo]
  simpa only [Ω, EReal.coe_add, add_assoc] using
    add_le_add_right (EReal.coe_le_coe_iff.mpr hh) (arrival μ t L pr J Ω 0 W.y₀)

end FPPCurvature
