/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionCompare
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.RepairedCrossing
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import Mathlib.Tactic.Linarith

/-! Ordinary walks as options and changing their one-layer crossing. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem repair_ordinary_kernelCost_copy {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u' v'
  rw [Walk.copy_rfl_rfl]

/-- Cut an ordinary walk into the three pieces of the ordinary option at the given layer. -/
theorem repair_fullWalk_as_option {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} (hL : 1 ≤ L) (hi : i < pr.m)
    (W : FullWalk L pr.m) :
    ∃ V : OptionWalk L d pr.m i repairOrdinaryKind,
      optionValue μ t L d pr J ω aux V = fullValue μ t L pr J ω W := by
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_append_walkCutHeight hL
    (by omega : (0 : ℤ) ≤ i) (by omega : (i : ℤ) ≤ pr.m) W.walk W.layered
  obtain ⟨u, v, huv, hu, hv⟩ := exists_append_walkCutHeight hL
    (by omega : (i : ℤ) ≤ (i : ℤ) + 1) (by omega : (i : ℤ) + 1 ≤ pr.m) q hq
  let a := walkCutHeight L i W.walk
  let b := walkCutHeight L ((i : ℤ) + 1) q
  have ha : cutSite L i a = cutSite L i (a - boolShift d repairOrdinaryKind.dispCut) := by
    change cutSite L i a = cutSite L i (a - 0)
    rw [sub_zero]
  have hb : cutSite L (i + 1) b = cutSite L (i + 1) (b - boolShift d repairOrdinaryKind.dispNext)
    := by
    change cutSite L (i + 1) b = cutSite L (i + 1) (b - 0)
    rw [sub_zero]
  have hu' : IsLayeredWalk L i (i + 1) (u.copy ha rfl) := by simpa only [IsLayeredWalk,
    Walk.darts_copy] using hu
  have hv' : IsLayeredWalk L (i + 1) pr.m (v.copy hb rfl) := by
    simpa only [IsLayeredWalk, Walk.darts_copy] using hv
  let V : OptionWalk L d pr.m i repairOrdinaryKind :=
    ⟨W.y₀, a, b, W.y₁, p, u.copy ha rfl, v.copy hb rfl, hp, hu', hv'⟩
  refine ⟨V, ?_⟩
  have hum := repair_ordinary_kernelCost_copy (μ := μ) (t := t) (ω := ω) u ha rfl
  have hvm := repair_ordinary_kernelCost_copy (μ := μ) (t := t) (ω := ω) v hb rfl
  have hker : kernelCost μ t ω W.walk =
      kernelCost μ t ω p + (kernelCost μ t ω u + kernelCost μ t ω v) := calc
    _ = kernelCost μ t ω (p.append q) := congrArg (kernelCost μ t ω) hpq
    _ = kernelCost μ t ω p + kernelCost μ t ω q := repair_kernelCost_append _ _
    _ = _ := by
      have hh := congrArg (kernelCost μ t ω) huv
      rw [repair_kernelCost_append] at hh
      rw [hh]
  simp only [optionValue, fullValue, V, repair_ordinaryKind_field, hum, hvm, hker,
    ← EReal.coe_add, add_assoc]

/-- Change from the ordinary option to another kind using the single-layer pricing bounds. -/
theorem repair_change_ordinaryOption {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind}
    {W : OptionWalk L d pr.m i repairOrdinaryKind} {v M η : ℝ}
    (hi : i < pr.m) (hv : optionValue μ t L d pr J ω aux W = (v : EReal))
    (hη : 0 < η) (hlo : ((-M : ℝ) : EReal) ≤ layerKernel μ t L i ω W.y₁ W.y₂)
    (hhi : layerKernel μ t L i (κ.field L t d i ω aux) (W.y₁ - boolShift d κ.dispCut)
        (W.y₂ + boolShift d κ.dispNext) ≤ (M : EReal)) :
    ∃ V : OptionWalk L d pr.m i κ,
      optionValue μ t L d pr J ω aux V ≤ ((v + 2 * M + η : ℝ) : EReal) := by
  have hy := repair_option_start_mem hv
  have hy₁ : cutSite L i (W.y₁ - boolShift d repairOrdinaryKind.dispCut) = cutSite L i W.y₁ := by
    change cutSite L i (W.y₁ - 0) = cutSite L i W.y₁
    rw [sub_zero]
  have hy₂ : cutSite L (i + 1) (W.y₂ - boolShift d repairOrdinaryKind.dispNext) = cutSite L (i + 1)
    W.y₂ := by
    change cutSite L (i + 1) (W.y₂ - 0) = cutSite L (i + 1) W.y₂
    rw [sub_zero]
  let mid := W.mid.copy hy₁ rfl
  let post := W.post.copy hy₂ rfl
  have hmid : IsLayeredWalk L i (i + 1) mid := by
    simpa only [mid, IsLayeredWalk, Walk.darts_copy] using W.mid_layered
  have hpost : IsLayeredWalk L (i + 1) pr.m post := by
    simpa only [post, IsLayeredWalk, Walk.darts_copy] using W.post_layered
  refine repair_ordinary_to_option hi hy W.pre mid post W.pre_layered hmid hpost hη ?_ hlo hhi
  have hm' := repair_ordinary_kernelCost_copy (μ := μ) (t := t) (ω := ω) W.mid hy₁ rfl
  have hp' := repair_ordinary_kernelCost_copy (μ := μ) (t := t) (ω := ω) W.post hy₂ rfl
  have hm'' : kernelCost μ t ω mid = kernelCost μ t ω W.mid := hm'
  have hp'' : kernelCost μ t ω post = kernelCost μ t ω W.post := hp'
  simp only [fullValue, repair_kernelCost_append, hm'', hp'']
  rw [optionValue, repair_ordinaryKind_field] at hv
  simpa only [← EReal.coe_add, add_assoc] using hv

end FPPCurvature
