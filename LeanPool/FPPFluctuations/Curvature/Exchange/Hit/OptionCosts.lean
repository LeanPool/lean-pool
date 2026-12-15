/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Minimum

/-! Comparing a priced option with the floor in the original sample (pl:4815–4817). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_kernelCost_congr {μ : PtNorm 1} {t : ℝ} {ω ω' : Config 1}
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (heq : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    kernelCost μ t ω p = kernelCost μ t ω' p := by
  unfold kernelCost
  congr 2
  apply CurvatureVariance.Infra.FPP.walkCost_congr
  intro e he
  rw [Walk.edges_eq_map_darts, List.mem_map] at he
  obtain ⟨d, hd, he⟩ := he
  have h : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext he
  exact h ▸ heq d hd

/-- Agreement on the three pieces of an option is enough to preserve its whole priced value.
The middle piece is evaluated in the modified field of its kind. -/
theorem hit_optionValue_congr_on_darts {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    (J : Cls) {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ)
    (ω ω' aux aux' : Config 1)
    (hpre : ∀ a ∈ W.pre.darts, ω ⟨a.edge, a.edge_mem⟩ = ω' ⟨a.edge, a.edge_mem⟩)
    (hmid : ∀ a ∈ W.mid.darts,
      κ.field L t d i ω aux ⟨a.edge, a.edge_mem⟩ =
        κ.field L t d i ω' aux' ⟨a.edge, a.edge_mem⟩)
    (hpost : ∀ a ∈ W.post.darts, ω ⟨a.edge, a.edge_mem⟩ = ω' ⟨a.edge, a.edge_mem⟩) :
    optionValue μ t L d pr J ω aux W = optionValue μ t L d pr J ω' aux' W := by
  have ha : arrival μ t L pr J ω 0 W.y₀ = arrival μ t L pr J ω' 0 W.y₀ := by
    simp only [arrival]
  rw [optionValue, optionValue, ha, hit_kernelCost_congr W.pre hpre,
    hit_kernelCost_congr W.mid hmid, hit_kernelCost_congr W.post hpost]

/-- Every admissible option walk priced in the original sample obeys the option floor. -/
theorem hit_optionValue_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hne : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) :
    levelMin μ t L pr J (primaryField z) ≤
      optionValue μ t L d pr J (primaryField z) (auxField z) W + (ρ : EReal) := by
  refine (hfloor J κ hκ W.y₁ W.y₂).trans (add_le_add_left ?_ _)
  rw [optionMin_eq_iInf_optionValue μ t L d pr J _ _ _ hi _ _ _
    (continuation_ne_bot_of_levelMin_ne_bot μ t L pr J _ hne _ _)]
  exact iInf₂_le W ⟨rfl, rfl⟩

/-- An option with the original priced value is excluded by the comparison cap whenever the
total prescribed gain exceeds the one-unit allowance and the option-floor error. -/
theorem hit_not_competitive_of_original_value (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z) (J : Cls)
    (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (ω aux : Config 1) (G Q : ℝ)
    (heq : optionValue μ t L d pr J ω aux W = optionValue μ t L d pr J (primaryField z) (auxField z)
    W)
    (herr : ((-G + 1) * Q) + ρ < 0) :
    ¬ optionValue μ t L d pr J ω aux W ≤
      levelMin μ t L pr J (primaryField z) + (((-G + 1) * Q : ℝ) : EReal) := by
  intro hW
  rw [heq] at hW
  have hlo := hit_optionValue_floor μ t L d pr o ρ z hfloor J hbot hi hκ W
  have h := hlo.trans (add_le_add_left hW (ρ : EReal))
  let M := (levelMin μ t L pr J (primaryField z)).toReal
  have hM : levelMin μ t L pr J (primaryField z) = (M : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  rw [hM, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith only [h, herr]

end FPPCurvature
