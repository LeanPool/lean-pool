/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Ordinary minimizing walks are among the tested options and inherit their window confinement. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem equal_cutHeight_append_left {L : ℕ} (hL : 1 ≤ L) {a b c j y z w : ℤ}
    (haj : a ≤ j) (hjb : j ≤ b) (hbc : b ≤ c)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z))
    (q : (latticeGraph 1).Walk (cutSite L b z) (cutSite L c w))
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L b c q) :
    walkCutHeight L j (p.append q) = walkCutHeight L j p := by
  obtain ⟨r, s, h, hr, hs⟩ := exists_append_walkCutHeight hL haj hjb p hp
  conv_lhs => rw [h, ← Walk.append_assoc]
  exact walkCutHeight_eq_of_append hL _ _ hr (hs.append hjb hbc hq)

theorem equal_cutHeight_append_right {L : ℕ} (hL : 1 ≤ L) {a b c j y z w : ℤ}
    (hab : a ≤ b) (hbj : b ≤ j) (hjc : j ≤ c)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z))
    (q : (latticeGraph 1).Walk (cutSite L b z) (cutSite L c w))
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L b c q) :
    walkCutHeight L j (p.append q) = walkCutHeight L j q := by
  obtain ⟨r, s, h, hr, hs⟩ := exists_append_walkCutHeight hL hbj hjc q hq
  conv_lhs => rw [h, Walk.append_assoc]
  exact walkCutHeight_eq_of_append hL _ _ (hp.append hab hbj hr) hs

private theorem equal_kernelCost_copy (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u'
  subst v'
  rw [Walk.copy_rfl_rfl]

theorem equal_lex_confined (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) (d : ℕ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (bL : ℝ) (hbL : 0 ≤ bL)
    (i c₁ c₂ : ℕ) (hc₁ : c₁ ≤ i) (hc₂ : i + 1 ≤ c₂) (hc₂m : c₂ ≤ pr.m)
    (W₁ W₂ : Set ℤ) (E : Set (Edge 1))
    (hconf : ∀ W : OptionWalk L d pr.m i ⟨none, false, false⟩,
      IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
        W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E)
    (W : FullWalk L pr.m) (hW : IsLexOptimal μ t L pr J ω W) (hg : (pr.grp J).Nonempty) :
    walkCutHeight L c₁ W.walk ∈ W₁ ∧ walkCutHeight L c₂ W.walk ∈ W₂ ∧
      ∀ e ∈ W.walk.darts, (c₁ : ℤ) ≤ layerOf L ⟨e.edge, e.edge_mem⟩ →
        layerOf L ⟨e.edge, e.edge_mem⟩ < (c₂ : ℤ) → (⟨e.edge, e.edge_mem⟩ : Edge 1) ∈ E := by
  have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg _
  have hii : (i : ℤ) ≤ i + 1 := by omega
  have him : (i : ℤ) + 1 ≤ pr.m := by omega
  obtain ⟨p, q, r, h, hp, hq, hr⟩ := compact_two_cut_split hL hi hii him W.walk W.layered
  let κ : OptionKind := ⟨none, false, false⟩
  let y := walkCutHeight L i W.walk
  let w := walkCutHeight L ((i : ℤ) + 1) W.walk
  have he (z : ℤ) : z = z - boolShift d false := (sub_zero z).symm
  let Q : OptionWalk L d pr.m i κ :=
    { y₀ := W.y₀
      y₁ := y
      y₂ := w
      y₃ := W.y₁
      pre := p
      mid := q.copy (congrArg (cutSite L i) (he y)) rfl
      post := r.copy (congrArg (cutSite L ((i : ℤ) + 1)) (he w)) rfl
      pre_layered := hp
      mid_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using hq
      post_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using hr }
  have hv : optionValue μ t L d pr J (primaryField ω) (auxField ω) Q =
      levelMin μ t L pr J (primaryField ω) := by
    rw [← hW.1]
    simp only [optionValue, Q, κ, OptionKind.field, equal_kernelCost_copy, fullValue]
    rw [congrArg (kernelCost μ t (primaryField ω)) h, options_kernelCost_append,
      options_kernelCost_append]
    simp only [EReal.coe_add, add_assoc]
  have hbot := equal_levelMin_ne_bot_of_lexOptimal hW
  have htop := equal_levelMin_ne_top μ t L pr J (primaryField ω) hg hbot
  let M := (levelMin μ t L pr J (primaryField ω)).toReal
  have hM : levelMin μ t L pr J (primaryField ω) = (M : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  obtain ⟨h₁, h₂, hE⟩ := hconf Q ⟨M, M, hv.trans hM, hM, by linarith only [hbL]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [OptionWalk.cutHeight, ite_eq_left hc₁] at h₁
    rw [h, ← Walk.append_assoc, equal_cutHeight_append_left hL (Int.natCast_nonneg _)
      (by omega : (c₁ : ℤ) ≤ i) (hii.trans him) p (q.append r) hp (hq.append hii him hr)]
    exact h₁
  · rw [OptionWalk.cutHeight, ite_eq_right (by omega : ¬ c₂ ≤ i)] at h₂
    change walkCutHeight L c₂ _ ∈ W₂ at h₂
    dsimp only [Q] at h₂
    change walkCutHeight L c₂ (r.copy _ _) ∈ W₂ at h₂
    rw [walkCutHeight, Walk.darts_copy, Walk.getVert_copy] at h₂
    rw [h, equal_cutHeight_append_right hL (hi.trans hii) (by omega : (i : ℤ) + 1 ≤ c₂)
      (by omega : (c₂ : ℤ) ≤ pr.m) _ _ (hp.append hi hii hq) hr]
    exact h₂
  · intro e he' h₁e h₂e
    rw [h, Walk.darts_append, Walk.darts_append] at he'
    rcases List.mem_append.mp he' with he' | he'
    · rcases List.mem_append.mp he' with he' | he'
      · exact hE.1 e he' h₁e
      · exact hE.2.1 e (by simpa only [Q, Walk.darts_copy] using he')
    · exact hE.2.2 e (by simpa only [Q, Walk.darts_copy] using he') h₂e

end FPPCurvature
