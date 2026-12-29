/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexSplit
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Secondary
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.WalkTranslate
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Confinement
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! A selected interior crossing can be joined to lexicographically minimal exterior pieces
in the translated instance. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem equal_transport_kernelCost_copy (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u'
  subst v'
  rw [Walk.copy_rfl_rfl]

theorem equal_transport_lex_walk (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr pr' : LayerProblem) (J : Cls) (ω ω' : RSample)
    (W : FullWalk L pr.m) (hW : IsLexOptimal μ t L pr J ω W) (hg : (pr.grp J).Nonempty)
    {c₁ c₂ c₁' c₂' : ℕ} (hc : c₁ ≤ c₂) (hm : c₂ ≤ pr.m)
    (hm' : c₂' ≤ pr'.m) (k δ : ℤ)
    (hc₁ : (c₁' : ℤ) = c₁ + k) (hc₂ : (c₂' : ℤ) = c₂ + k)
    (a aH s sH : ℝ)
    (hM : levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + ((a + aH : ℝ) : EReal))
    (harr : arrival μ t L pr' J (primaryField ω') c₁' (walkCutHeight L c₁ W.walk + δ) =
      arrival μ t L pr J (primaryField ω) c₁ (walkCutHeight L c₁ W.walk) + (a : EReal))
    (hcont : continuation μ t L pr' (primaryField ω') c₂' (walkCutHeight L c₂ W.walk + δ) =
      continuation μ t L pr (primaryField ω) c₂ (walkCutHeight L c₂ W.walk) + (aH : EReal))
    (hsarr : secArrival μ t L pr' J ω' c₁' (walkCutHeight L c₁ W.walk + δ) =
      secArrival μ t L pr J ω c₁ (walkCutHeight L c₁ W.walk) + (s : EReal))
    (hscont : secContinuation μ t L pr' ω' c₂' (walkCutHeight L c₂ W.walk + δ) =
      secContinuation μ t L pr ω c₂ (walkCutHeight L c₂ W.walk) + (sH : EReal))
    (hσ' : ∀ e, 1 ≤ secondaryField ω' e)
    (hweights : ∀ e ∈ W.walk.darts, (c₁ : ℤ) ≤ layerOf L ⟨e.edge, e.edge_mem⟩ →
      layerOf L ⟨e.edge, e.edge_mem⟩ < (c₂ : ℤ) →
      primaryField ω' (edgeShift (vtx (k * L) δ) ⟨e.edge, e.edge_mem⟩) =
        primaryField ω ⟨e.edge, e.edge_mem⟩ ∧
      secondaryField ω' (edgeShift (vtx (k * L) δ) ⟨e.edge, e.edge_mem⟩) =
        secondaryField ω ⟨e.edge, e.edge_mem⟩) :
    ∃ V : FullWalk L pr'.m, fullValue μ t L pr' J (primaryField ω') V =
        levelMin μ t L pr' J (primaryField ω') ∧
      (walkCost (secondaryField ω') V.walk : ℝ) =
        (walkCost (secondaryField ω) W.walk : ℝ) + s + sH ∧
      ∀ j : ℤ, (c₁ : ℤ) ≤ j → j ≤ (c₂ : ℤ) →
        walkCutHeight L (j + k) V.walk = walkCutHeight L j W.walk + δ := by
  let y := walkCutHeight L c₁ W.walk
  let w := walkCutHeight L c₂ W.walk
  let y' := y + δ
  let w' := w + δ
  have hc' : c₁' ≤ c₂' := by omega
  have h₁ : (0 : ℤ) ≤ c₁ := Int.natCast_nonneg _
  have h₁' : (0 : ℤ) ≤ c₁' := Int.natCast_nonneg _
  have h₁₂ : (c₁ : ℤ) ≤ c₂ := by omega
  have h₁₂' : (c₁' : ℤ) ≤ c₂' := by omega
  have h₂ : (c₂ : ℤ) ≤ pr.m := by omega
  have h₂' : (c₂' : ℤ) ≤ pr'.m := by omega
  obtain ⟨p, q, r, he, hp, hq, hr⟩ := compact_two_cut_split hL h₁ h₁₂ h₂ W.walk W.layered
  obtain ⟨hP, _, hS, _⟩ := equal_lex_split_values μ t pr J ω W hW hg (hc.trans hm) p
    (q.append r) hp (hq.append h₁₂ h₂ hr) (he.trans (Walk.append_assoc ..).symm)
  obtain ⟨_, hR, _, hT⟩ := equal_lex_split_values μ t pr J ω W hW hg hm (p.append q) r
    (hp.append h₁ h₁₂ hq) hr he
  let q₀ := equalTranslateWalk L k δ c₁ c₂ y w q
  let q' : (latticeGraph 1).Walk (cutSite L c₁' y') (cutSite L c₂' w') :=
    q₀.copy (congrArg (fun c : ℤ => cutSite L c y') hc₁.symm)
      (congrArg (fun c : ℤ => cutSite L c w') hc₂.symm)
  have hq' : IsLayeredWalk L c₁' c₂' q' := by
    simpa only [q', IsLayeredWalk, Walk.darts_copy, hc₁, hc₂] using
      (equal_translateWalk_layered hL k δ q).mpr hq
  have hweight (e : Edge 1) (he' : e.val ∈ q.edges) :
      primaryField ω' (edgeShift (vtx (k * L) δ) e) = primaryField ω e ∧
        secondaryField ω' (edgeShift (vtx (k * L) δ) e) = secondaryField ω e := by
    rw [Walk.edges_eq_map_darts] at he'
    obtain ⟨d, hd, he'⟩ := List.mem_map.mp he'
    have hde : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext he'
    subst e
    refine hweights d ?_ (hq.1 d hd).2.1 (hq.1 d hd).2.2
    rw [he, Walk.darts_append, Walk.darts_append]
    exact List.mem_append_left _ (List.mem_append_right _ hd)
  have hk : kernelCost μ t (primaryField ω') q' = kernelCost μ t (primaryField ω) q := by
    dsimp only [q', q₀]
    rw [equal_transport_kernelCost_copy]
    exact equal_translateWalk_kernelCost μ t L k δ q fun e he' => (hweight e he').1
  have hs : walkCost (secondaryField ω') q' = walkCost (secondaryField ω) q := by
    dsimp only [q', q₀]
    rw [CurvatureVariance.Infra.Geodesics.walkCost_copy]
    exact equal_translateWalk_walkCost L k δ q fun e he' => (hweight e he').2
  have hS' : secArrival μ t L pr' J ω' c₁' y' =
      (((walkCost (secondaryField ω) p : ℝ) + s : ℝ) : EReal) := by
    dsimp only [y', y]
    rw [hsarr, hS, ← EReal.coe_add]
  have hT' : secContinuation μ t L pr' ω' c₂' w' =
      (((walkCost (secondaryField ω) r : ℝ) + sH : ℝ) : EReal) := by
    dsimp only [w', w]
    rw [hscont, hT, ← EReal.coe_add]
  obtain ⟨x', p', hp', hpVal, hpSec⟩ := equal_secArrival_attain μ t L pr' J ω' hσ' c₁' y'
    (hS'.symm ▸ EReal.coe_ne_top _)
  obtain ⟨z', r', hr', hrVal, hrSec⟩ := equal_secContinuation_attain μ t L pr' ω' hσ' c₂' w'
    (hT'.symm ▸ EReal.coe_ne_top _)
  let V : FullWalk L pr'.m := ⟨x', z', (p'.append q').append r', (hp'.append h₁' h₁₂' hq').append
    (h₁'.trans h₁₂') h₂' hr'⟩
  have hV : fullValue μ t L pr' J (primaryField ω') V = levelMin μ t L pr' J (primaryField ω') := by
    rw [hM, ← hW.1]
    simp only [fullValue, V, he, options_kernelCost_append, EReal.coe_add, hk, add_assoc]
    have hpa : arrival μ t L pr' J (primaryField ω') 0 x' + (kernelCost μ t (primaryField ω') p' :
      EReal) =
        arrival μ t L pr J (primaryField ω) 0 W.y₀ +
          (kernelCost μ t (primaryField ω) p : EReal) + (a : EReal) :=
      hpVal.trans (harr.trans (by rw [← hP]))
    have hra : (kernelCost μ t (primaryField ω') r' : EReal) +
        ((-((pr'.q - deriv (slopeCost μ) t) * z') : ℝ) : EReal) =
      (kernelCost μ t (primaryField ω) r : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal) + (aH : EReal) :=
      hrVal.trans (hcont.trans (by rw [← hR]))
    simp only [← add_assoc] at ⊢
    rw [hpa]
    rw [add_assoc _ (kernelCost μ t (primaryField ω') r' : EReal), hra]
    ac_rfl
  refine ⟨V, hV, ?_, ?_⟩
  · have hps := EReal.coe_injective (hpSec.symm.trans hS')
    have hrs := EReal.coe_injective (hrSec.symm.trans hT')
    simp only [V, he, walkCost_append, hs, NNReal.coe_add, hps, hrs]
    ring
  · intro j hj hj₂
    have hj₁' : (c₁' : ℤ) ≤ j + k := by omega
    have hj₂' : j + k ≤ (c₂' : ℤ) := by omega
    dsimp only [V]
    rw [equal_cutHeight_append_left hL (h₁'.trans hj₁') hj₂' h₂' _ _ (hp'.append h₁' h₁₂' hq') hr',
      equal_cutHeight_append_right hL h₁' hj₁' hj₂' _ _ hp' hq',
      he, equal_cutHeight_append_left hL (h₁.trans hj) hj₂ h₂ _ _ (hp.append h₁ h₁₂ hq) hr,
      equal_cutHeight_append_right hL h₁ hj hj₂ _ _ hp hq]
    simp only [q', walkCutHeight, Walk.darts_copy, Walk.getVert_copy]
    exact equal_translateWalk_cutHeight hL k δ j q

end FPPCurvature
