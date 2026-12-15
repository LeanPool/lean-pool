/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assembly
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Rows
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! The four row offsets cancel the normalized prices at the two outside and two inside anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Assemble the rows, a connector between the two inside anchors, and the original witness
prefix and suffix. The connector is split at the required transition site. -/
theorem upper_price_of_core_walks (μ : PtNorm 1) (t r : ℝ) (L d s : ℕ) (o : Site)
    (pr : LayerProblem) (π : Cls → FullWalk L pr.m) (ω₀ : RSample) (ω : Config 1)
    (S : Fin 4 → ℝ) (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₂ x₂ : Cls → ℝ) (y₃ z₃ : ℝ) (hL : 1 ≤ L) (hr : r = 2 * s * L)
    (hQ : 0 < scaleR μ r t) (hW : scaleW μ r t ≠ 0)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hrows : RowsPrescribed μ t r L d o S Hs εv box
      (fun J => witY μ t L d pr o r π J (scaledCut L r o (-2)))
      (fun J => witX μ t L pr o ω₀ π J (scaledCut L r o (-2)))
      y₂ x₂ y₃ z₃
      (witY μ t L d pr o r π .A (scaledCut L r o 2))
      (witZ μ t L pr o ω₀ π .A (scaledCut L r o 2)) ω)
    (J : Cls) (c y : ℤ)
    (hstart : (π J).y₀ ∈ pr.grp J)
    (hbot : levelMin μ t L pr J (primaryField ω₀) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField ω₀) ≠ ⊤)
    (ha : 0 ≤ scaledCut L r o (-2))
    (hab : scaledCut L r o (-2) ≤ scaledCut L r o (-1 / 2))
    (hbc : scaledCut L r o (-1 / 2) ≤ c)
    (hcd : c ≤ scaledCut L r o (1 / 2))
    (hde : scaledCut L r o (1 / 2) ≤ scaledCut L r o 2)
    (he : scaledCut L r o 2 ≤ pr.m)
    (hpre : let n := cutIndex L (scaledCut L r o (-2)) (π J).walk
      kernelCost μ t ω ((π J).walk.take n) ≤ kernelCost μ t (primaryField ω₀) ((π J).walk.take n))
    (hpost : let n := cutIndex L (scaledCut L r o 2) (π .A).walk
      kernelCost μ t ω ((π .A).walk.drop n) ≤ kernelCost μ t (primaryField ω₀) ((π .A).walk.drop n))
    (l : (latticeGraph 1).Walk
      (cutSite L (scaledCut L r o (-1 / 2)) (upperAnchorHeight μ t r L d o (scaledCut L r o (-1 /
      2)) (y₂ J)))
      (cutSite L c y))
    (q : (latticeGraph 1).Walk (cutSite L c y)
      (cutSite L (scaledCut L r o (1 / 2)) (upperAnchorHeight μ t r L d o (scaledCut L r o (1 / 2))
      y₃)))
    (hl : IsLayeredWalk L (scaledCut L r o (-1 / 2)) c l)
    (hq : IsLayeredWalk L c (scaledCut L r o (1 / 2)) q)
    (err : ℝ)
    (hcore : reducedCost μ t (deriv (slopeCost μ) t) ω l + reducedCost μ t (deriv (slopeCost μ) t) ω
    q ≤
      -x₂ J - z₃ + err) :
    ∃ V : FullWalk L pr.m, walkCutHeight L c V.walk = y ∧
      fullValue μ t L pr J ω V ≤ levelMin μ t L pr J (primaryField ω₀) +
        ((-((∑ i, S i) * scaleR μ r t) + (4 * εv) * scaleR μ r t + err : ℝ) : EReal) := by
  let a := scaledCut L r o (-2)
  let e := scaledCut L r o 2
  have ha' : a ≤ pr.m := hab.trans (hbc.trans (hcd.trans (hde.trans he)))
  have he' : 0 ≤ e := ha.trans (hab.trans (hbc.trans (hcd.trans hde)))
  have hg (K : Cls) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ pr.m) :
      upperAnchorHeight μ t r L d o i (witY μ t L d pr o r π K i) =
      walkCutHeight L i (π K).walk := by
    rw [witY, sep_cutPoint_eq hL (π K) hi hi', upper_anchorHeight_scaledY _ _ _ _ _ _ _ _ hW]
  have hL₀ : (L : ℝ) ≠ 0 := by positivity
  obtain ⟨hlrows, hrrows⟩ := upper_prescribed_row_walks μ t r L d s o S Hs εv box _ _ _ _ _ _ _ _
    ω hL₀ hr hQ hW hrows J
  dsimp only at hlrows hrrows
  rw [hg J a ha ha'] at hlrows
  rw [hg .A e he' he] at hrrows
  obtain ⟨pre, hpre', hpre₂⟩ := hlrows
  obtain ⟨post, hpost', hpost₂⟩ := hrrows
  have hpc := upper_layered_append hab hbc hpre' hl
  have hqc := upper_layered_append hcd hde hq hpost'
  obtain ⟨V, hV, hcost⟩ := upper_fullValue_of_connector hL μ t pr J o ω₀ ω π ha (hab.trans hbc)
    (hcd.trans hde) he hstart hbot htop hpre hpost (pre.append l) (q.append post) hpc hqc
  refine ⟨V, hV, hcost.trans (add_le_add_right ?_ _)⟩
  rw [EReal.coe_le_coe_iff, sep_kernelCost_append, sep_kernelCost_append,
    sep_kernelCost_eq_reducedCost μ t ω pre htangent, sep_kernelCost_eq_reducedCost μ t ω post
    htangent,
    sep_kernelCost_eq_reducedCost μ t ω l htangent, sep_kernelCost_eq_reducedCost μ t ω q htangent,
    Fin.sum_univ_four]
  linarith only [hcore, hpre₂, hpost₂]

end FPPCurvature
