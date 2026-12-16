/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Finw09
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! Conversion between full-walk prices, scaled heights, and the two radius tests (pl:4869–4887). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A finite full walk with the stated slack and scaled height bound is a candidate for the
radius tests under the price adapter. -/
theorem splice_isPassTestWalk_of_slack
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (t : ℝ) (ht : |t| ≤ 5 / 4) {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Fin 2) (hgrp : (pr.grp (problemCls J)).Nonempty)
    (ω : Config 1) (o : Vertex 1) {r σ D₀ : ℝ} {ρ : ℕ}
    (hr : r = (ρ : ℝ) * L) (hr₀ : 0 < r) (hW : 0 < scaleW μ r t)
    (W : FullWalk L pr.m) (hs : W.y₀ ∈ pr.grp (problemCls J))
    (hV : fullValue μ t L pr (problemCls J) ω W ≤
      levelMin μ t L pr (problemCls J) ω + ((σ * scaleR μ r t : ℝ) : EReal))
    (hY : ∀ v ∈ W.walk.support, |scaledU o r v| ≤ 8 → |scaledY μ t o r v| ≤ D₀) :
    IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      σ D₀ 4 ρ o ω W.walk := by
  have hp := pricedCost_eq_fullValue F hU P hP μ hμ t ht L pr J ω W
  have hm := layeredValue_eq_levelMin F hU P hP μ hμ t ht L hL pr J hgrp ω
  have hf := sep_fullValue_coe μ t pr (problemCls J) ω W hs
  refine ⟨W.layered, ?_, ?_, ?_, ?_⟩
  · rw [hp, hf]
    exact EReal.coe_ne_top _
  · rw [hp, hf]
    exact EReal.coe_ne_bot _
  · rw [hp, hm, ← hr]
    exact hV
  · intro v hv hu
    norm_num at hu
    rw [← hr] at hu ⊢
    have hu' : |scaledU o r v| ≤ 8 := by
      rwa [scaledU, abs_div, abs_of_pos hr₀, div_le_iff₀ hr₀, Int.cast_sub]
    have hy := hY v hv hu'
    rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hy

/-- The height difference returned by the radius diameter test is the difference
of the two transverse coordinates at that cut. -/
theorem splice_scaledY_cutPoint_sub {L d : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t r : ℝ)
    (o : Site) {m : ℕ} (p q : FullWalk L m) {c : ℤ} (hc : 0 ≤ c) (hcm : c ≤ m) :
    scaledY μ t (siteVertex L d o) r (cutPoint L c p.walk) -
      scaledY μ t (siteVertex L d o) r (cutPoint L c q.walk) =
      ((walkCutHeight L c p.walk - walkCutHeight L c q.walk : ℤ) : ℝ) / scaleW μ r t := by
  rw [sep_cutPoint_eq hL p hc hcm, sep_cutPoint_eq hL q hc hcm]
  simp only [scaledY, ← sub_div, lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  congr 1
  ring

end FPPCurvature
