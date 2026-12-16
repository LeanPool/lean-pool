/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assembly
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import Mathlib.Tactic.Linarith

/-! Replacing an ordinary witness portion by a cut competitor with adjusted endpoints. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At two transitions, the indexed segment cost is the reduced cost of the layered cut piece. -/
theorem upper_cut_piece (μ : PtNorm 1) (t : ℝ) (L : ℕ) {pr : LayerProblem}
    (ω : Config 1) (W : FullWalk L pr.m) (hL : 1 ≤ L)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    ∃ p : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a W.walk)) (cutSite L b
      (walkCutHeight L b W.walk)),
      IsLayeredWalk L a b p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p =
        segmentReduced μ t ω W.walk (cutIndex L a W.walk) (cutIndex L b W.walk) := by
  obtain ⟨l, p, r, hW, hl, hp, hr⟩ := compact_two_cut_split hL ha hab hb W.walk W.layered
  refine ⟨p, hp, ?_⟩
  have hleft := sep_witSuffix_append μ t ω W l (p.append r) hl (upper_layered_append hab hb hp hr)
    (hW.trans (Walk.append_assoc ..).symm)
  have hright := sep_witSuffix_append μ t ω W (l.append p) r (upper_layered_append ha hab hl hp) hr
    hW
  have hseg := sep_witSuffix_sub μ t ω W (sep_cutIndex_mono W.walk hab) htangent
  rw [sep_kernelCost_append, sep_kernelCost_eq_reducedCost μ t ω p htangent] at hleft
  linarith only [hleft, hright, hseg]

/-- A comparison of the two minima gives a comparison of the replacement walk with the
original witness piece, up to arbitrary positive approximation tolerance. -/
theorem upper_cut_piece_replacement (μ : PtNorm 1) (t : ℝ) (L : ℕ) {pr : LayerProblem}
    (ω : Config 1) (W : FullWalk L pr.m) (hL : 1 ≤ L)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (y w : ℤ) {S T E δ : ℝ} (hδ : 0 < δ)
    (hS : cutReduced μ t L ω a b (walkCutHeight L a W.walk) (walkCutHeight L b W.walk) = (S :
    EReal))
    (hT : cutReduced μ t L ω a b y w = (T : EReal)) (hchange : T - S ≤ E) :
    ∃ p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b p ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p < T + δ ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
        segmentReduced μ t ω W.walk (cutIndex L a W.walk) (cutIndex L b W.walk) + (E + δ) := by
  obtain ⟨q, hq, hqcost⟩ := upper_cut_piece μ t L ω W hL ha hab hb htangent
  have hmin := compact_cutReduced_le_walk μ t ω q hq
  rw [hS, EReal.coe_le_coe_iff, hqcost] at hmin
  obtain ⟨p, hp, hpcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hT hδ
  exact ⟨p, hp, hpcost, by linarith only [hchange, hpcost, hmin]⟩

end FPPCurvature
