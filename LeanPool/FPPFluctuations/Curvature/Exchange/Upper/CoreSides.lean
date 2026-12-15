/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Replacement
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.WitnessCore
import Mathlib.Tactic.Linarith

/-! Continuity of the two outer pieces of the core in the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- On one interval, a finite cut minimum with a transverse modulus supplies a replacement for
the witness piece. The absolute bound on the new minimum also controls the cost of the new walk. -/
theorem upper_side_replacement {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    {pr : LayerProblem} (ω : Config 1) (W : FullWalk L pr.m)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (y w : ℤ) {S T E δ A : ℝ} (hδ : 0 < δ)
    (hS : cutReduced μ t L ω a b (walkCutHeight L a W.walk) (walkCutHeight L b W.walk) = (S :
    EReal))
    (hT : cutReduced μ t L ω a b y w = (T : EReal)) (hchange : |T - S| ≤ E) (hTabs : |T| ≤ A) :
    ∃ p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b p ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ A + δ ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
        segmentReduced μ t ω W.walk (cutIndex L a W.walk) (cutIndex L b W.walk) + (E + δ) := by
  obtain ⟨p, hp, hcost, hcost'⟩ := upper_cut_piece_replacement μ t L ω W hL ha hab hb
    htangent y w hδ hS hT (le_abs_self _ |>.trans hchange)
  exact ⟨p, hp, hcost.le.trans (add_le_add_left (le_abs_self _ |>.trans hTabs) δ), hcost'⟩

/-- Trimming the hole and adjusting the endpoints on both sides gives the two annular walks
in the original field. The short lower bounds and endpoint comparison costs enter separately. -/
theorem upper_original_core_sides {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (o : Site) (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    {a c d b : ℤ} (ha : 0 ≤ a) (hac : a ≤ c) (hco : c ≤ o.1)
    (hod : (o.1 : ℤ) ≤ d) (hdb : d ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (yL yR : ℤ) {ρ v EL ER δ A : ℝ} (hδ : 0 < δ)
    (hslack : sepRealValue μ t pr J (primaryField ω) (π J) -
      (levelMin μ t L pr J (primaryField ω)).toReal ≤ ρ)
    (hz : -v ≤ witZ μ t L pr o ω π J o.1)
    (hLowerL : -EL ≤ segmentReduced μ t (primaryField ω) (π J).walk
      (cutIndex L c (π J).walk) (cutIndex L o.1 (π J).walk))
    (hLowerR : -ER ≤ segmentReduced μ t (primaryField ω) (π .A).walk
      (cutIndex L o.1 (π .A).walk) (cutIndex L d (π .A).walk))
    {SL TL SR TR FL FR : ℝ}
    (HSL : cutReduced μ t L (primaryField ω) a c (walkCutHeight L a (π J).walk)
      (walkCutHeight L c (π J).walk) = (SL : EReal))
    (HTL : cutReduced μ t L (primaryField ω) a c (walkCutHeight L a (π J).walk) yL = (TL : EReal))
    (HSR : cutReduced μ t L (primaryField ω) d b (walkCutHeight L d (π .A).walk)
      (walkCutHeight L b (π .A).walk) = (SR : EReal))
    (HTR : cutReduced μ t L (primaryField ω) d b yR (walkCutHeight L b (π .A).walk) = (TR : EReal))
    (hchangeL : |TL - SL| ≤ FL) (hchangeR : |TR - SR| ≤ FR)
    (hTabsL : |TL| ≤ A) (hTabsR : |TR| ≤ A) :
    ∃ (l : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π J).walk)) (cutSite L c yL))
      (r : (latticeGraph 1).Walk (cutSite L d yR) (cutSite L b (walkCutHeight L b (π .A).walk))),
      IsLayeredWalk L a c l ∧ IsLayeredWalk L d b r ∧
      reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) l ≤ A + δ ∧
      reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) r ≤ A + δ ∧
      reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) l +
        reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) r ≤
          -witX μ t L pr o ω π J a - witZ μ t L pr o ω π .A b +
            (ρ + v + EL + ER + FL + FR + 2 * δ) := by
  obtain ⟨l, hl, hlCost, hlCost'⟩ :=
    upper_side_replacement hL μ t (primaryField ω) (π J) ha hac
      (hco.trans (hod.trans (hdb.trans hb))) htangent _ _ hδ HSL HTL hchangeL hTabsL
  obtain ⟨r, hr, hrCost, hrCost'⟩ :=
    upper_side_replacement hL μ t (primaryField ω) (π .A) (ha.trans (hac.trans (hco.trans hod)))
      hdb hb htangent _ _ hδ HSR HTR hchangeR hTabsR
  have hc := upper_witness_trim μ t L pr o ω π J hac hco hod hdb htangent hslack hz hLowerL hLowerR
  exact ⟨l, r, hl, hr, hlCost, hrCost, by linarith only [hc, hlCost', hrCost']⟩

end FPPCurvature
