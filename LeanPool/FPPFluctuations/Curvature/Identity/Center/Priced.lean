/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Tactic.Linarith

/-! Conversion between terminal-price slack and reduced costs (pl:3747–3749, 3805). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped ENNReal

/-- At fixed cuts and a fixed start, the term depending only on the longitudinal displacement
cancels in the comparison between walks at the slope dual to the terminal price. -/
theorem center_priced_le_reduced {L : ℕ} {a b y w w' : ℤ}
    (μ : PtNorm 1) (t q S : ℝ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (π' : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w'))
    (hq : deriv (slopeCost μ) t = q)
    (h : (walkCost ω π : ℝ) - q * (w - y) ≤ (walkCost ω π' : ℝ) - q * (w' - y) + S) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω π' + S := by
  let d : ℝ := ((b * (L : ℤ) - a * (L : ℤ) : ℤ) : ℝ)
  let c := slopeCost μ t * d - q * (t * d)
  have ht (z : ℤ) :
      tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b z - cutSite L a y) =
        q * (z - y) + c := by
    simp only [tangentLine, hq, cutSite, vtx, Prod.fst_sub,
      Prod.snd_sub, Pi.sub_apply, Int.cast_sub, c, d]
    ring
  rw [reducedCost, reducedCost, ht, ht]
  linarith only [h]

/-- At a prescribed terminal height the terminal price cancels. Infimizing over competitors
at that height transfers the same slack to the cut minimum at any reference slope. -/
theorem center_priced_le_cutReduced {L : ℕ} {a b y w : ℤ}
    (μ : PtNorm 1) (t q S : ℝ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (h : ∀ π' : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b π' →
        (walkCost ω π : ℝ) - q * (w - y) ≤ (walkCost ω π' : ℝ) - q * (w - y) + S) :
    (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤
      cutReduced μ t L ω a b y w + (S : EReal) := by
  let T := tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b w - cutSite L a y)
  let A := reducedCost μ t (deriv (slopeCost μ) t) ω π
  change (A : EReal) ≤ ((layeredTime L a b ω y w : EReal) - (T : EReal)) + (S : EReal)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot S))
    (Or.inl (EReal.coe_ne_top S))).mp
  apply (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot T))
    (Or.inl (EReal.coe_ne_top T))).mpr
  rw [← EReal.coe_sub, ← EReal.coe_add]
  have hA : A - S + T = (walkCost ω π : ℝ) - S := by
    change (walkCost ω π : ℝ) - T - S + T = _
    ring
  rw [hA]
  by_cases hnon : 0 ≤ (walkCost ω π : ℝ) - S
  · rw [← max_eq_left hnon, ← EReal.coe_ennreal_ofReal]
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    apply le_iInf₂
    intro π' hπ'
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    linarith only [h π' hπ']
  · exact (EReal.coe_nonpos.mpr (le_of_not_ge hnon)).trans (EReal.coe_ennreal_nonneg _)

end FPPCurvature
