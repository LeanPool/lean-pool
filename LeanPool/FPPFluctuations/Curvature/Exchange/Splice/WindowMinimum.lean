/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexSplit
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations

/-! A prescribed-site competitor bounds the sum of the two arrays at that site (pl:4872–4879). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At the transition of a full walk, the ordinary arrival and continuation together cost at
most the walk's priced value. -/
theorem splice_price_at_cut_le {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {c : ℕ} (hc : c ≤ pr.m)
    (y : ℤ) (hy : walkCutHeight L c W.walk = y) :
    arrival μ t L pr J ω c y + continuation μ t L pr ω c y ≤ fullValue μ t L pr J ω W := by
  obtain ⟨p, q, hW, hp, hq⟩ :=
    exists_append_walkCutHeight hL (Int.natCast_nonneg c) (by exact_mod_cast hc) W.walk W.layered
  subst y
  have hp' : arrival μ t L pr J ω c (walkCutHeight L c W.walk) ≤
      arrival μ t L pr J ω 0 W.y₀ + (kernelCost μ t ω p : EReal) := by
    conv_lhs => rw [arrival_eq_iInf_layeredWalk]
    exact iInf_le_of_le W.y₀ (iInf_le_of_le p (iInf_le _ hp))
  have hq' : continuation μ t L pr ω c (walkCutHeight L c W.walk) ≤
      (kernelCost μ t ω q : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal) := by
    conv_lhs => rw [continuation_eq_iInf_layeredWalk μ t L pr ω c hc]
    exact iInf_le_of_le W.y₁ (iInf_le_of_le q (iInf_le _ hq))
  refine (add_le_add hp' hq').trans_eq ?_
  calc
    _ = fullValue μ t L pr J ω ⟨W.y₀, W.y₁, p.append q, hp.append (Int.natCast_nonneg c)
        (by exact_mod_cast hc) hq⟩ := (equal_fullValue_append μ t L pr J ω hc p q hp hq).symm
    _ = _ := by
      unfold fullValue
      rw [congrArg (kernelCost μ t ω) hW]

end FPPCurvature
