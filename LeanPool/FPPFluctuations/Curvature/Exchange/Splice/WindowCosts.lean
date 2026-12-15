/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import Mathlib.Order.Prod.Lex.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations

/-! Lexicographic comparison with a competing prefix or suffix at a window cut (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem splice_lex_le {a b s u : ℝ} (hab : a ≤ b) (hs : a = b → s ≤ u) :
    toLex (a, s) ≤ toLex (b, u) := by
  rcases hab.lt_or_eq with h | h
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, hs h⟩)

/-- The attained arrival coordinates are at most the priced cost of any available layered prefix,
in the lexicographic order. -/
theorem splice_arrival_lex_le {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : RSample) {c : ℕ} {y₀ y : ℤ} {a s v : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
    (hp : IsLayeredWalk L 0 c p)
    (ha : arrival μ t L pr J (primaryField ω) c y = (a : EReal))
    (hs : secArrival μ t L pr J ω c y = (s : EReal))
    (hv : arrival μ t L pr J (primaryField ω) 0 y₀ +
      ((kernelCost μ t (primaryField ω) p : ℝ) : EReal) = (v : EReal)) :
    toLex (a, s) ≤ toLex (v, (walkCost (secondaryField ω) p : ℝ)) := by
  apply splice_lex_le
  · have h : arrival μ t L pr J (primaryField ω) c y ≤
        arrival μ t L pr J (primaryField ω) 0 y₀ + (kernelCost μ t (primaryField ω) p : EReal) := by
      rw [arrival_eq_iInf_layeredWalk]
      exact iInf_le_of_le y₀ (iInf_le_of_le p (iInf_le _ hp))
    rwa [ha, hv, EReal.coe_le_coe_iff] at h
  · intro h
    have hc : arrival μ t L pr J (primaryField ω) 0 y₀ +
        (kernelCost μ t (primaryField ω) p : EReal) = arrival μ t L pr J (primaryField ω) c y := by
      rw [hv, ha, h]
    have hsec : secArrival μ t L pr J ω c y ≤ ((walkCost (secondaryField ω) p : ℝ) : EReal) :=
      iInf_le_of_le y₀ (iInf_le_of_le p (iInf_le _ ⟨hp, hc⟩))
    rwa [hs, EReal.coe_le_coe_iff] at hsec

/-- The attained continuation coordinates are at most the priced cost of any layered suffix,
in the lexicographic order. -/
theorem splice_continuation_lex_le {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (ω : RSample) {c : ℕ} (hc : c ≤ pr.m) {y y₁ : ℤ} {a s : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m y₁))
    (hp : IsLayeredWalk L c pr.m p)
    (ha : continuation μ t L pr (primaryField ω) c y = (a : EReal))
    (hs : secContinuation μ t L pr ω c y = (s : EReal)) :
    toLex (a, s) ≤ toLex (kernelCost μ t (primaryField ω) p -
      (pr.q - deriv (slopeCost μ) t) * y₁, (walkCost (secondaryField ω) p : ℝ)) := by
  apply splice_lex_le
  · have h : continuation μ t L pr (primaryField ω) c y ≤
        (kernelCost μ t (primaryField ω) p : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal) := by
      rw [continuation_eq_iInf_layeredWalk μ t L pr _ c hc y]
      exact iInf_le_of_le y₁ (iInf_le_of_le p (iInf_le _ hp))
    rwa [ha, ← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_eq_add_neg] at h
  · intro h
    have he : (kernelCost μ t (primaryField ω) p : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal) =
          continuation μ t L pr (primaryField ω) c y := by
      rw [ha, h, ← EReal.coe_add]
      congr 1
    have hsec : secContinuation μ t L pr ω c y ≤ ((walkCost (secondaryField ω) p : ℝ) : EReal) :=
      iInf_le_of_le y₁ (iInf_le_of_le p (iInf_le _ ⟨hp, he⟩))
    rwa [hs, EReal.coe_le_coe_iff] at hsec

end FPPCurvature
