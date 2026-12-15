/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowMinimum
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexSplit
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut

/-! Completing a prescribed primary optimizer by an attained complementary piece. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Keep the given minimizing prefix, then complete it with an attained continuation.
The full cost is at most that of any through-site competitor. -/
theorem splice_complete_arrival {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (hA : ArraysAttained μ t L pr ω)
    {c : ℕ} (hc : c ≤ pr.m) {u y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 u) (cutSite L c y))
    (hp : IsLayeredWalk L 0 c p)
    (hcost : arrival μ t L pr J (primaryField ω) 0 u +
      (kernelCost μ t (primaryField ω) p : EReal) = arrival μ t L pr J (primaryField ω) c y)
    (W : FullWalk L pr.m) (hy : walkCutHeight L c W.walk = y) :
    ∃ (v : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m v))
      (hq : IsLayeredWalk L c pr.m q),
      let V : FullWalk L pr.m := ⟨u, v, p.append q, hp.append (Int.natCast_nonneg c) (by omega) hq⟩
      fullValue μ t L pr J (primaryField ω) V ≤ fullValue μ t L pr J (primaryField ω) W ∧
        walkCutHeight L c V.walk = y := by
  obtain ⟨b, v, q, hb, hq, hqcost, _⟩ := hA.2 c hc y
  refine ⟨v, q, hq, ?_, walkCutHeight_eq_of_append hL _ _ hp hq⟩
  rw [equal_fullValue_append μ t L pr J _ hc p q hp hq, hcost, hqcost, ← hb]
  exact splice_price_at_cut_le hL μ t pr J _ W hc y hy

/-- Keep the given minimizing suffix, then prepend an attained arrival. -/
theorem splice_complete_continuation {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (hA : ArraysAttained μ t L pr ω)
    {c : ℕ} (hc₁ : 1 ≤ c) (hc : c ≤ pr.m) {v y : ℤ}
    (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m v))
    (hq : IsLayeredWalk L c pr.m q)
    (hcost : (kernelCost μ t (primaryField ω) q : EReal) +
      ((-((pr.q - deriv (slopeCost μ) t) * v) : ℝ) : EReal) = continuation μ t L pr (primaryField ω)
      c y)
    (W : FullWalk L pr.m) (hy : walkCutHeight L c W.walk = y) :
    ∃ (u : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 u) (cutSite L c y))
      (hp : IsLayeredWalk L 0 c p),
      let V : FullWalk L pr.m := ⟨u, v, p.append q, hp.append (Int.natCast_nonneg c) (by omega) hq⟩
      fullValue μ t L pr J (primaryField ω) V ≤ fullValue μ t L pr J (primaryField ω) W ∧
        walkCutHeight L c V.walk = y := by
  obtain ⟨a, u, p, ha, hp, hpcost, _⟩ := hA.1 J c hc₁ hc y
  refine ⟨u, p, hp, ?_, walkCutHeight_eq_of_append hL _ _ hp hq⟩
  rw [equal_fullValue_append μ t L pr J _ hc p q hp hq, hpcost, hcost, ← ha]
  exact splice_price_at_cut_le hL μ t pr J _ W hc y hy

end FPPCurvature
