/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedSuffixStep
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SurgeryStepDetourAux

/-!
# Replacing a heavy bond by a detour

Source: Part V, Section 2. The steps of `proxy_surgery`. The paper's surgery (Part V, Section 2)
converts the capped minimizer to a
raw-priced word by replacing its heavy traversals one after the other. Here the bookkeeping is done
along the minimizer `γ`
(a walk from `0` to `z`) instead of on the current word, which avoids marking original traversals:
at index `j` the
walk `W₁ : 0 → γ(j)` is the already converted prefix, paid at raw weights, and the suffix `γ.drop j`
is still paid at the
capped weights `min(ω_e, M)`; the recorded price of the current word is `Φ_j(W₁) = walkCost ω W₁ +
walkCost (cap) (γ.drop j)`.
One step moves from `j` to some `j' > j`, produces `W₁' : 0 → γ(j')`, and satisfies `Φ_{j'}(W₁') ≤
Φ_j(W₁) + charge` and
`len W₁' ≤ len W₁ + (j' - j) + 520`, with charge `0` for a light bond (`ω_e ≤ M`), `(W_e - M)₊` for
a heavy bond replaced
by a detour route, and `(S_e - M)₊` for a heavy bond replaced by a perimeter arc (Part V, Section
2).

This step: the bond at `j` is heavy (`ω_e > M`); replace its traversal by a route attaining `W_e =
detourCost ω u o` (at
most nine steps, `exists_walk_detourCost` and `exists_walk_detourCost_vertical`, reversed if the
bond is traversed from
`u + e_o` to `u`; `walkCost` is invariant under reversal), `j' = j + 1`. The recorded price rises by
at most
`W_e - M ≤ (W_e - M)₊`, since the capped price of the removed traversal is `M` (`cappedSuffix_step`)
and `W_e ≤ M + (W_e - M)₊`.
The step does not use that the bond is near a terminal (it is applied there; far from the terminals
the cheaper-tail charge
`S_e` of `surgery_step_far` is used).
Uses: `cappedSuffix_step`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Step of the surgery at a heavy bond: replace it by a detour route; the recorded price rises by
at most `(W_e - M)₊`.
-/
theorem surgery_step_detour
    (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (j : ℕ) (hj : j < γ.length)
    (W₁ : grid.Walk 0 (γ.getVert j))
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u))
    (hheavy : M < ω (cond o (vEdge u) (hEdge u))) :
    ∃ j' : ℕ, j < j' ∧ j' ≤ γ.length ∧ ∃ W₁' : grid.Walk 0 (γ.getVert j'),
      ((walkCost ω W₁' : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j') : ℝ≥0) : ℝ≥0∞) ≤
        ((walkCost ω W₁ : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j) : ℝ≥0) : ℝ≥0∞) +
          ((detourCost ω u o - M : ℝ≥0) : ℝ≥0∞) ∧
      W₁'.length ≤ W₁.length + (j' - j) + 520 := by
  obtain ⟨hsplit, -⟩ := cappedSuffix_step ω M z γ j hj u o hbond
  obtain ⟨W, hlen, hcost⟩ := SurgeryStepDetour.exists_detour_walk ω u o hbond
  refine ⟨j + 1, Nat.lt_succ_self j, hj, W₁.append W, ?_, ?_⟩
  · rw [hsplit, min_eq_right hheavy.le, SurgeryStepDetour.walkCost_append, hcost]
    exact SurgeryStepDetour.detour_price_le _ _ _ _
  · rw [SimpleGraph.Walk.length_append]
    omega

end AhlbergHoffman.Strict.Improvement
