/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedSuffixStep
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SurgeryStepLightAux

/-!
# Traversing a light bond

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

This step: the bond at `j` is light (`ω_e ≤ M`), so its capped weight is its raw weight; append the
dart to `W₁`
(`W₁.concat`), `j' = j + 1`, and the recorded price does not change (no charge).
Uses: `cappedSuffix_step`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Step of the surgery at a light bond: append it; the recorded price is unchanged. -/
theorem surgery_step_light
    (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (j : ℕ) (hj : j < γ.length)
    (W₁ : grid.Walk 0 (γ.getVert j))
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u))
    (hlight : ¬ M < ω (cond o (vEdge u) (hEdge u))) :
    ∃ j' : ℕ, j < j' ∧ j' ≤ γ.length ∧ ∃ W₁' : grid.Walk 0 (γ.getVert j'),
      ((walkCost ω W₁' : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j') : ℝ≥0) : ℝ≥0∞) ≤
        ((walkCost ω W₁ : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j) : ℝ≥0) : ℝ≥0∞) ∧
      W₁'.length ≤ W₁.length + (j' - j) + 520 := by
  have hadj : grid.Adj (γ.getVert j) (γ.getVert (j + 1)) := γ.adj_getVert_succ hj
  have hstep := (cappedSuffix_step ω M z γ j hj u o hbond).1
  have hedge := edge_getVert_eq γ j hadj u o hbond
  have hle : ω (cond o (vEdge u) (hEdge u)) ≤ M := not_lt.mp hlight
  refine ⟨j + 1, Nat.lt_succ_self j, hj, W₁.concat hadj, ?_, ?_⟩
  · rw [walkCost_concat, hedge, hstep, min_eq_left hle]
    refine le_of_eq ?_
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_assoc]
  · rw [SimpleGraph.Walk.length_concat]
    omega

end AhlbergHoffman.Strict.Improvement
