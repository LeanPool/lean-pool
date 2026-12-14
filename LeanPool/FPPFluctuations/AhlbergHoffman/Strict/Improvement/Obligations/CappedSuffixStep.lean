/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedSuffixStepAux

/-!
# Capped price of a suffix (Part V, Proposition 2.3)

Source: Part V, Section 2. Part V, Section 2: "Price them initially at their capped weights". For a
walk `γ` and an index `j < len γ` whose dart is the bond `(u, o)`
(that is `hEdge u` if `o = false`, `vEdge u` if `o = true`, traversed in either direction), the
capped price of `γ.drop j` is
the capped weight `min(ω_e, M)` of that bond plus the capped price of `γ.drop (j+1)`, and the capped
price of the suffix
`γ.drop j'` is nonincreasing in `j' ≥ j + 1`. Proof: `darts` of `drop` (`List.drop`), nonnegativity
of the weights.
Used by the three step lemmas (`surgery_step_light`, `surgery_step_detour`, `surgery_step_far`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The capped price of `γ.drop j` splits off the bond at `j`, and capped suffix prices decrease
along `γ`.
-/
theorem cappedSuffix_step (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (j : ℕ)
    (hj : j < γ.length)
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u)) :
    walkCost (fun e => min (ω e) M) (γ.drop j) =
        min (ω (cond o (vEdge u) (hEdge u))) M +
          walkCost (fun e => min (ω e) M) (γ.drop (j + 1)) ∧
      ∀ j' : ℕ, j + 1 ≤ j' → j' ≤ γ.length →
        walkCost (fun e => min (ω e) M) (γ.drop j') ≤
          walkCost (fun e => min (ω e) M) (γ.drop (j + 1)) := by
  have hj' : j < γ.darts.length := by rwa [SimpleGraph.Walk.length_darts]
  refine ⟨?_, fun j' hj1 _ => walkCost_drop_anti _ γ hj1⟩
  have hedge : (⟨γ.darts[j].edge, SimpleGraph.Dart.edge_mem _⟩ : Edge) =
      cond o (vEdge u) (hEdge u) := Subtype.ext (edge_dart_getElem_eq γ hj' u o hbond)
  rw [walkCost_drop_succ _ γ hj, hedge]

end AhlbergHoffman.Strict.Improvement
