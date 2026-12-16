/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours

/-!
# Helpers for `surgery_step_detour`

The route attaining `W_e = detourCost ω u o` is a walk of at most nine steps from `u` to `u + e_o`
(`exists_walk_detourCost`, `exists_walk_detourCost_vertical`); reversing it gives a walk from `u +
e_o` to `u` of the
same cost and length (`walkCost_reverse`). Hence a bond traversed in either direction has a walk of
at most nine steps
between its ends whose cost is `W_e` (`exists_detour_walk`). The cost of a concatenation is the sum
of the costs
(`walkCost_append`), and the price of the current word rises by at most `(W_e - M)₊` when a heavy
traversal of price `M`
is replaced by this walk (`detour_price_le`).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.SurgeryStepDetour

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append]

theorem walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.map_map,
    List.sum_reverse]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [Function.comp, SimpleGraph.Dart.edge_symm]

theorem walkCost_copy (ω : Config) {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') : walkCost ω (p.copy hu hv) = walkCost ω p := by
  subst hu hv; rfl

/-- A route attaining `W_e` between the two ends of a bond, in either direction: a walk of at most
nine steps whose
cost is `detourCost ω u o`. -/
theorem exists_detour_walk (ω : Config) (u : ℤ × ℤ) (o : Bool) {x y : ℤ × ℤ}
    (hbond : (x = u ∧ y = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (x = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ y = u)) :
    ∃ W : grid.Walk x y, W.length ≤ 9 ∧ walkCost ω W = detourCost ω u o := by
  have key : ∃ W : grid.Walk u (u + (cond o (0, 1) (1, 0) : ℤ × ℤ)), W.length ≤ 9 ∧
      walkCost ω W = detourCost ω u o := by
    cases o
    · exact exists_walk_detourCost ω u
    · exact exists_walk_detourCost_vertical ω u
  obtain ⟨W, hlen, hcost⟩ := key
  rcases hbond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨W, hlen, hcost⟩
  · exact ⟨W.reverse, by simpa using hlen, by rw [walkCost_reverse, hcost]⟩

/-- Replacing a heavy traversal, of capped price `M`, by a route of cost `D` raises the recorded
price by at most
`(D - M)₊`. -/
theorem detour_price_le (a D M c : ℝ≥0) :
    (((a + D : ℝ≥0)) : ℝ≥0∞) + (c : ℝ≥0∞) ≤ (a : ℝ≥0∞) + ((M + c : ℝ≥0) : ℝ≥0∞) + ((D - M : ℝ≥0) :
    ℝ≥0∞) := by
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  calc a + D + c = a + c + D := by ring
    _ ≤ a + c + (M + (D - M)) := by gcongr; exact le_add_tsub
    _ = a + (M + c) + (D - M) := by ring

end AhlbergHoffman.Strict.Improvement.SurgeryStepDetour
