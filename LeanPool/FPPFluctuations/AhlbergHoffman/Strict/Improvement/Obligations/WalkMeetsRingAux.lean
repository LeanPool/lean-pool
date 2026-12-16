/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum

/-!
# Helpers for `walk_meets_ring`: a discrete intermediate value theorem along a grid walk

Source: Part V, Section 2. The integer `ringDist u v = ‖v - u‖_∞` changes by at most one along an
edge of the grid,
so along a walk it takes every integer value between its values at the two ends.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The `ℓ^∞` distance from `u` to `v` in `ℤ²`, as an integer. -/
def ringDist (u v : ℤ × ℤ) : ℤ := max |v.1 - u.1| |v.2 - u.2|

/-- Adjacent grid vertices have `ℓ^∞` distances to `u` differing by at most one. -/
theorem ringDist_adj_le {u x y : ℤ × ℤ} (h : grid.Adj x y) :
    ringDist u y ≤ ringDist u x + 1 ∧ ringDist u x ≤ ringDist u y + 1 := by
  rw [gridAdj_iff] at h
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  simp only [ringDist, abs_eq_max_neg]
  omega

/-- Discrete intermediate value theorem: if the `ℓ^∞` distance to `u` of the two ends of a walk lies
on both sides of
`r` (in either order), some vertex of the walk is at distance exactly `r`. -/
theorem exists_getVert_ringDist_eq (u : ℤ × ℤ) (r : ℤ) :
    ∀ {a b : ℤ × ℤ} (W : grid.Walk a b),
      (ringDist u a ≤ r ∧ r ≤ ringDist u b) ∨ (r ≤ ringDist u a ∧ ringDist u b ≤ r) →
        ∃ i : ℕ, i ≤ W.length ∧ ringDist u (W.getVert i) = r := by
  intro a b W
  induction W with
  | nil =>
    intro h
    exact ⟨0, le_rfl, by simp only [SimpleGraph.Walk.getVert_zero]; omega⟩
  | @cons a c b hadj p ih =>
    intro h
    by_cases ha : ringDist u a = r
    · exact ⟨0, Nat.zero_le _, by simpa using ha⟩
    · have h1 := ringDist_adj_le (u := u) hadj
      obtain ⟨i, hi, hr⟩ := ih (by omega)
      exact ⟨i + 1, by simpa using hi, by simpa using hr⟩

end AhlbergHoffman.Strict.Improvement
