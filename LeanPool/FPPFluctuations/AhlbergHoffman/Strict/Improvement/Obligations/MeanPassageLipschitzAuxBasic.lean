/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Helpers for `meanPassage_lipschitz`: coordinate paths through detours

Source: Part V, Section 2. This file holds the deterministic part of the argument: the passage time
is at most the
cost of any walk, it satisfies the triangle inequality, and for adjacent vertices `x, y` it is at
most the detour cost of
the bond `{x, y}`. A statement `R x y n` about pairs of vertices that holds for the empty path, for
adjacent vertices
with `n = 1`, and is stable under concatenation (adding the counts) then holds for every pair `x, y`
with
`n = |y₁ - x₁| + |y₂ - x₂|`, by following the coordinate path from `x` to `y`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.MeanPassageLipschitz

/-! ### Walk costs and passage times -/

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

theorem passageTime_le_walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    passageTime ω u v ≤ walkCost ω p :=
  ciInf_le (OrderBot.bddBelow _) p

theorem passageTime_self (ω : Config) (u : ℤ × ℤ) : passageTime ω u u = 0 :=
  le_antisymm ((passageTime_le_walkCost ω SimpleGraph.Walk.nil).trans_eq (by simp [walkCost]))
    bot_le

/-! ### Coordinate paths -/

/-- Following the coordinate path: a statement `R x y n` which holds for `x = y` with `n = 0`, for
adjacent vertices
with `n = 1`, and is stable under concatenation holds for all `x, y` with `n = |y₁ - x₁| + |y₂ -
  x₂|`. -/
theorem coordinate_path {R : ℤ × ℤ → ℤ × ℤ → ℕ → Prop} (hrefl : ∀ x, R x x 0)
    (htrans : ∀ x y z n m, R x y n → R y z m → R x z (n + m))
    (hstep : ∀ x y, grid.Adj x y → R x y 1) (x y : ℤ × ℤ) :
    R x y ((y.1 - x.1).natAbs + (y.2 - x.2).natAbs) := by
  have hh : ∀ (x : ℤ × ℤ) (k : ℤ), R x (x + (k, 0)) k.natAbs := by
    intro x k
    induction k using Int.induction_on with
    | zero =>
      have e : x + ((0 : ℤ), (0 : ℤ)) = x := by ext <;> simp
      simpa only [e, Int.natAbs_zero] using hrefl x
    | succ i ih =>
      have hadj : grid.Adj (x + ((i : ℤ), 0)) (x + ((i : ℤ) + 1, 0)) := by
        rw [gridAdj_iff]; simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
      have h := htrans _ _ _ _ _ ih (hstep _ _ hadj)
      have e : ((i : ℤ) + 1).natAbs = (i : ℤ).natAbs + 1 := by omega
      rw [e]; exact h
    | pred i ih =>
      have hadj : grid.Adj (x + (-(i : ℤ), 0)) (x + (-(i : ℤ) - 1, 0)) := by
        rw [gridAdj_iff]; simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
      have h := htrans _ _ _ _ _ ih (hstep _ _ hadj)
      have e : (-(i : ℤ) - 1).natAbs = (-(i : ℤ)).natAbs + 1 := by omega
      rw [e]; exact h
  have hv : ∀ (x : ℤ × ℤ) (k : ℤ), R x (x + (0, k)) k.natAbs := by
    intro x k
    induction k using Int.induction_on with
    | zero =>
      have e : x + ((0 : ℤ), (0 : ℤ)) = x := by ext <;> simp
      simpa only [e, Int.natAbs_zero] using hrefl x
    | succ i ih =>
      have hadj : grid.Adj (x + (0, (i : ℤ))) (x + (0, (i : ℤ) + 1)) := by
        rw [gridAdj_iff]; simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
      have h := htrans _ _ _ _ _ ih (hstep _ _ hadj)
      have e : ((i : ℤ) + 1).natAbs = (i : ℤ).natAbs + 1 := by omega
      rw [e]; exact h
    | pred i ih =>
      have hadj : grid.Adj (x + (0, -(i : ℤ))) (x + (0, -(i : ℤ) - 1)) := by
        rw [gridAdj_iff]; simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega
      have h := htrans _ _ _ _ _ ih (hstep _ _ hadj)
      have e : (-(i : ℤ) - 1).natAbs = (-(i : ℤ)).natAbs + 1 := by omega
      rw [e]; exact h
  have h := htrans _ _ _ _ _ (hh x (y.1 - x.1)) (hv (x + (y.1 - x.1, 0)) (y.2 - x.2))
  have e : x + (y.1 - x.1, 0) + (0, y.2 - x.2) = y := by
    ext <;> simp
  rw [e] at h
  exact h

theorem grid_reachable (x y : ℤ × ℤ) : grid.Reachable x y :=
  coordinate_path (R := fun x y _ => grid.Reachable x y) (fun _ => SimpleGraph.Reachable.refl _)
    (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ h => h.reachable) x y

/-- The triangle inequality for passage times. -/
theorem passageTime_triangle (ω : Config) (u v w : ℤ × ℤ) :
    passageTime ω u w ≤ passageTime ω u v + passageTime ω v w := by
  have : Nonempty (grid.Walk u v) := grid_reachable u v
  have : Nonempty (grid.Walk v w) := grid_reachable v w
  change passageTime ω u w ≤ (⨅ p : grid.Walk u v, walkCost ω p) + ⨅ q : grid.Walk v w, walkCost ω q
  refine NNReal.le_iInf_add_iInf fun p q => ?_
  rw [← walkCost_append]
  exact passageTime_le_walkCost ω (p.append q)

/-! ### One step -/

/-- For adjacent vertices `x, y` there is a bond whose detour cost bounds the passage time from `x`
to `y`, in every
environment (follow the cheapest of the four routes of the bond, backwards if `x` is its far end).
-/
theorem exists_detourCost_ge_passageTime {x y : ℤ × ℤ} (h : grid.Adj x y) :
    ∃ (u : ℤ × ℤ) (vertical : Bool), ∀ ω : Config, passageTime ω x y ≤ detourCost ω u vertical := by
  rcases gridAdj_iff.1 h with rfl | rfl | rfl | rfl
  · refine ⟨x, false, fun ω => ?_⟩
    obtain ⟨γ, -, hγ⟩ := exists_walk_detourCost ω x
    exact hγ ▸ passageTime_le_walkCost ω γ
  · refine ⟨x, true, fun ω => ?_⟩
    obtain ⟨γ, -, hγ⟩ := exists_walk_detourCost_vertical ω x
    exact hγ ▸ passageTime_le_walkCost ω γ
  · refine ⟨y, false, fun ω => ?_⟩
    obtain ⟨γ, -, hγ⟩ := exists_walk_detourCost ω y
    calc passageTime ω (y + (1, 0)) y ≤ walkCost ω γ.reverse := passageTime_le_walkCost ω _
      _ = detourCost ω y false := by rw [walkCost_reverse, hγ]
  · refine ⟨y, true, fun ω => ?_⟩
    obtain ⟨γ, -, hγ⟩ := exists_walk_detourCost_vertical ω y
    calc passageTime ω (y + (0, 1)) y ≤ walkCost ω γ.reverse := passageTime_le_walkCost ω _
      _ = detourCost ω y true := by rw [walkCost_reverse, hγ]

end AhlbergHoffman.Strict.Improvement.MeanPassageLipschitz
