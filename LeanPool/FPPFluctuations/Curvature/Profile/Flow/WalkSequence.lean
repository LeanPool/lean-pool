/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-! Reading a finite sequence of directed steps as a simple graph walk. -/

public section

open SimpleGraph
open scoped BigOperators

namespace FPPCurvature

/-- Build the walk given by a finite sequence of adjacent vertices, keeping its directed steps
and their cost. -/
theorem flow_exists_walk_sequence {α : Type*} (G : SimpleGraph α)
    (R : α → α → Prop) (cost : α → α → ℝ) (n : ℕ) (z : ℕ → α)
    (hz : ∀ t < n, G.Adj (z t) (z (t + 1)) ∧ R (z t) (z (t + 1))) :
    ∃ p : G.Walk (z 0) (z n), p.support = List.ofFn (fun t : Fin (n + 1) => z t) ∧
      (∀ d ∈ p.darts, R d.fst d.snd) ∧
      (p.darts.map (fun d => cost d.fst d.snd)).sum = ∑ t : Fin n, cost (z t) (z (t + 1)) := by
  induction n generalizing z with
  | zero =>
    exact ⟨.nil, by simp [List.ofFn_succ], by simp, by simp⟩
  | succ n ih =>
    let v (t : ℕ) := z (t + 1)
    have hv (t : ℕ) (ht : t < n) :
        G.Adj (v t) (v (t + 1)) ∧ R (v t) (v (t + 1)) :=
      hz (t + 1) (Nat.succ_lt_succ ht)
    obtain ⟨q, hsupport, hd, hc⟩ := ih v hv
    have hfirst := hz 0 (Nat.zero_lt_succ n)
    refine ⟨q.cons hfirst.1, ?_, ?_, ?_⟩
    · simp [Walk.support_cons, hsupport, List.ofFn_succ, v]
    · intro d hm
      simp only [Walk.darts_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hfirst.2
      · exact hd d hm
    · rw [Walk.darts_cons, List.map_cons, List.sum_cons, hc, Fin.sum_univ_succ]
      rfl

end FPPCurvature
