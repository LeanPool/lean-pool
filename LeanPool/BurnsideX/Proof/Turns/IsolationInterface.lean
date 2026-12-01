/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # Isolation of positioned rank occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- the first maximal rank occurrence is isolated
from the second, which lies to its right. Positions are retained as literal
context triples; this is the paper's single-power isolation, not strong
isolation. -/
@[reducible] def IsRankIsolatedToRight {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) : Prop :=
    IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2 ∧
        IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2 ∧
        ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m), d ^ n ∈ relators n r ∧
          y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
          (List.replicate 15 d.toWord).flatten <:+: M

/-- literal defining meaning of isolation. All subsequent
order, monotonicity and transport laws must be proved above this interface. -/
theorem isRankIsolatedToRight_iff {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) :
    IsRankIsolatedToRight n r A x y ↔
      IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2 ∧
      IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2 ∧
      ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m), d ^ n ∈ relators n r ∧
        y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
        (List.replicate 15 d.toWord).flatten <:+: M := by
  rfl

theorem IsRankIsolatedToRight.left_max {m n r : ℕ} {A : FreeGroup (Fin m)}
    {x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h : IsRankIsolatedToRight n r A x y) : IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2 :=
  ((isRankIsolatedToRight_iff n r A x y).mp h).1

theorem IsRankIsolatedToRight.right_max {m n r : ℕ} {A : FreeGroup (Fin m)}
    {x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h : IsRankIsolatedToRight n r A x y) : IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2 :=
  ((isRankIsolatedToRight_iff n r A x y).mp h).2.1

/-- The gap contains a nonempty power, so its two surrounding maximal
occurrences are strictly separated as positioned intervals. -/
theorem IsRankIsolatedToRight.end_lt_start {m n r : ℕ} (hn : 0 < n) {A : FreeGroup (Fin m)}
    {x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h : IsRankIsolatedToRight n r A x y) : x.1.length + x.2.1.length < y.1.length := by
  obtain ⟨hx, _, M, d, hd, hL, _, hgap⟩ := (isRankIsolatedToRight_iff n r A x y).mp h
  have hr := ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp hx).1
  have hdpos : 0 < d.toWord.length := List.length_pos_iff.mpr (fun hzero =>
    (root_properties_of_pow_mem_relators n r hn hr d hd).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp
        hzero))
  have hgaplen := hgap.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      Nat.cast_id] at hgaplen
  have hLlen := congrArg List.length hL
  simp only [List.length_append] at hLlen
  omega

theorem IsRankIsolatedToRight.start_lt {m n r : ℕ} (hn : 0 < n) {A : FreeGroup (Fin m)}
    {x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h : IsRankIsolatedToRight n r A x y) : x.1.length < y.1.length := by
  have hsep := h.end_lt_start hn
  omega

end BurnsideX.Proof
