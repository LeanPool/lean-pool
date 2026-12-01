/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality
public import LeanPool.BurnsideX.ART.Word.PositionedPeriodicWindow

/-! # A maximal interior mark with its actual periodic phase and neighbours -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Translate the actual interior occurrence into a fifteen-copy window.
The neighbouring letters are included before choosing the cyclic phase, and
the source prefix decomposition records q and p at THAT cut. Maximality then
uses the two unchanged neighbours. No scan or admissibility transport is asserted. -/
theorem IsMaximalRankOccurrence.in_periodic_interior_with_padding (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (a sourceLeft sourceRight targetLeft targetRight P u Q : List (Fin m × Bool))
    (N : ℕ) (ha : a ≠ [])
    (hpower : (List.replicate N a).flatten = P ++ u ++ Q)
    (hP : P ≠ []) (hQ : Q ≠ []) (hshort : u.length < 2 * a.length)
    (hmax : IsMaximalRankOccurrence n s A (sourceLeft ++ P) u (Q ++ sourceRight))
    (leftCopies rightCopies : ℕ) (hPadding : leftCopies + 4 + rightCopies = 15)
    (hB : B.toWord = targetLeft ++ (List.replicate 15 a).flatten ++ targetRight) :
    ∃ q : ℕ, ∃ p : List (Fin m × Bool), ∃ left right : Fin m × Bool,
    ∃ Q₀ tail : List (Fin m × Bool),
      p <+: a ∧ p.length < a.length ∧
      P = (List.replicate q a).flatten ++ p ++ [left] ∧ Q = right :: Q₀ ∧
      (List.replicate 4 a).flatten = p ++ [left] ++ u ++ [right] ++ tail ∧
      IsMaximalRankOccurrence n s B
        (targetLeft ++ (List.replicate leftCopies a).flatten ++ p ++ [left]) u
        ([right] ++ tail ++ (List.replicate rightCopies a).flatten ++ targetRight) := by
  obtain ⟨P₀, left, hPword⟩ : ∃ P₀ : List (Fin m × Bool), ∃ left, P = P₀ ++ [left] := by
    induction P using List.reverseRecOn with
    | nil => exact False.elim (hP rfl)
    | append_singleton P₀ left _ => exact ⟨P₀, left, rfl⟩
  cases Q with
  | nil => exact False.elim (hQ rfl)
  | cons right Q₀ =>
    let v := [left] ++ u ++ [right]
    have hapos := List.length_pos_iff.mpr ha
    have hvlength : v.length ≤ 3 * a.length := by
      simp only [v, List.length_append, List.length_singleton]
      omega
    have hvword : (List.replicate N a).flatten = P₀ ++ v ++ Q₀ := by
      simpa only [hPword, v, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using hpower
    obtain ⟨q, p, tail, hp, hplen, hP₀, hfour⟩ :=
      exists_positioned_factor_in_four_periods a P₀ v Q₀ N ha hvword hvlength
    have hPnew : P = (List.replicate q a).flatten ++ p ++ [left] := by rw [hPword, hP₀]
    have hfour' : (List.replicate 4 a).flatten = p ++ [left] ++ u ++ [right] ++ tail := by
      simpa only [v, List.append_assoc] using hfour
    have hsplit : (List.replicate 15 a).flatten = (List.replicate leftCopies a).flatten ++
        (List.replicate 4 a).flatten ++ (List.replicate rightCopies a).flatten := by
      rw [← List.flatten_append, ← List.replicate_add,
        ← List.flatten_append, ← List.replicate_add]
      simp only [Nat.add_assoc] at hPadding ⊢
      rw [hPadding]
    have hwordB : B.toWord =
        (targetLeft ++ (List.replicate leftCopies a).flatten ++ p ++ [left]) ++ u ++
          ([right] ++ tail ++ (List.replicate rightCopies a).flatten ++ targetRight) := by
      rw [hB, hsplit, hfour']
      simp only [List.append_assoc]
    refine ⟨q, p, left, right, Q₀, tail, hp, hplen, hPnew, rfl, hfour', ?_⟩
    apply hmax.of_same_neighbors m n hm hn hbound s hprev A B
      (sourceLeft ++ P) u ((right :: Q₀) ++ sourceRight)
      (targetLeft ++ (List.replicate leftCopies a).flatten ++ p ++ [left])
      ([right] ++ tail ++ (List.replicate rightCopies a).flatten ++ targetRight) hwordB
    · rw [List.getLast?_append_of_ne_nil sourceLeft hP, hPword,
        List.getLast?_concat, List.getLast?_concat]
    · rfl

/-- The original six/four/five placement is the same generic construction.
Its public statement is preserved while other balanced paddings can reuse
the actual source cut and neighbouring letters. -/
theorem IsMaximalRankOccurrence.in_periodic_interior (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (a sourceLeft sourceRight targetLeft targetRight P u Q : List (Fin m × Bool))
    (N : ℕ) (ha : a ≠ [])
    (hpower : (List.replicate N a).flatten = P ++ u ++ Q)
    (hP : P ≠ []) (hQ : Q ≠ []) (hshort : u.length < 2 * a.length)
    (hmax : IsMaximalRankOccurrence n s A (sourceLeft ++ P) u (Q ++ sourceRight))
    (hB : B.toWord = targetLeft ++ (List.replicate 15 a).flatten ++ targetRight) :
    ∃ q : ℕ, ∃ p : List (Fin m × Bool), ∃ left right : Fin m × Bool,
    ∃ Q₀ tail : List (Fin m × Bool),
      p <+: a ∧ p.length < a.length ∧
      P = (List.replicate q a).flatten ++ p ++ [left] ∧ Q = right :: Q₀ ∧
      (List.replicate 4 a).flatten = p ++ [left] ++ u ++ [right] ++ tail ∧
      IsMaximalRankOccurrence n s B
        (targetLeft ++ (List.replicate 6 a).flatten ++ p ++ [left]) u
        ([right] ++ tail ++ (List.replicate 5 a).flatten ++ targetRight) := by
  exact hmax.in_periodic_interior_with_padding m n hm hn hbound s hprev A B
    a sourceLeft sourceRight targetLeft targetRight P u Q N ha hpower hP hQ hshort
    6 5 (by norm_num) hB

end BurnsideX.Proof
