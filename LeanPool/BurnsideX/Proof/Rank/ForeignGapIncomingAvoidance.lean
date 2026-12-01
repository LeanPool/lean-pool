/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicSpanBoundary
public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.ART.Word.TwoRunFragments
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # Four foreign periods beside the same incoming correction

The incoming correction is the actual supplied diagram's side. Avoidance
of one complete foreign period suffices; a current-rank marker is not
required. In rank two this avoidance follows from the selected constant
incoming side and the existing nonconstancy theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An incoming side avoiding the tested period leaves three of four
literal periods in its retained prefix. Its actual maximal complement
starts beyond the first period. -/
theorem rank_foreign_periodic_gap_before_actual_complement_of_incoming_avoidance
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (L V P T : List (Fin m × Bool))
    (hSourceLeft : L = P ++ (List.replicate 4 a.toWord).flatten ++ T)
    (B p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (d : ℕ)
    (hDiag : RankComplementDiagramHypotheses m n s L V B p d₁ d₂ d₃ e root
      middle tail observer d)
    (hAvoid : ¬a.toWord <:+: d₁.toWord) :
    P ++ (List.replicate 3 a.toWord).flatten <+: B.toWord ∧
      P.length + a.toWord.length < observer.1.length := by
  have hFour : (List.replicate 4 a.toWord).flatten =
      (List.replicate 3 a.toWord).flatten ++ a.toWord := by
    rw [show 4 = 3 + 1 from rfl, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hLastWord : L = (P ++ (List.replicate 3 a.toWord).flatten) ++ a.toWord ++ T := by
    simpa only [hFour, List.append_assoc] using hSourceLeft
  have hPastLastStart : (P ++ (List.replicate 3 a.toWord).flatten).length <
      p.toWord.length := by
    by_contra hBefore
    apply hAvoid
    apply isInfix_of_literal_interval_containment L
      (P ++ (List.replicate 3 a.toWord).flatten) a.toWord T p.toWord d₁.toWord []
      hLastWord (by simpa only [List.append_nil] using hDiag.left) (by omega)
    have hLastLength := congrArg List.length hLastWord
    have hLeftLength := congrArg List.length hDiag.left
    simp only [List.length_append] at hLastLength hLeftLength ⊢
    omega
  have hPrefixThree : P ++ (List.replicate 3 a.toWord).flatten <+: L :=
    ⟨a.toWord ++ T, by simpa only [List.append_assoc] using hLastWord.symm⟩
  have hPrefixP : p.toWord <+: L := ⟨d₁.toWord, hDiag.left.symm⟩
  obtain ⟨rest, hRest⟩ :=
    List.prefix_of_prefix_length_le hPrefixThree hPrefixP hPastLastStart.le
  have hOutputThree : B.toWord = P ++ (List.replicate 3 a.toWord).flatten ++
      (rest ++ d₃.toWord ++ middle ++ tail) := by
    simpa only [← hRest, List.append_assoc] using hDiag.word
  have hThree : (List.replicate 3 a.toWord).flatten =
      a.toWord ++ (List.replicate 2 a.toWord).flatten := by
    rw [show 3 = 1 + 2 from rfl, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hSpanWord : B.toWord = (P ++ a.toWord) ++
      (List.replicate 2 a.toWord).flatten ++ (rest ++ d₃.toWord ++ middle ++ tail) := by
    simpa only [hThree, List.append_assoc] using hOutputThree
  obtain ⟨K, hObserverPeriod⟩ := hDiag.fractional
  have hEnd : (P ++ a.toWord).length +
      (List.replicate 2 a.toWord).flatten.length ≤ observer.1.length + observer.2.1.length := by
    have hRestLength := congrArg List.length hRest
    have hContainsEnd := hDiag.contains_end
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hRestLength ⊢
    omega
  have hStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound s hs hprev a root ha hcan hnot hDiag.relator 2 K B
    (P ++ a.toWord) (List.replicate 2 a.toWord).flatten
    (rest ++ d₃.toWord ++ middle ++ tail) observer.1 observer.2.1 observer.2.2
    hSpanWord (((isMaximalRankOccurrence_iff n s B _ _ _).mp hDiag.maximal).2.1)
    (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hObserverPeriod hEnd
  exact ⟨⟨rest ++ d₃.toWord ++ middle ++ tail, by
    simpa only [List.append_assoc] using hOutputThree.symm⟩,
    by simpa only [List.length_append] using hStart⟩

end BurnsideX.Proof
