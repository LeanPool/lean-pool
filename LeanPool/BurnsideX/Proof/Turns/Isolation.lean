/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Isolation protects an unchanged maximal occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fifteen-free correcting side cannot consume a gap containing fifteen
copies of a new-rank root. A nonempty part of the gap therefore survives,
protecting the maximal occurrence on its far side. The hypotheses describe
the actual old and new literal contexts of a turn. -/
theorem exists_unchanged_occurrence_beyond_isolating_gap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D b : FreeGroup (Fin m)) (P Q M z T tail : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ M ++ z ++ T)
    (hwordB : B.toWord = Q ++ tail)
    (hcut : D.toWord ++ tail = M ++ z ++ T)
    (hmax : IsMaximalRankOccurrence n r A (P ++ M) z T)
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hb : b ^ n ∈ relators n r)
    (hgap : (List.replicate 15 b.toWord).flatten <:+: M) :
    ∃ S : List (Fin m × Bool), S ≠ [] ∧ M = D.toWord ++ S ∧
      tail = S ++ z ++ T ∧ IsMaximalRankOccurrence n r B (Q ++ S) z T := by
  have hDpre : D.toWord <+: M ++ z ++ T := ⟨tail, hcut⟩
  have hMpre : M <+: M ++ z ++ T := by
    simpa only [List.append_assoc] using List.prefix_append M (z ++ T)
  have hshort : D.toWord.length < M.length := by
    by_contra hnot
    have hMD := List.prefix_of_prefix_length_le hMpre hDpre (by omega)
    exact not_rank_power_fifteen_in_free_fragment n r (by omega) hr D hD M hMD.isInfix b hb hgap
  obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le hDpre hMpre hshort.le
  have hSne : S ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hS
    simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hlen
    omega
  have htail : tail = S ++ z ++ T := by
    apply List.append_cancel_left (as := D.toWord)
    simpa only [← hS, List.append_assoc] using hcut
  refine ⟨S, hSne, hS.symm, htail, ?_⟩
  apply (maximalRankOccurrence_suffix_interior_iff m n hm hn hbound r hprev
    A B (P ++ D.toWord) Q S z T hSne ?_ ?_).mp
  · simpa only [← hS, List.append_assoc] using hmax
  · simpa only [← hS, List.append_assoc] using hwordA
  · simpa only [htail, List.append_assoc] using hwordB

/-- The left-hand protection statement. A correcting suffix cannot consume
the whole isolating gap, so the immediate right neighbour of the protected
occurrence is unchanged. -/
theorem exists_unchanged_occurrence_before_isolating_gap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D b : FreeGroup (Fin m)) (P z M T head Q : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ z ++ M ++ T)
    (hwordB : B.toWord = head ++ Q)
    (hcut : head ++ D.toWord = P ++ z ++ M)
    (hmax : IsMaximalRankOccurrence n r A P z (M ++ T))
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hb : b ^ n ∈ relators n r)
    (hgap : (List.replicate 15 b.toWord).flatten <:+: M) :
    ∃ S : List (Fin m × Bool), S ≠ [] ∧ M = S ++ D.toWord ∧
      head = P ++ z ++ S ∧ IsMaximalRankOccurrence n r B P z (S ++ Q) := by
  have hDsuf : D.toWord <:+ P ++ z ++ M := ⟨head, hcut⟩
  have hMsuf : M <:+ P ++ z ++ M := List.suffix_append _ _
  have hshort : D.toWord.length < M.length := by
    by_contra hnot
    have hMD := List.suffix_of_suffix_length_le hMsuf hDsuf (by omega)
    exact not_rank_power_fifteen_in_free_fragment n r (by omega) hr D hD M hMD.isInfix b hb hgap
  obtain ⟨S, hS⟩ := List.suffix_of_suffix_length_le hDsuf hMsuf hshort.le
  have hSne : S ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hS
    simp only [hzero, List.nil_append] at hlen
    omega
  have hhead : head = P ++ z ++ S := by
    apply List.append_cancel_right (bs := D.toWord)
    simpa only [← hS, List.append_assoc] using hcut
  refine ⟨S, hSne, hS.symm, hhead, ?_⟩
  apply (maximalRankOccurrence_prefix_interior_iff m n hm hn hbound r hprev
    A B P z S (D.toWord ++ T) Q hSne ?_ ?_).mp
  · simpa only [← hS, List.append_assoc] using hmax
  · simpa only [← hS, List.append_assoc] using hwordA
  · simpa only [hhead, List.append_assoc] using hwordB

end BurnsideX.Proof
