/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # Literal one-letter extensions excluded by maximality -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- All three supplied parts of an occurrence in a reduced ambient are reduced. -/
theorem IsMaximalRankOccurrence.reduced_parts {m n j : ℕ}
    {A : FreeGroup (Fin m)} {L u R : List (Fin m × Bool)}
    (h : IsMaximalRankOccurrence n j A L u R) :
    FreeGroup.IsReduced L ∧ FreeGroup.IsReduced u ∧ FreeGroup.IsReduced R := by
  have hword := ((isMaximalRankOccurrence_iff n j A L u R).mp h).2.1
  have hred : FreeGroup.IsReduced A.toWord := FreeGroup.isReduced_toWord
  refine ⟨hred.infix ?_, hred.infix ⟨L, R, hword.symm⟩, hred.infix ?_⟩
  · exact ⟨[], u ++ R, by simpa only [List.nil_append, List.append_assoc] using hword.symm⟩
  · exact ⟨L ++ u, [], by simpa only [List.append_nil] using hword.symm⟩

/-- Even an extension sharing the left endpoint is excluded. The extending
period is explicit and need not be inferred from a short occurrence. -/
theorem IsMaximalRankOccurrence.not_extend_right {m n j : ℕ}
    {A : FreeGroup (Fin m)} {L u R : List (Fin m × Bool)}
    (h : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (K : ℕ) (ha : a ^ n ∈ relators n j)
    (c : Fin m × Bool) (hperiod : u ++ [c] <+: (List.replicate K a.toWord).flatten)
    (R' : List (Fin m × Bool)) : R ≠ c :: R' := by
  intro hR
  obtain ⟨_, hword, _, hmax⟩ := (isMaximalRankOccurrence_iff n j A L u R).mp h
  have hword' : A.toWord = L ++ (u ++ [c]) ++ R' := by
    simpa only [hR, List.append_assoc, List.singleton_append] using hword
  have hlen := hmax L (u ++ [c]) R' hword' ⟨a, K, ha, hperiod⟩ le_rfl (by
    simp only [List.length_append, List.length_singleton]
    omega)
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- Even an extension sharing the right endpoint is excluded. In applications
the new aligned period can be a cyclic rotation of the old one. -/
theorem IsMaximalRankOccurrence.not_extend_left {m n j : ℕ}
    {A : FreeGroup (Fin m)} {L u R : List (Fin m × Bool)}
    (h : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (K : ℕ) (ha : a ^ n ∈ relators n j)
    (c : Fin m × Bool) (hperiod : c :: u <+: (List.replicate K a.toWord).flatten)
    (L' : List (Fin m × Bool)) : L ≠ L' ++ [c] := by
  intro hL
  obtain ⟨_, hword, _, hmax⟩ := (isMaximalRankOccurrence_iff n j A L u R).mp h
  have hword' : A.toWord = L' ++ (c :: u) ++ R := by
    simpa only [hL, List.append_assoc, List.singleton_append] using hword
  have hleft : L'.length ≤ L.length := by
    rw [hL, List.length_append, List.length_singleton]
    omega
  have hright : L.length + u.length ≤ L'.length + (c :: u).length := by
    rw [hL, List.length_append, List.length_singleton, List.length_cons]
    omega
  have hlen := hmax L' (c :: u) R hword' ⟨a, K, ha, hperiod⟩ hleft hright
  simp only [List.length_cons] at hlen
  omega

end BurnsideX.Proof
