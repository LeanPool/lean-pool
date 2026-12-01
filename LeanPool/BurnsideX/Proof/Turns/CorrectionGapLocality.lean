/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # An actual changed neighbour forces its gap into the correcting side

The same far endpoint is retained explicitly. These statements concern one
actual literal correction, not the weaker absence of a separation word.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If a right-hand maximal mark actually changes while its far right
context stays fixed, the entire intervening gap is a prefix of the incoming
correction. Otherwise a nonempty unchanged gap protects the same maximal
mark, and uniqueness at its right endpoint contradicts the observed change. -/
theorem gap_prefix_correction_of_changed_right_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D : FreeGroup (Fin m)) (P Q M z T tail L' z' : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ M ++ z ++ T)
    (hwordB : B.toWord = Q ++ tail)
    (hcut : D.toWord ++ tail = M ++ z ++ T)
    (hmax : IsMaximalRankOccurrence n r A (P ++ M) z T)
    (hnew : IsMaximalRankOccurrence n r B L' z' T) (hchanged : z' ≠ z) :
    M <+: D.toWord := by
  have hDpre : D.toWord <+: M ++ z ++ T := ⟨tail, hcut⟩
  have hMpre : M <+: M ++ z ++ T := by
    simpa only [List.append_assoc] using List.prefix_append M (z ++ T)
  by_cases hlength : M.length ≤ D.toWord.length
  · exact List.prefix_of_prefix_length_le hMpre hDpre hlength
  have hshort : D.toWord.length < M.length := by omega
  obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le hDpre hMpre hshort.le
  have hSne : S ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hS
    simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hlen
    omega
  have htail : tail = S ++ z ++ T := by
    apply List.append_cancel_left (as := D.toWord)
    simpa only [← hS, List.append_assoc] using hcut
  have hsurvive : IsMaximalRankOccurrence n r B (Q ++ S) z T := by
    apply (maximalRankOccurrence_suffix_interior_iff m n hm hn hbound r hprev
      A B (P ++ D.toWord) Q S z T hSne ?_ ?_).mp
    · simpa only [← hS, List.append_assoc] using hmax
    · simpa only [← hS, List.append_assoc] using hwordA
    · simpa only [htail, List.append_assoc] using hwordB
  have heq : (Q ++ S, z, T) = (L', z', T) :=
    maximalRankOccurrence_suffixLength_injOn n r B hsurvive hnew rfl
  exact False.elim (hchanged (congrArg (fun t => t.2.1) heq).symm)

end BurnsideX.Proof
