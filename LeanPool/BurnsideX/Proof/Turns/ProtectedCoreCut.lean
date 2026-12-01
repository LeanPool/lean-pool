/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Strict cuts at a protected long core -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A different maximal occurrence cannot pass through an entire protected
sixteen-period core. Its start order therefore puts its adjacent endpoint
strictly beyond the corresponding end of the core. -/
theorem maximal_occurrence_protected_core_cuts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L v R left core right M u S : List (Fin m × Bool))
    (hv : IsMaximalRankOccurrence n r A L v R)
    (hu : IsMaximalRankOccurrence n r A M u S)
    (hbody : v = left ++ core ++ right)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hcore : core <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ core.length) :
    (L.length < M.length → L.length + left.length < M.length) ∧
      (M.length < L.length →
        M.length + u.length < L.length + left.length + core.length) := by
  have hw := ((isMaximalRankOccurrence_iff n r A L v R).mp hv).2.1
  have hword : A.toWord = (L ++ left) ++ core ++ (right ++ R) := by
    rw [hw, hbody]
    simp only [List.append_assoc]
  have hlen := congrArg List.length hbody
  simp only [List.length_append] at hlen
  constructor
  · intro hstart
    have hend := hv.end_lt_of_start_lt A L v R M u S hu hstart
    by_contra hnot
    obtain ⟨heq, _, _⟩ := hv.eq_of_contains_long_occurrence m n hm hn hbound r hprev
      A (L ++ left) core (right ++ R) hword a ha K hcore hlong
      L v R M u S hu (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
    have heqlen := congrArg List.length heq
    omega
  · intro hstart
    by_contra hnot
    obtain ⟨heq, _, _⟩ := hv.eq_of_contains_long_occurrence m n hm hn hbound r hprev
      A (L ++ left) core (right ++ R) hword a ha K hcore hlong
      L v R M u S hu (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
    have heqlen := congrArg List.length heq
    omega

end BurnsideX.Proof
