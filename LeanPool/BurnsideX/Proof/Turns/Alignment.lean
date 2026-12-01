/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Periods
public import LeanPool.BurnsideX.Proof.Relators.Stability

/-!
# Phase alignment of rank-period witnesses

Rotating the period retains its rank and length. This is proved from bounded
earlier stages, so the construction does not assume global realization.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Align a factor while retaining the literal cyclic rotation of the
original root. This extra information is needed when the marker is fixed
before its starting phase is selected. -/
theorem exists_aligned_rotated_rank_period (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (j : ℕ) (hj : 0 < j)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <:+: (List.replicate K a.toWord).flatten) :
    ∃ b : FreeGroup (Fin m), ∃ N : ℕ, b ^ n ∈ relators n j ∧
      b.toWord.length = a.toWord.length ∧ List.IsRotated b.toWord a.toWord ∧
        u <+: (List.replicate N b.toWord).flatten := by
  have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
  obtain ⟨P, Q, hcut, hup⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u K hu
  have hrotword : a.toWord.rotate P.length = Q ++ P := by
    rw [hcut, List.rotate_append_length_eq]
  have hcutcyc := cyclicallyReduced_rotate a.toWord hacyc P.length
  rw [hrotword] at hcutcyc
  let b : FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have hbword : b.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, hcutcyc.isReduced.reduce_eq]
  have hrel := relators_rotate_of_core m n hm hn hbound j hj hprev (a ^ n) ha P.length
  rw [← pow_mk_rotate_of_cyclicallyReduced a hacyc n P.length, hrotword] at hrel
  refine ⟨b, K + 1, hrel, ?_, ?_, ?_⟩
  · simp only [hbword, hcut, List.length_append, Nat.add_comm]
  · rw [hbword, hcut]
    exact List.isRotated_append
  · rw [hbword]
    exact hup

/-- Normalize an arbitrary factor of a rank-j power to the beginning of a
power of a rotated rank-j root. Its denominator in the fractional measure is
unchanged. -/
theorem exists_aligned_rank_period (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (j : ℕ) (hj : 0 < j)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <:+: (List.replicate K a.toWord).flatten) :
    ∃ b : FreeGroup (Fin m), ∃ N : ℕ, b ^ n ∈ relators n j ∧
      b.toWord.length = a.toWord.length ∧ u <+: (List.replicate N b.toWord).flatten := by
  obtain ⟨b, N, hb, hlen, _, hprefix⟩ := exists_aligned_rotated_rank_period
    m n hm hn hbound j hj hprev a ha u K hu
  exact ⟨b, N, hb, hlen, hprefix⟩

/-- A long aligned rank period determines the length of any rank-j period
whose repetitions contain the same factor, regardless of its starting phase. -/
theorem rank_period_length_eq_of_long_overlap (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (j : ℕ) (hj : 0 < j)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j) (hb : b ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K M : ℕ)
    (hua : u <+: (List.replicate K a.toWord).flatten)
    (hub : u <:+: (List.replicate M b.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length) : b.toWord.length = a.toWord.length := by
  obtain ⟨c, N, hc, hclen, huc⟩ := exists_aligned_rank_period
    m n hm hn hbound j hj hprev b hb u M hub
  have heq := eq_of_aligned_rank_periods_long n j (by omega) hj a c ha hc u K N hua huc hlong
  exact hclen.symm.trans (congrArg (fun z : FreeGroup (Fin m) => z.toWord.length) heq.symm)

end BurnsideX.Proof
