/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap

/-! # Periodic overlap for a possibly nonprimitive cyclic core -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Nonmembership of the n-th power in a normal subgroup excludes every
relator from the primitive root. Its period is no longer than the original
one, and cyclic canonicality descends to that positive-power root. -/
theorem exists_absent_primitive_root_of_power_not_mem {m n s i : ℕ}
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n i B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ j ≤ s, relators n j)) :
    ∃ a : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive a ∧ 0 < k ∧ B = a ^ k ∧
      IsCyclicallyCanonical n i a ∧ a ^ n ∉ (⋃ j ≤ s, relators n j) ∧
      a.toWord.length ≤ B.toWord.length := by
  have hBne : B ≠ 1 := by
    intro h
    apply hnon
    rw [h, one_pow]
    exact Subgroup.one_mem _
  obtain ⟨a, k, ha, hk, hroot⟩ := exists_primitive_root B hBne
  have hacan : IsCyclicallyCanonical n i a := (hroot ▸ hB).of_pow hk
  have hanot : a ^ n ∉ (⋃ j ≤ s, relators n j) := by
    intro hrel
    apply hnon
    have hpow : B ^ n = (a ^ n) ^ k := by
      rw [hroot, ← pow_mul, Nat.mul_comm k n, pow_mul]
    rw [hpow]
    exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure hrel) k
  refine ⟨a, k, ha, hk, hroot, hacan, hanot, ?_⟩
  rw [hroot, word_pow_of_cyclicallyReduced a hacan.cyclicallyReduced k]
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id]
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right a.toWord.length (show 1 ≤ k by omega)

/-- The strict two-copy overlap bound also holds for a nonprimitive period
whose n-th power is nontrivial in the current quotient. Reduction to its
primitive root preserves the actual shared factor. -/
theorem new_relator_overlap_lt_two_nonprimitive_periods (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (B b : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n (s - 1) B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ s, relators n i))
    (hb : b ^ n ∈ relators n s) (N K : ℕ) (u : List (Fin m × Bool))
    (huB : u <:+: (List.replicate N B.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten) : u.length < 2 * B.toWord.length := by
  obtain ⟨a, k, ha, hk, hroot, hacan, hanot, halen⟩ :=
    exists_absent_primitive_root_of_power_not_mem B hB hnon
  have hua : u <:+: (List.replicate (k * N) a.toWord).flatten := by
    simpa only [hroot, flatten_replicate_word_pow a hacan.cyclicallyReduced k N] using huB
  have hshort := new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev
    a b ha hacan hanot hb (k * N) K u hua hub
  omega

/-- Thirty copies of a cyclically canonical word occur literally in an
old canonical ambient word. Apply the existing positive-power law to its
square and then the defining fifteenth-power occurrence. -/
theorem exists_canonical_thirty_copy_window (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B) :
    ∃ A : FreeGroup (Fin m), ∃ X Y : List (Fin m × Bool),
      A ∈ canonicalWords n r ∧ A.toWord = X ++ (List.replicate 30 B.toWord).flatten ++ Y := by
  have hB2 := IsCyclicallyCanonical.pow_of_core m n hm hn hbound r hprev B hB 2 (by omega)
  obtain ⟨_, ⟨A, hA, X, Y, hword⟩, _⟩ :=
    (isCyclicallyCanonical_pos_iff n r (by omega) (B ^ 2)).mp hB2
  refine ⟨A, X, Y, hA, ?_⟩
  simpa only [flatten_replicate_word_pow B hB.cyclicallyReduced 2 15] using hword.symm

end BurnsideX.Proof
