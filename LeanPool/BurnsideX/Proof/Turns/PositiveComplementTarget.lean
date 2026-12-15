/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords

/-! # Old normalization leaves a long positive complement unchanged -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem toWord_normalized_turn_of_long_positive_complement {m n r : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    (A a B v : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hpositive : n * a.toWord.length ≤ u.length)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hlong : 16 * a.toWord.length ≤ v.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    B.toWord = L ++ v.toWord ++ R := by
  have hroot := root_properties_of_pow_mem_relators n r hn hr a ha
  have hane : a.toWord ≠ [] := fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  obtain ⟨_, _, hdelete, _⟩ := positive_complement_word_prefix_and_deletion
    a hroot.2 hane n K u hu hpositive v hv
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  have hsum := congrArg List.length hdelete
  have hsum' := congrArg List.length hdecomp
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hsum hsum'
  have hk : n + 15 ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ n + 14 by omega)
    rw [Nat.add_mul] at hmul
    omega
  have hvword : v.toWord = (List.replicate (k - n) a.toWord).flatten ++ b := by
    apply List.append_cancel_left (as := (List.replicate n a.toWord).flatten)
    rw [← hdelete, hdecomp, ← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      show n + (k - n) = k by omega]
  obtain ⟨D, _, hDcan, hD, hDword⟩ := exists_unchanged_rank_turn_of_long_power
    n r hn hr hprev A hA L u R hmax a ha k b hdecomp hb hk
  have hBD : B = D := by rw [hB, ← hD, hprev.fixed D hDcan]
  rw [hBD, hvword]
  simpa only [List.append_assoc] using hDword

end BurnsideX.Proof
