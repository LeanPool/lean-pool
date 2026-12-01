/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CutUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.SeamCrossing

/-! # One dominant occurrence fixes every oversized seam turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A dominant seam occurrence has long traces on both sides. Any other
oversized seam occurrence has a long trace on at least one side, which
identifies the two positioned maximal occurrences. -/
theorem IsMaximalRankOccurrence.eq_of_dominant_free_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 32 ≤ κ) (q : ℕ) (B P S : FreeGroup (Fin m))
    (Q : List (Fin m × Bool)) (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R M v T : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r B L u R)
    (hvMax : IsMaximalRankOccurrence n r B M v T)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hlargeU : (κ + q + 16) * a.toWord.length ≤ (u.length : ℚ))
    (hlargeV : (κ + q) * b.toWord.length < (v.length : ℚ)) :
    L = M ∧ u = v ∧ R = T := by
  have htraces := bounded_free_middle_occurrence_has_two_long_traces
    m n hm hn hbound r hr hprev κ q B P S a Q hword hP hS hQ L u R ha K hu
      ((isMaximalRankOccurrence_iff n r B L u R).mp huMax).2.1 hlargeU
  obtain ⟨x, z, hPx, hSz, hvword, _hx, _hz⟩ :=
    bounded_rank_free_middle_occurrence_crosses m n hm hn hbound r hr hprev
      κ q B P S b Q hword hP hS hQ M v T hb J hv
        ((isMaximalRankOccurrence_iff n r B M v T).mp hvMax).2.1 hlargeV
  have hQU : Q <:+: v := ⟨x, z, by simpa only [List.append_assoc] using hvword.symm⟩
  have hshort := rank_fractional_infix_length_lt_of_rank_power_free
    m n hm hn hbound r hr hprev b hb q J Q Q hQ (List.infix_refl _) (hQU.trans hv.isInfix)
  have hshortQ : (Q.length : ℚ) < (q : ℚ) * b.toWord.length := by exact_mod_cast hshort
  have hsum : (v.length : ℚ) = (x.length : ℚ) + Q.length + z.length := by
    rw [hvword, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  have hlong : 16 * b.toWord.length ≤ x.length ∨ 16 * b.toWord.length ≤ z.length := by
    by_contra hneither
    push Not at hneither
    have hxQ : (x.length : ℚ) < 16 * b.toWord.length := by exact_mod_cast hneither.1
    have hzQ : (z.length : ℚ) < 16 * b.toWord.length := by exact_mod_cast hneither.2
    have hκb : (32 : ℚ) * b.toWord.length ≤ κ * b.toWord.length :=
      mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)
    rw [add_mul] at hlargeV
    linarith only [hlargeV, hsum, hshortQ, hxQ, hzQ, hκb]
  have hPlen := congrArg List.length hPx
  have hSlen := congrArg List.length hSz
  have hvlen := congrArg List.length hvword
  simp only [List.length_append] at hPlen hSlen hvlen
  rcases hlong with hx | hz
  · exact huMax.eq_of_long_prefixes_at_cut m n hm hn hbound r hprev B L u R M v T hvMax
      a b ha hb K J hu hv P.toWord.length htraces.1 (by omega) (by omega) (by omega)
  · exact huMax.eq_of_long_suffixes_at_cut m n hm hn hbound r hprev B L u R M v T hvMax
      a b ha hb K J hu hv (P.toWord.length + Q.length) htraces.2 (by omega) (by omega) (by omega)

end BurnsideX.Proof
