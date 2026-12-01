/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalShapeInterface
public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # The full marked local shape for a long positive remainder -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- When at least fifteen full periods remain, the actual normalized turn
retains both contexts and needs empty correcting caps, including at rank two. -/
theorem exists_positive_rank_turn_local_shape {m n s : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (s - 1) triangles)
    (C a : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool))
    (hmark : IsMaximalRankOccurrence n s C L u R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : n + 15 ≤ k) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  have hroot := root_properties_of_pow_mem_relators n s hn hs a ha
  have hane : a.toWord ≠ [] := fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hpositive : n * a.toWord.length ≤ u.length := by
    have hlength := congrArg List.length hdecomp
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
    exact (Nat.mul_le_mul_right a.toWord.length (by omega : n ≤ k)).trans (by omega)
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨J, hvfrac, hdelete, _⟩ := positive_complement_word_prefix_and_deletion
    a hroot.2 hane n K u hu hpositive v rfl
  have hvword : v.toWord = (List.replicate (k - n) a.toWord).flatten ++ b := by
    apply List.append_cancel_left (as := (List.replicate n a.toWord).flatten)
    rw [← hdelete, hdecomp, ← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      show n + (k - n) = k by omega]
  obtain ⟨C', _, hC'can, hmodified, hC'word⟩ := exists_unchanged_rank_turn_of_long_power
    n s hn hs hprev C hC L u R hmark a ha k b hdecomp hb hk
  have hsourceWord := ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1
  have hsourceReduced : FreeGroup.IsReduced (L ++ u ++ R) := by
    rw [← hsourceWord]
    exact FreeGroup.isReduced_toWord
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq
        hsourceReduced.left_of_append.left_of_append]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hsourceReduced.right_of_append]
  have hfree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
      ¬(List.replicate 15 c.toWord).flatten <:+: (1 : FreeGroup (Fin m)).toWord :=
    not_rank_power_fifteen_in_free_fragment n s hn hs 1
      (isPowerFreeModulo_one n (s - 1) 15 (by omega)) _ (List.infix_refl _)
  refine ⟨C', FreeGroup.mk L, v, FreeGroup.mk R, {
    target := ?_
    prefix_cut := by rw [hLword]
    suffix_cut := by rw [hRword]; exact List.suffix_append _ _
    suffix_length := by
      rw [hRword]
      have hpos := List.length_pos_iff.mpr hane
      omega
    word := ?_
    rank_two_middle := ?_
    middle := ?_
    geometry := Or.inl ⟨hdelete, hLword, hRword, rfl⟩ }⟩
  · rw [← hmodified, hprev.fixed C' hC'can]
  · rw [hLword, hRword, hvword]
    simpa only [List.append_assoc] using hC'word
  · intro htwo
    subst s
    refine ⟨[], v.toWord, [], ?_⟩
    exact ⟨by simp only [List.nil_append, List.append_nil],
      ⟨(⟨0, hm⟩, true), (⟨0, hm⟩, true), 0, 0, rfl⟩,
      ⟨(⟨0, hm⟩, true), (⟨0, hm⟩, true), 0, 0, rfl⟩,
      Or.inr ⟨a, J, ha, hvfrac⟩⟩
  · refine ⟨1, 1, v.toWord, ?_, hfree, hfree, Or.inr ⟨a, J, ha, hvfrac⟩⟩
    simp only [FreeGroup.toWord_one, List.nil_append, List.append_nil]

end BurnsideX.Proof
