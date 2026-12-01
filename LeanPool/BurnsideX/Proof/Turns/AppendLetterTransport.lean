/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Turns.AppendLetterPrefix
public import LeanPool.BurnsideX.Proof.Turns.LongPrefixMaximality
public import Mathlib.Tactic.Group

/-! # Transport of a designated high turn past one final letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: append one literal letter to both ends of the SAME designated
turn and normalize at the old rank. The old prefix correction can remove
fewer than fifteen periods and the letter costs at most one more. Retain
actual directed turns, including a vanishing transported step. No common
bound on any intermediate words is assumed. -/
theorem rank_turn_append_letter_of_measure (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (t : ℕ) (ht : 16 ≤ t)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n s ((t : ℚ) + 16) A B)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    IsRankTurnAtLeast n s t
      (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x]))
      (rankCanonicalForm n (s - 1) (B * FreeGroup.mk [x])) := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n s ((t : ℚ) + 16) A B).mp hturn
  have hcore := hprev (s - 1) le_rfl
  have hlong : (t + 16) * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hwordA := ((isMaximalRankOccurrence_iff n s A L u R).mp hmax).2.1
  let v := (List.replicate t a.toWord).flatten
  let A' := rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])
  have hvpre : v <+: u := List.prefix_of_prefix_length_le
    (flatten_replicate_prefix a.toWord (le_max_right K t))
    (hu.trans (flatten_replicate_prefix a.toWord (le_max_left K t))) (by
      simp only [v, PowerRemainder.length_flatten_replicate]
      have hlong' := hlong
      rw [Nat.add_mul] at hlong'
      omega)
  have hvlong : 16 * a.toWord.length ≤ v.length := by
    simp only [v, PowerRemainder.length_flatten_replicate]
    exact Nat.mul_le_mul_right a.toWord.length ht
  have hprefix : L ++ v <+: A'.toWord :=
    rank_occurrence_prefix_after_letter m n hbound s hs hcore
      A hA L u R hwordA a ha K hu t hlong x hx
  obtain ⟨S, hS⟩ := hprefix
  obtain ⟨w, T, J, hnew, hperiod, hvw⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix m n hm hn hbound s hs hprev
      A A' L u R v S hmax a ha K hu hvpre hvlong hS.symm
  have hnewword := ((isMaximalRankOccurrence_iff n s A' L w T).mp hnew).2.1
  have hAgroup : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hwordA
  have hA'group : A' = FreeGroup.mk L * FreeGroup.mk w * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hnewword
  let C := FreeGroup.mk L * (a ^ n)⁻¹ * (FreeGroup.mk L)⁻¹
  have hrawA : C * A = FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R := by
    rw [hAgroup]
    dsimp only [C]
    group
  have hrawNew : C * A' = FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk w * FreeGroup.mk T := by
    rw [hA'group]
    dsimp only [C]
    group
  have houtput : rankCanonicalForm n (s - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk w * FreeGroup.mk T) =
      rankCanonicalForm n (s - 1) (B * FreeGroup.mk [x]) := by
    calc
      _ = rankCanonicalForm n (s - 1) (C * A') := congrArg _ hrawNew.symm
      _ = rankCanonicalForm n (s - 1) (C * (A * FreeGroup.mk [x])) :=
        rankCanonicalForm_mul_right hcore C (A * FreeGroup.mk [x])
      _ = rankCanonicalForm n (s - 1) ((C * A) * FreeGroup.mk [x]) :=
        congrArg (rankCanonicalForm n (s - 1)) (mul_assoc C A (FreeGroup.mk [x])).symm
      _ = rankCanonicalForm n (s - 1)
          (rankCanonicalForm n (s - 1) (C * A) * FreeGroup.mk [x]) :=
        (rankCanonicalForm_mul_left hcore (C * A) (FreeGroup.mk [x])).symm
      _ = _ := by rw [hrawA, ← hB]
  have hnewmeasure : (t : ℚ) * a.toWord.length ≤ (w.length : ℚ) := by
    have hlen := hvw.length_le
    simp only [v, PowerRemainder.length_flatten_replicate] at hlen
    exact_mod_cast hlen
  exact (isRankTurnAtLeast_iff n s t A'
    (rankCanonicalForm n (s - 1) (B * FreeGroup.mk [x]))).mpr
      ⟨rankCanonicalForm_mem hcore _, L, w, T, a, J, hnew, ha, hperiod,
        hnewmeasure, houtput.symm⟩

/-- The original high-turn specialization. -/
theorem rank_high_turn_append_letter_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n s 156 A B)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    Relation.ReflTransGen (IsRankTurnAtLeast n s 139)
      (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x]))
      (rankCanonicalForm n (s - 1) (B * FreeGroup.mk [x]))
:= by
  exact Relation.ReflTransGen.single (rank_turn_append_letter_of_measure m n hm hn hbound s hs
    hprev 139 (show 16 ≤ 139 from Nat.le_add_right 16 123) A B (by
      have hthreshold : ((139 : ℕ) : ℚ) + 16 = 155 := (Nat.cast_add 139 16).symm
      rw [hthreshold]
      exact hturn.mono_threshold ((Nat.cast_le (α := ℚ)).mpr (Nat.le_succ 155))) x hx)

/-- Concatenate the transported actual steps. The only endpoint changes
come from appending the SAME letter throughout the original chain. -/
theorem rank_high_turn_chain_append_letter_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s 156) A B)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    Relation.ReflTransGen (IsRankTurnAtLeast n s 139)
      (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x]))
      (rankCanonicalForm n (s - 1) (B * FreeGroup.mk [x])) := by
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.trans (rank_high_turn_append_letter_chain m n hm hn hbound s hs hprev _ _ hstep x hx)

end BurnsideX.Proof
