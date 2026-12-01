/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers
public import LeanPool.BurnsideX.ART.Word.PowerRemainder
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Uniqueness up to phase of an eventual literal periodic template -/

@[expose] public section

namespace ART

/-- Comparing two consecutive sufficiently large words identifies the
length of their repeated periods, even with different fixed outer words. -/
theorem period_lengths_eq_of_eventual_literal_templates {α : Type*}
    (words : ℕ → List α) (P C Q P' C' Q' : List α) (K K' N₀ N₀' : ℕ)
    (h : ∀ N, N₀ ≤ N → words N = P ++ (List.replicate (N - K) C).flatten ++ Q)
    (h' : ∀ N, N₀' ≤ N → words N = P' ++ (List.replicate (N - K') C').flatten ++ Q') :
    C.length = C'.length := by
  let T := N₀ + N₀' + K + K'
  have hT : N₀ ≤ T ∧ N₀' ≤ T ∧ K ≤ T ∧ K' ≤ T := by dsimp only [T]; omega
  have hlen := congrArg List.length ((h T hT.1).symm.trans (h' T hT.2.1))
  have hlenNext := congrArg List.length
    ((h (T + 1) (by omega)).symm.trans (h' (T + 1) (by omega)))
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen hlenNext
  rw [show T + 1 - K = (T - K) + 1 by omega,
    show T + 1 - K' = (T - K') + 1 by omega] at hlenNext
  simp only [Nat.add_mul, Nat.one_mul] at hlenNext
  omega

/-- Any two eventual literal templates for the same words have rotated
periods. No uniqueness of the fixed contexts or seed exponents is asserted. -/
theorem periods_isRotated_of_eventual_literal_templates {α : Type*}
    (words : ℕ → List α) (P C Q P' C' Q' : List α) (K K' N₀ N₀' : ℕ)
    (h : ∀ N, N₀ ≤ N → words N = P ++ (List.replicate (N - K) C).flatten ++ Q)
    (h' : ∀ N, N₀' ≤ N → words N = P' ++ (List.replicate (N - K') C').flatten ++ Q') :
    List.IsRotated C C' := by
  have hlength := period_lengths_eq_of_eventual_literal_templates
    words P C Q P' C' Q' K K' N₀ N₀' h h'
  by_cases hnil : C = []
  · have hnil' : C' = [] := List.length_eq_zero_iff.mp (by
      simpa only [hnil, List.length_nil] using hlength.symm)
    rw [hnil, hnil']
  have hpositive : 1 ≤ C.length := by
    have := List.length_pos_iff.mpr hnil
    omega
  let i := P'.length
  let N := N₀ + N₀' + K + K' + P.length + P'.length + 2
  have hN : N₀ ≤ N ∧ N₀' ≤ N ∧ i + 1 ≤ N - K ∧
      P.length + i + 1 ≤ N - K' := by dsimp only [N, i]; omega
  have hsplit : N - K = i + 1 + (N - K - (i + 1)) := by omega
  have hcopy : words N = (P ++ (List.replicate i C).flatten) ++ C ++
      ((List.replicate (N - K - (i + 1)) C).flatten ++ Q) := by
    calc
      words N = P ++ (List.replicate (i + 1 + (N - K - (i + 1))) C).flatten ++ Q := by
        rw [← hsplit]
        exact h N hN.1
      _ = _ := by
        simp only [List.replicate_add, List.flatten_append, List.replicate_one,
          List.flatten_singleton, List.append_assoc]
  have hPsmall : P.length ≤ P.length * C.length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left P.length hpositive
  have hP'small : P'.length ≤ i * C.length := by
    simpa only [Nat.mul_one, i] using Nat.mul_le_mul_left P'.length hpositive
  have hmul := Nat.mul_le_mul_right C.length hN.2.2.2
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hinfix : C <:+: (List.replicate (N - K') C').flatten := by
    apply isInfix_of_literal_interval_containment (words N)
      (P ++ (List.replicate i C).flatten) C
      ((List.replicate (N - K - (i + 1)) C).flatten ++ Q)
      P' (List.replicate (N - K') C').flatten Q' hcopy (h' N hN.2.1)
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      rw [← hlength]
      omega
  obtain ⟨X, Y, hcut, hprefix⟩ := exists_cyclic_cut_of_replicate_infix
    C' C (N - K') hinfix
  have hcutLength : (Y ++ X).length = C.length := by
    have hlen := congrArg List.length hcut
    simp only [List.length_append] at hlen ⊢
    omega
  have hone : Y ++ X <+: (List.replicate (N - K' + 1) (Y ++ X)).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix (Y ++ X) (show 1 ≤ N - K' + 1 by omega)
  obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hprefix hone (by omega)
  have hrestLength := congrArg List.length hrest
  have hrestNil : rest = [] := List.length_eq_zero_iff.mp (by
    simp only [List.length_append] at hrestLength hcutLength
    omega)
  have hC : C = Y ++ X := by simpa only [hrestNil, List.append_nil] using hrest
  rw [hC, hcut]
  exact List.isRotated_append

end ART
