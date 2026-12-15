/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicOccurrenceTranslation
public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality

/-! # Actual maximal translates in a displayed power of the winner word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every proper phase-aligned translate of the same interior mark remains
maximal in the containing whole word. Its exact global start and right
context length are retained. This counts occurrences rather than words. -/
theorem exists_maximal_rank_periodic_translate (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a W : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (N : ℕ) (P Q L u R : List (Fin m × Bool))
    (hW : W.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hmax : IsMaximalRankOccurrence n s (a ^ N) L u R) (hL : L ≠ []) (hR : R ≠ [])
    (k : ℕ) (hstart : 0 < L.length % a.toWord.length + k * a.toWord.length)
    (hend : L.length % a.toWord.length + k * a.toWord.length + u.length <
      N * a.toWord.length) :
    ∃ L' R' : List (Fin m × Bool), IsMaximalRankOccurrence n s W L' u R' ∧
      L'.length = P.length + L.length % a.toWord.length + k * a.toWord.length ∧
      R'.length = Q.length +
        (N * a.toWord.length - (L.length % a.toWord.length + k * a.toWord.length + u.length)) := by
  let t := L.length % a.toWord.length + k * a.toWord.length
  have hword := ((isMaximalRankOccurrence_iff n s (a ^ N) L u R).mp hmax).2.1
  have hpowerword := word_pow_of_cyclicallyReduced a hacyc N
  have hlength : (a ^ N).toWord.length = N * a.toWord.length := by
    rw [hpowerword]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hperiod : List.HasPeriod (a ^ N).toWord a.toWord.length := by
    rw [hpowerword]
    exact hasPeriod_flatten_replicate a.toWord N
  have hphase : L.length % a.toWord.length = t % a.toWord.length := by
    simp only [t, Nat.add_mul_mod_self_right, Nat.mod_mod]
  obtain ⟨L₀, R₀, hlocal, hL₀, hlast, hhead⟩ :=
    exists_periodic_occurrence_translation_with_neighbors (a ^ N).toWord L u R
      a.toWord.length t hperiod hword hL hR hphase hstart (by simpa only [hlength] using hend)
  have hlocalLength := congrArg List.length hlocal
  simp only [List.length_append, hlength, hL₀] at hlocalLength
  have hL₀ne : L₀ ≠ [] := by
    intro hzero
    have hlen : L₀.length = 0 := by rw [hzero]; rfl
    omega
  have hR₀ne : R₀ ≠ [] := by
    intro hzero
    have hlen : R₀.length = 0 := by rw [hzero]; rfl
    dsimp only [t] at hlocalLength
    omega
  have hlast' : (P ++ L₀).getLast? = L₀.getLast? := by
    cases h : L₀.getLast? with
    | none => exact False.elim (hL₀ne (List.getLast?_eq_none_iff.mp h))
    | some c => simp only [List.getLast?_append, h, Option.some_or]
  have hhead' : (R₀ ++ Q).head? = R₀.head? := by
    cases R₀ with
    | nil => exact False.elim (hR₀ne rfl)
    | cons c R₀ => rfl
  have hglobal : W.toWord = (P ++ L₀) ++ u ++ (R₀ ++ Q) := by
    rw [hW, ← hpowerword, hlocal]
    simp only [List.append_assoc]
  refine ⟨P ++ L₀, R₀ ++ Q, ?_, ?_, ?_⟩
  · exact hmax.of_same_neighbors m n hm hn hbound s hprev (a ^ N) W L u R
      (P ++ L₀) (R₀ ++ Q) hglobal (hlast.trans hlast'.symm) (hhead.trans hhead'.symm)
  · simp only [List.length_append, hL₀, t, Nat.add_assoc]
  · simp only [List.length_append]
    dsimp only [t] at hlocalLength
    omega

end BurnsideX.Proof
