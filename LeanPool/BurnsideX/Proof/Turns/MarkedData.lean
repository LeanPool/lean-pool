/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal

/-! # A marked cut determines the full long-occurrence data -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Equal marked prefixes in the same ambient word identify the containing
maximal intervals, their aligned roots, and both sides of the fixed core. -/
theorem marked_rank_occurrence_data_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (C : FreeGroup (Fin m)) (a b₁ b₂ : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb₁ : b₁ ^ n ∈ relators n r) (hb₂ : b₂ ^ n ∈ relators n r)
    (w : List (Fin m × Bool)) (K : ℕ) (hw : w <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ w.length) (hblen : b₁.toWord.length = a.toWord.length)
    (y₁ y₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (P₁ Q₁ P₂ Q₂ : List (Fin m × Bool))
    (hmax₁ : IsMaximalRankOccurrence n r C y₁.1 y₁.2.1 y₁.2.2)
    (hmax₂ : IsMaximalRankOccurrence n r C y₂.1 y₂.2.1 y₂.2.2)
    (hp₁ : ∃ J : ℕ, y₁.2.1 <+: (List.replicate J b₁.toWord).flatten)
    (hp₂ : ∃ J : ℕ, y₂.2.1 <+: (List.replicate J b₂.toWord).flatten)
    (hword₁ : y₁.2.1 = P₁ ++ w ++ Q₁) (hword₂ : y₂.2.1 = P₂ ++ w ++ Q₂)
    (hmark : y₁.1 ++ P₁ = y₂.1 ++ P₂) : y₁ = y₂ ∧ b₁ = b₂ ∧ P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hCword := ((isMaximalRankOccurrence_iff n r C y₁.1 y₁.2.1 y₁.2.2).mp hmax₁).2.1
  have htraceword : C.toWord = (y₁.1 ++ P₁) ++ w ++ (Q₁ ++ y₁.2.2) := by
    simpa only [hword₁, List.append_assoc] using hCword
  have hmarklen := congrArg List.length hmark
  simp only [List.length_append] at hmarklen
  obtain ⟨hL, hu, hR⟩ := IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r
      hprev
    C (y₁.1 ++ P₁) w (Q₁ ++ y₁.2.2) htraceword a ha K hw hlong
      y₁.1 y₁.2.1 y₁.2.2 y₂.1 y₂.2.1 y₂.2.2 hmax₁ hmax₂
      (by simp only [List.length_append]; omega)
      (by simp only [hword₁, List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [hword₂, List.length_append]; omega)
  have hY : y₁ = y₂ := Prod.ext hL (Prod.ext hu hR)
  have hP : P₁ = P₂ := by
    apply List.append_cancel_left (as := y₁.1)
    simpa only [← hL] using hmark
  have hQ : Q₁ = Q₂ := by
    apply List.append_cancel_left (as := P₁ ++ w)
    simpa only [hP, List.append_assoc] using hword₁.symm.trans (hu.trans hword₂)
  obtain ⟨J₁, hperiod₁⟩ := hp₁
  obtain ⟨J₂, hperiod₂⟩ := hp₂
  have hlongWord : 16 * b₁.toWord.length ≤ y₁.2.1.length := by
    rw [hblen, hword₁, List.length_append, List.length_append]
    omega
  have hb : b₁ = b₂ := eq_of_aligned_rank_periods_long n r (by omega) hr b₁ b₂ hb₁ hb₂ y₁.2.1 J₁ J₂
    hperiod₁ (by simpa only [hu] using hperiod₂) hlongWord
  exact ⟨hY, hb, hP, hQ⟩

end BurnsideX.Proof
