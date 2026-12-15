/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizedFactorCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.CorrectingCapBounds

/-! # The preceding-rank normalization of a successor canonical subword -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem not_hasLargeRankPower_four_free_pieces
    {m : ℕ} (n r : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (B D₀ D₁ D₂ D₃ : FreeGroup (Fin m))
    (hword : B.toWord = D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord)
    (h₀ : IsPowerFreeModulo n r 15 D₀) (h₁ : IsPowerFreeModulo n r 15 D₁)
    (h₂ : IsPowerFreeModulo n r 15 D₂) (h₃ : IsPowerFreeModulo n r 15 D₃) :
    ¬HasLargeRankPower n (r + 1) 60 B := by
  have hmiddle : D₁.toWord ++ D₂.toWord <:+:
      B.toWord :=
    ⟨D₀.toWord, D₃.toWord, by simpa only [List.append_assoc] using hword.symm⟩
  have hred := FreeGroup.isReduced_toWord.infix hmiddle
  let P := FreeGroup.mk (D₁.toWord ++ D₂.toWord)
  have hPword : P.toWord = D₁.toWord ++ D₂.toWord := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => hprev i (by omega)
  have hPbound : ¬HasLargeRankPower n (r + 1) 30 P := by
    simpa only [zero_add] using
      not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound
        (r + 1) (by omega) hprev' 0 D₁ 1 D₂ P
        (by simpa only [FreeGroup.toWord_one, List.append_nil] using hPword)
        (not_hasLargeRankPower_one n (r + 1) 0 le_rfl) h₁ h₂
  simpa only [show (30 : ℚ) + 30 = 60 by norm_num] using
    not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound
      (r + 1) (by omega) hprev' 30 D₀ P D₃ B
      (by rw [hPword]; simpa only [List.append_assoc] using hword) hPbound h₀ h₃

/-- An actual old prefix triangle either fits inside the factor, retaining
the two free caps and an original factor, or covers it and gives four separate
free output pieces with absolute bound60. Both cases imply λ+30. Only bounded
old-rank laws are used, with no successor realization or current quotient law. -/
theorem rank_normalized_subword_bound_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (hAold : A ∈ canonicalWords n r)
    (hsmallA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A)
    (hsub : b.toWord <:+: A.toWord) :
    ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 76) (rankCanonicalForm n r b) := by
  -- Preserve the historical named-argument API; the actual old-prefix proof
  -- uses the separately supplied old canonicality and current power bound.
  have _ambientCanonical := hA
  have _positivePredecessor := hr
  have hprevCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain hCaps | hFour := exists_normalized_factor_caps_or_four_free_pieces
    n r hprevCore A b hAold hsub
  · obtain ⟨D, P, E, hword, hPb, hD, hE⟩ := hCaps
    have hP := not_hasLargeRankPower_of_infix hsmallA (hPb.trans hsub)
    have h := not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound
      (r + 1) (by omega) (fun i hi => hprevCore i (by omega))
      ((n : ℚ) / 2 + 46) D P E (rankCanonicalForm n r b) hword hP hD hE
    simpa only [show (n : ℚ) / 2 + 46 + 30 = (n : ℚ) / 2 + 76 by ring] using h
  · obtain ⟨D₀, D₁, D₂, D₃, hword, h₀, h₁, h₂, h₃⟩ := hFour
    have hsixty := not_hasLargeRankPower_four_free_pieces n r hm hn hbound hprevCore
      (rankCanonicalForm n r b) D₀ D₁ D₂ D₃ hword h₀ h₁ h₂ h₃
    intro hlarge
    apply hsixty
    apply hlarge.mono_threshold
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    linarith only [hnQ]

end BurnsideX.Proof
