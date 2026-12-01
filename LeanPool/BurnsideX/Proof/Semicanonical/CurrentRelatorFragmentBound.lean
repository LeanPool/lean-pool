/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorFractionCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.CorrectingCapBounds
public import LeanPool.BurnsideX.Proof.Rank.ConstructionInterface

/-! # Transfer a raw current-relator fragment bound in the used range -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- For κ≥30, fitting corrections use the actual two caps and a retained
source factor; covering corrections use the stronger absolute bound60. The
separately free pieces are never merged or asserted to form a free word. -/
theorem not_hasLargeRankPower_old_normalized_current_fragment_of_bounded (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (R U : FreeGroup (Fin m)) (hR : R ∈ relators n s) (hU : U.toWord <:+: R.toWord)
    (κ : ℚ) (hraw : ¬HasLargeRankPower n s κ U) (hκ : 30 ≤ κ) :
    ¬HasLargeRankPower n s (κ + 30) (rankCanonicalForm n (s - 1) U) := by
  obtain hCaps | hFour := exists_current_relator_fraction_caps_or_four_free_pieces
    n s (by omega) hs (fun j hj => (hprev j hj).toRankCoreHypotheses) R U hR hU
  · obtain ⟨D, P, E, hword, hPU, hD, hE⟩ := hCaps
    exact not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound s (by omega)
      (fun j hj => (hprev j hj).toRankCoreHypotheses) κ D P E
      (rankCanonicalForm n (s - 1) U) hword (not_hasLargeRankPower_of_infix hraw hPU) hD hE
  · obtain ⟨D₀, D₁, D₂, D₃, hword, h₀, h₁, h₂, h₃⟩ := hFour
    have hmiddle : D₁.toWord ++ D₂.toWord <:+:
        (rankCanonicalForm n (s - 1) U).toWord :=
      ⟨D₀.toWord, D₃.toWord, by simpa only [List.append_assoc] using hword.symm⟩
    have hred := FreeGroup.isReduced_toWord.infix hmiddle
    let P := FreeGroup.mk (D₁.toWord ++ D₂.toWord)
    have hPword : P.toWord = D₁.toWord ++ D₂.toWord := by
      rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
      fun j hj => (hprev j hj).toRankCoreHypotheses
    have hPbound : ¬HasLargeRankPower n s 30 P := by
      simpa only [zero_add] using
        not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound s (by omega)
          hcores 0 D₁ 1 D₂ P
          (by simpa only [FreeGroup.toWord_one, List.append_nil] using hPword)
          (not_hasLargeRankPower_one n s 0 le_rfl) h₁ h₂
    have hsixty : ¬HasLargeRankPower n s 60 (rankCanonicalForm n (s - 1) U) := by
      simpa only [show (30 : ℚ) + 30 = 60 by norm_num] using
        not_hasLargeRankPower_of_powerFreeModulo_caps m n hm hn hbound s (by omega)
          hcores 30 D₀ P D₃ (rankCanonicalForm n (s - 1) U)
          (by rw [hPword]; simpa only [List.append_assoc] using hword) hPbound h₀ h₃
    exact fun h => hsixty (h.mono_threshold (by linarith only [hκ]))

end BurnsideX.Proof
