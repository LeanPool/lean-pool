/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement
public import LeanPool.BurnsideX.Proof.Semicanonical.BandLaws

/-! # Nonempty inputs remain nonempty through bounded refinement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A bounded measured path cannot end at the identity unless it started
there: reverse its last step using the actual maximal complement. -/
theorem ne_one_of_bounded_measured_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ θ : ℚ) (hκ : κ ≤ ((n - 46 : ℕ) : ℚ)) (hθ : 15 ≤ θ)
    {A B : FreeGroup (Fin m)} (hA : A ≠ 1)
    (hpath : Relation.ReflTransGen (fun X Y =>
      ¬HasLargeRankPower n s κ X ∧ ¬HasLargeRankPower n s κ Y ∧
        IsRankTurnAtLeast n s θ X Y) A B) : B ≠ 1 := by
  induction hpath with
  | refl => exact hA
  | @tail B C _ hstep _ =>
    intro hC
    have hback := IsRankTurnAtLeast.inverse_of_upper_bound m n hm hn hbound s hs hprev
      κ hκ B C (IsRankTurnAtLeast.mono_threshold hθ hstep.2.2) hstep.1
    rw [hC] at hback
    exact not_isRankTurnAtLeast_one n s (by omega) B hback

/-- Sharper refinement preserves nonemptiness, with an explicit bound on
every intermediate source. No quotient classification is used. -/
theorem exists_nonempty_lambda_semicanonical_refinement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1)) (hne : A ≠ 1)
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 76) A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧ B ≠ 1 ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) A := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨B, hB, hboundB, hpath⟩ := exists_semicanonical_refinement_chain m n hm hn hbound
    s hs hprev ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 76) le_rfl
    (by linarith) (by linarith only [hnQ]) A hA hsmall
  have hκ : (n : ℚ) / 2 + 76 + 31 ≤ ((n - 46 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
    linarith only [hnQ]
  have hneB := ne_one_of_bounded_measured_chain m n hm hn hbound s hs hprev
    ((n : ℚ) / 2 + 76 + 31) ((n : ℚ) / 2 + 15) hκ
    (by linarith only [hnQ]) hne hpath
  have hraw : Relation.ReflTransGen (IsRankTurn n s) A B :=
    Relation.ReflTransGen.mono (r := fun X Y =>
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 76 + 31) X ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 76 + 31) Y ∧
        IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15) X Y)
      (fun _ _ hstep => hstep.2.2.isRankTurn) A B hpath
  refine ⟨B, hB, ?_, hneB, rankTurn_chain_preserves_coset (hprev (s - 1) le_rfl) hraw⟩
  simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 by ring] using hboundB

end BurnsideX.Proof
