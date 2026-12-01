/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerStabilityIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement

/-! # Iterating actual winner stability and agreement with canonicalization

The μ-domain one-turn statement is kept separate from the auxiliary quotient
relation. Margin agreement uses a refinement whose entire path stays in μ.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Actual μ-bounded paths preserve the output word. Intermediate runs are
obtained from the separately proved existence packet, not assumed selected. -/
theorem rank_winner_output_eq_of_mu_chain_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hlaws : RankWinnerOutputHypotheses m n (r + 1) (IsRankWinnerOutput n (r + 1)))
    (A B U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r)
    (hsmallA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A)
    (hpath : Relation.ReflTransGen (fun X Y =>
      (X ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) X) ∧
      (Y ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) Y) ∧
        IsRankTurnAtLeast n (r + 1) 15 X Y) A B)
    (hAU : IsRankWinnerOutput n (r + 1) A U)
    (hBV : IsRankWinnerOutput n (r + 1) B V) : U = V := by
  induction hpath generalizing U V with
  | refl =>
    exact rank_winner_output_unique_succ m n hm hn hbound r hr triangles hprev
      A U V hA hsmallA hAU hBV
  | @tail B C _ hstep ih =>
    obtain ⟨W, hBW⟩ := hlaws.exists_output B
      (by simpa only [Nat.add_sub_cancel] using hstep.1.1) hstep.1.2
    exact (ih U W hAU hBW).trans
      (rank_winner_output_eq_of_mu_turn_succ m n hm hn hbound r hr triangles hprev
        B C W V hstep.1.1 hstep.2.1.1 hstep.1.2 hstep.2.1.2 hstep.2.2 hBW hBV)

/-- Agreement on μ−31 inputs follows from the actual bounded refinement,
not from extending auxiliary quotient stability to a larger domain. -/
theorem rankCanonicalForm_eq_winner_output_of_margin_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hlaws : RankWinnerOutputHypotheses m n (r + 1) (IsRankWinnerOutput n (r + 1)))
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (A U : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (hmargin : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154) A)
    (hAU : IsRankWinnerOutput n (r + 1) A U) : rankCanonicalForm n (r + 1) A = U := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles := by
    intro i hi
    exact (hprev i (by omega)).toRankCoreHypotheses
  obtain ⟨B, hB, hsmallB, hpath⟩ := exists_semicanonical_refinement_chain m n hm hn hbound
    (r + 1) (by omega) hprevCore ((n : ℚ) / 2 + 15) ((n : ℚ) - 154)
    le_rfl (by linarith only [hnQ]) (by linarith) A
    (by simpa only [Nat.add_sub_cancel] using hA) hmargin
  have hsmallB' : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) B := by
    simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 by ring] using hsmallB
  have hBmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) B :=
    fun h => hsmallB' (h.mono_threshold (by linarith only [hnQ]))
  obtain ⟨V, hBV⟩ := hlaws.exists_output B hB hBmu
  have hVcan : V ∈ canonicalWords n (r + 1) :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) V).mpr
      ⟨B, hB, hsmallB', hBV⟩
  have hP : Relation.ReflTransGen (fun X Y =>
      (X ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) X) ∧
      (Y ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) Y) ∧
        IsRankTurnAtLeast n (r + 1) 15 X Y) A B := by
    apply Relation.ReflTransGen.mono (r := fun X Y =>
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154 + 31) X ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 154 + 31) Y ∧
        IsRankTurnAtLeast n (r + 1) ((n : ℚ) / 2 + 15) X Y) ?_ A B hpath
    intro X Y hstep
    have hturn := IsRankTurnAtLeast.mono_threshold (by linarith only [hnQ] :
      (15 : ℚ) ≤ (n : ℚ) / 2 + 15) hstep.2.2
    have hX := ((isRankTurnAtLeast_iff n (r + 1) 15 X Y).mp hturn).1
    have hY := hturn.isRankTurn.mem_canonicalWords (hprevCore r (by omega))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hturn⟩
    · simpa only [Nat.add_sub_cancel] using hX
    · simpa only [show (n : ℚ) - 154 + 31 = (n : ℚ) - 123 by ring] using hstep.1
    · simpa only [Nat.add_sub_cancel] using hY
    · simpa only [show (n : ℚ) - 154 + 31 = (n : ℚ) - 123 by ring] using hstep.2.1
  have hAmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A :=
    fun h => hmargin (h.mono_threshold (by linarith))
  have hUV := rank_winner_output_eq_of_mu_chain_succ m n hm hn hbound r hr
    triangles hprev hlaws A B U V hA hAmu hP hAU hBV
  have hUcan : U ∈ canonicalWords n (r + 1) := by rw [hUV]; exact hVcan
  have hcoset := (hlaws.output_properties A U
    (by simpa only [Nat.add_sub_cancel] using hA) hAmu hAU).2.2
  exact ((hnormal.classify A U).mpr hcoset.symm).trans (hnormal.fixed U hUcan)

end BurnsideX.Proof
