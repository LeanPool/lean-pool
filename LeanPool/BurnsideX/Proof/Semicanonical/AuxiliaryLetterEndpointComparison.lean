/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterCommonCompletion
public import LeanPool.BurnsideX.Proof.Semicanonical.HighChainConfluence

/-! # Comparing the two actual seam histories before the last letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: compare the prepared product A*B, followed by a lambda
representative and its final letter, with the prepared product A*can(B*x).
All endpoints, both preparation histories and the actual representative
equivalence are retained. The conclusion is a bounded word-level chain;
it assumes no multiplication, associativity or auxiliary Group law. This is
the actual seam/letter commutation and terminal-history argument of the paper. -/
theorem rank_auxiliary_right_letter_prepared_endpoints_equivalent (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B D F : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool)
    (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (D₀ : FreeGroup (Fin m)) (_ : D₀ ∈ canonicalWords n (s - 1))
    (_ : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D₀)
    (hDD₀ : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) D.val D₀)
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 47)
      A.val B.val p q X C L Q R U V)
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D.val)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V')
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C' F.val)
    (E : FreeGroup (Fin m)) (hsmallE : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) E)
    (hfinal : Relation.ReflTransGen (IsRankTurnAtLeast n s 139)
      (rankCanonicalForm n (s - 1) (D₀ * FreeGroup.mk [x])) E) :
    IsSemicanonicalTurnEquivalent n s E F.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hspos : 0 < s := (Nat.succ_pos 1).trans_le hs
  obtain ⟨H, _hH, hsmallH, hZH, hC'H⟩ :=
    exists_rank_appended_preparations_small_common_completion
      m n hm hn hbound s hs triangles hprev A B hA hB x hx
      p q X C L Q R U V p' q' X' C' L' Q' R' U' V' hprepared hprepared'
  have hSmallH : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H :=
    fun hlarge => hsmallH (hlarge.mono_threshold
      (add_le_add (natural_half_le_rational_half n) le_rfl))
  have hNarrowEnd : (n : ℚ) / 2 + 47 + 46 + 15 ≤ (n : ℚ) - 122 := by
    rw [show (n : ℚ) / 2 + 47 + 46 = (n : ℚ) / 2 + 93 from
          auxiliary_half_add_add n 47 46,
        show (n : ℚ) / 2 + 93 + 15 = (n : ℚ) / 2 + 108 from
          auxiliary_half_add_add n 93 15]
    exact auxiliary_half_add_le_sub (a := 108) (b := 122)
      ((Nat.le_add_right 460 31).trans hbound)
  have hWideEnd : (n : ℚ) / 2 + 77 + 46 ≤ (n : ℚ) - 122 :=
    auxiliary_preparation_wide_source_terminal_le ((Nat.le_add_right 491 0).trans hbound) le_rfl
  let Z := rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])
  have hZ : Z ∈ canonicalWords n (s - 1) :=
    rankCanonicalForm_mem (hcores (s - 1) le_rfl) _
  have hZbound : ¬HasLargeRankPower n s ((n : ℚ) - 122) Z := by
    have hletter := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s hspos
      hcores ((n : ℚ) / 2 + 47 + 46)
      (add_nonneg (auxiliary_half_add_nonneg n 47) (Nat.cast_nonneg 46 : (0 : ℚ) ≤ 46))
      C hprepared.canonical hprepared.bounded x hx
    exact fun hlarge => hletter (hlarge.mono_threshold hNarrowEnd)
  have hC'bound : ¬HasLargeRankPower n s ((n : ℚ) - 122) C' :=
    fun hlarge => hprepared'.bounded (hlarge.mono_threshold hWideEnd)
  have h156 : (156 : ℚ) ≤ (n : ℚ) / 2 + 15 :=
    auxiliary_nat_le_half_add (a := 156) ((Nat.le_add_right 312 179).trans hbound) 15
  have hCD₀ : Relation.ReflTransGen (IsRankTurnAtLeast n s 156) C D₀ :=
    (Relation.ReflTransGen.mono (fun _ _ ht => ht.mono_threshold h156) _ _ hpath).trans
      (Relation.ReflTransGen.mono (fun _ _ ht => ht.mono_threshold h156) _ _ hDD₀)
  have hZD₀ := rank_high_turn_chain_append_letter_chain m n hm hn hbound s hspos
    hcores C D₀ hCD₀ x hx
  have h139 : (139 : ℚ) ≤ (n : ℚ) / 2 + 15 :=
    auxiliary_nat_le_half_add (a := 139) ((Nat.le_add_right 278 213).trans hbound) 15
  have hC'F : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) C' F.val :=
    Relation.ReflTransGen.mono (fun _ _ ht => ht.mono_threshold h139) _ _ hpath'
  have hEH := semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s hspos
    hcores Z E H hZ hZbound hsmallE hSmallH (hZD₀.trans hfinal) hZH
  have hFH := semicanonical_equivalent_of_two_high_turn_chains m n hm hn hbound s hspos
    hcores C' F.val H hprepared'.canonical hC'bound F.property.2 hSmallH hC'F hC'H
  exact hEH.trans (hFH.symm m n hm hn hbound s hspos hcores)

end BurnsideX.Proof
