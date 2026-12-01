/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPreparedCompatibility
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPreparedEndpoints
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationFixed

/-! # Evaluating an auxiliary product using representatives in the wider input band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)

private theorem aux46_le_77 (n : ℕ) : (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 77 :=
  add_le_add le_rfl (show (46 : ℚ) ≤ 77 from Nat.cast_le.mpr (Nat.le_add_right 46 31))

include hm hn hbound hs hprev in
/-- A chosen representative of the normalized product supplies an actual endpoint
when the normalized product is too small to start a preparation turn. -/
theorem auxiliary_endpoint_of_normalized_refinement
    {A B D : FreeGroup (Fin m)} (hA : A ∈ canonicalWords n (s - 1))
    (hB : B ∈ canonicalWords n (s - 1))
    (ha : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) A)
    (hb : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) B)
    (hD : D ∈ canonicalWords n (s - 1)) (hd : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D)
    (hraw : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (rankCanonicalForm n (s - 1) (A * B)))
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
      (rankCanonicalForm n (s - 1) (A * B)) D) : RankAuxiliaryPreparedEndpointHypotheses m n s A B
          D := by
  let core := fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨E, hE⟩ := exists_rank_auxiliary_wide_prepared_endpoint
    m n hm hn hbound s hs core A B hA hB ha hb
  obtain ⟨p, q, X, C, L, Q, R, U, V, hprep, _⟩ := hE.history
  have h61 : (61 : ℚ) ≤ 77 := Nat.cast_le.mpr (Nat.le_add_right 61 16)
  have h46 : (0 : ℚ) < 46 := Nat.cast_pos.mpr (Nat.succ_pos 45)
  have hroom : (n : ℚ) / 2 + 61 < (n : ℚ) / 2 + 77 + 46 :=
    (add_le_add le_rfl h61).trans_lt (lt_add_of_pos_right _ h46)
  refine ⟨hA, hB, ha, hb, hD, hd, p, q, X, C, L, Q, R, U, V, hprep, ?_⟩
  rw [hprep.eq_normalized_product_of_bound ((Nat.succ_pos 490).trans_le hbound) hroom hraw]
  exact hpath

include hm hn hbound hs hprev in
/-- Compute the product of two narrow classes using a wide representative of
each input and an actual preparation and refinement ending in the narrow band. -/
theorem auxiliary_mul_eq_of_wide_representatives
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (A B D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (A' B' : FreeGroup (Fin m)) (hA : IsSemicanonicalTurnEquivalent n s A.val A')
    (hB : IsSemicanonicalTurnEquivalent n s B.val B')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A' B' D.val) :
    rankAuxiliaryMul n s (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B) =
      rankAuxiliaryClassOf n s D := by
  let core := fun i hi => (hprev i hi).toRankCoreHypotheses
  have wide (C : FreeGroup (Fin m)) (h : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) C) :
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) C :=
    fun hx => h (hx.mono_threshold (aux46_le_77 n))
  obtain ⟨F, p, q, X, C, L, Q, R, U, V, hprepared, hpath⟩ :=
    exists_rank_auxiliary_prepared_endpoint m n hm hn hbound s hs core A B
  have hF : RankAuxiliaryPreparedEndpointHypotheses m n s A.val B.val F.val :=
    ⟨A.property.1, B.property.1, wide _ A.property.2, wide _ B.property.2,
      F.property.1, F.property.2, p, q, X, C, L, Q, R, U, V, hprepared, hpath⟩
  obtain ⟨E, hE⟩ := exists_rank_auxiliary_wide_prepared_endpoint
    m n hm hn hbound s hs core A' B.val hD.left B.property.1 hD.left_bounded (wide _ B.property.2)
  have hFE := rank_auxiliary_endpoint_left_comparison_of_equivalent_inputs m n hm hn hbound s hs
      core
    (rank_auxiliary_endpoints_equivalent_of_left_input_step m n hm hn hbound s hs triangles hprev)
    A.val A' B.val F.val E hA hF hE
  have hED := rank_auxiliary_endpoint_right_comparison_of_equivalent_inputs m n hm hn hbound s hs
      core
    (rank_auxiliary_endpoints_equivalent_of_right_input_step m n hm hn hbound s hs triangles hprev)
    A' B.val B' E D.val hB hE hD
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) core _ (aux46_le_77 n)
  exact (hmul.prepared_product A B F p q X C L Q R U V hprepared hpath).trans
    ((rankAuxiliaryClassOf_eq_iff n s heq F D).mpr (hFE.trans hED))

end BurnsideX.Proof
