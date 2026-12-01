/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLeftInputCommonCompletion
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryEndpointReverse
public import LeanPool.BurnsideX.Proof.Semicanonical.HighChainConfluence
public import LeanPool.BurnsideX.Proof.Turns.AuxiliaryHighTurns

/-! # One-input seam comparisons before iteration on equivalence chains

Inputs have the full 92 band required for intermediate representatives.
Outputs are actual prepared/refined endpoints in the 61 carrier band.
The equality case includes independence of the two terminal histories.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: compare one actual left-input turn with the shrinking seam
histories. Include retained, fully cancelled and crossed occurrences and
independence of terminal choices, before any auxiliary operation is lifted. -/
theorem rank_auxiliary_endpoints_equivalent_of_left_input_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B D E : FreeGroup (Fin m))
    (hsource : A = A' ∨ IsRankTurnAtLeast n s 15 A A')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsourceInput : A = A' ∨ IsRankTurnAtLeast n s 61 A A' := by
    rcases hsource with heq | hturn
    · exact Or.inl heq
    · exact Or.inr (hturn.seam_input_of_auxiliary_endpoint_bounds m n hm hn hbound s
        ((Nat.succ_pos 1).trans_le hs) hcores A A' hD.left_bounded hE.left_bounded)
  obtain ⟨H, _hH, hsmallH, hDH, hEH⟩ :=
    exists_rank_auxiliary_left_input_small_common_completion m n hm hn hbound s hs
      triangles hprev A A' B D E hsourceInput hD hE
  have hSmallH : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H :=
    fun hlarge => hsmallH (hlarge.mono_threshold
      (add_le_add (natural_half_le_rational_half n) le_rfl))
  exact semicanonical_equivalent_of_small_endpoints_with_common_high_target
    m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores
    D E H hD.canonical hE.canonical hD.bounded hE.bounded hSmallH hDH hEH

/-- Higher: the corresponding right-input comparison. Its proof must
transport the same actual seam data under inversion, or prove the mirrored
cuts directly. A pointwise unrelated inverse witness is insufficient. -/
theorem rank_auxiliary_endpoints_equivalent_of_right_input_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B B' D E : FreeGroup (Fin m))
    (hsource : B = B' ∨ IsRankTurnAtLeast n s 15 B B')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A B' E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hsourceInput : B = B' ∨ IsRankTurnAtLeast n s 61 B B' := by
    rcases hsource with heq | hturn
    · exact Or.inl heq
    · exact Or.inr (hturn.seam_input_of_auxiliary_endpoint_bounds m n hm hn hbound s
        ((Nat.succ_pos 1).trans_le hs) hcores B B' hD.right_bounded hE.right_bounded)
  have hspos : 0 < s := (Nat.succ_pos 1).trans_le hs
  have hsourceInv : B⁻¹ = B'⁻¹ ∨ IsRankTurnAtLeast n s 61 B⁻¹ B'⁻¹ := by
    rcases hsourceInput with heq | hturn
    · exact Or.inl (congrArg Inv.inv heq)
    · exact Or.inr (hturn.inv m n hm hn hbound s hspos hcores)
  obtain ⟨H, _hH, hsmallH, hDinvH, hEinvH⟩ :=
    exists_rank_auxiliary_left_input_small_common_completion m n hm hn hbound s hs
      triangles hprev B⁻¹ B'⁻¹ A⁻¹ D⁻¹ E⁻¹ hsourceInv
      (hD.reverse m n hm hn hbound s hs hcores)
      (hE.reverse m n hm hn hbound s hs hcores)
  have hSmallH : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H :=
    fun hlarge => hsmallH (hlarge.mono_threshold
      (add_le_add (natural_half_le_rational_half n) le_rfl))
  have hSmallInvH : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H⁻¹ := by
    intro hlarge
    exact hSmallH (by simpa only [inv_inv] using
      hlarge.inv_of_core n s ((Nat.succ_pos 490).trans_le hbound) hspos hcores)
  have hDH : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) D H⁻¹ := by
    simpa only [inv_inv] using
      rank_measured_turn_chain_inv m n hm hn hbound s hspos hcores hDinvH
  have hEH : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) E H⁻¹ := by
    simpa only [inv_inv] using
      rank_measured_turn_chain_inv m n hm hn hbound s hspos hcores hEinvH
  exact semicanonical_equivalent_of_small_endpoints_with_common_high_target
    m n hm hn hbound s hspos hcores D E H⁻¹ hD.canonical hE.canonical
    hD.bounded hE.bounded hSmallInvH hDH hEH

end BurnsideX.Proof
