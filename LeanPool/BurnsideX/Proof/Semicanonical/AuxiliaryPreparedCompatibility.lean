/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryProductInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryEndpointChainTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliarySingleInputComparison
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Representative and output independence of actual prepared products -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: compare two actual prepared/high-refined products of equivalent
representatives. This is word-level compatibility, before selecting or lifting
any class multiplication. Its proof must combine the one-turn seam comparison,
its iteration, inverse-side comparison and independence of terminal histories.
No current quotient classification, auxiliary Group or multiplication law is
available as a premise. The histories carry no invented intermediate band. -/
theorem rank_auxiliary_prepared_outputs_equivalent_of_representatives (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B A' B' D D' : {X : FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (hA : IsSemicanonicalTurnEquivalent n s A.val A'.val)
    (hB : IsSemicanonicalTurnEquivalent n s B.val B'.val)
    (p₀ q₀ X C L Q R U V p₀' q₀' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A.val B.val p₀ q₀ X C L Q R U V)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A'.val B'.val p₀' q₀' X' C' L' Q' R' U' V')
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D.val)
    (hpath' : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C' D'.val) :
    IsSemicanonicalTurnEquivalent n s D.val D'.val := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have toWide (Y : FreeGroup (Fin m))
      (hY : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y) :
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) Y :=
    fun h => hY (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31)))
  have hD : RankAuxiliaryPreparedEndpointHypotheses m n s A.val B.val D.val := {
    left := A.property.1
    right := B.property.1
    left_bounded := toWide A.val A.property.2
    right_bounded := toWide B.val B.property.2
    canonical := D.property.1
    bounded := D.property.2
    history := ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared, hpath⟩ }
  have hD' : RankAuxiliaryPreparedEndpointHypotheses m n s A'.val B'.val D'.val := {
    left := A'.property.1
    right := B'.property.1
    left_bounded := toWide A'.val A'.property.2
    right_bounded := toWide B'.val B'.property.2
    canonical := D'.property.1
    bounded := D'.property.2
    history := ⟨p₀', q₀', X', C', L', Q', R', U', V', hprepared', hpath'⟩ }
  obtain ⟨E, hE⟩ := exists_rank_auxiliary_wide_prepared_endpoint m n hm hn hbound s hs hcores
    A'.val B.val A'.property.1 B.property.1
    (toWide A'.val A'.property.2) (toWide B.val B.property.2)
  have hDE := rank_auxiliary_endpoint_left_comparison_of_equivalent_inputs
    m n hm hn hbound s hs hcores
    (rank_auxiliary_endpoints_equivalent_of_left_input_step m n hm hn hbound s hs triangles hprev)
    A.val A'.val B.val D.val E hA hD hE
  have hED' := rank_auxiliary_endpoint_right_comparison_of_equivalent_inputs
    m n hm hn hbound s hs hcores
    (rank_auxiliary_endpoints_equivalent_of_right_input_step m n hm hn hbound s hs triangles hprev)
    A'.val B.val B'.val E D'.val hB hE hD'
  exact hDE.trans hED'

end BurnsideX.Proof
