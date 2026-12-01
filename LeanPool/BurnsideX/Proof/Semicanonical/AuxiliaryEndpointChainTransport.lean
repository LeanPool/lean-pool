/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryWideEndpoints
public import LeanPool.BurnsideX.Proof.Semicanonical.Equivalence

/-! # Iterate one-input comparisons along the ACTUAL bounded chains

Intermediate representatives have the defining 92 band. A fresh small prepared
endpoint is constructed at every induction step; no narrow carrier membership
or common intermediate bound for the preparation histories is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)

include hm hn hbound hs hprev in
/-- The supplied one-input comparison extends by induction on the defining
bounded chain, using actual wide-input endpoint existence at every vertex. -/
theorem rank_auxiliary_endpoint_left_comparison_of_equivalent_inputs
    (hlocal : ∀ A A' B D E : FreeGroup (Fin m),
      (A = A' ∨ IsRankTurnAtLeast n s 15 A A') →
      RankAuxiliaryPreparedEndpointHypotheses m n s A B D →
      RankAuxiliaryPreparedEndpointHypotheses m n s A' B E →
      IsSemicanonicalTurnEquivalent n s D E)
    (A A' B D E : FreeGroup (Fin m))
    (hequivalent : IsSemicanonicalTurnEquivalent n s A A')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  let Dom := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (s - 1) ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) X
  have lift : ∀ {X Y : FreeGroup (Fin m)},
      Relation.ReflTransGen (fun X Y => Dom X ∧ Dom Y ∧ IsRankTurnAtLeast n s 15 X Y) X Y →
      ∀ {D E : FreeGroup (Fin m)},
      RankAuxiliaryPreparedEndpointHypotheses m n s X B D →
      RankAuxiliaryPreparedEndpointHypotheses m n s Y B E →
      IsSemicanonicalTurnEquivalent n s D E := by
    intro X Y hpath
    induction hpath with
    | refl =>
      intro D E hD hE
      exact hlocal X X B D E (Or.inl rfl) hD hE
    | @tail Y Z _ hstep ih =>
      intro D E hD hE
      have hsmallY : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) Y := hstep.1.2
      obtain ⟨F, hF⟩ := exists_rank_auxiliary_wide_prepared_endpoint
        m n hm hn hbound s hs hprev Y B hstep.1.1 hD.right hsmallY hD.right_bounded
      have hDF := ih hD hF
      have hFE := hlocal Y Z B F E (Or.inr hstep.2.2) hF hE
      exact hDF.trans hFE
  exact lift ((isSemicanonicalTurnEquivalent_iff n s A A').mp hequivalent).2.2 hD hE

include hm hn hbound hs hprev in
/-- The supplied one-input comparison extends by induction on the defining
bounded chain, using actual wide-input endpoint existence at every vertex. -/
theorem rank_auxiliary_endpoint_right_comparison_of_equivalent_inputs
    (hlocal : ∀ A B B' D E : FreeGroup (Fin m),
      (B = B' ∨ IsRankTurnAtLeast n s 15 B B') →
      RankAuxiliaryPreparedEndpointHypotheses m n s A B D →
      RankAuxiliaryPreparedEndpointHypotheses m n s A B' E →
      IsSemicanonicalTurnEquivalent n s D E)
    (A B B' D E : FreeGroup (Fin m))
    (hequivalent : IsSemicanonicalTurnEquivalent n s B B')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A B' E) :
    IsSemicanonicalTurnEquivalent n s D E := by
  let Dom := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (s - 1) ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) X
  have lift : ∀ {X Y : FreeGroup (Fin m)},
      Relation.ReflTransGen (fun X Y => Dom X ∧ Dom Y ∧ IsRankTurnAtLeast n s 15 X Y) X Y →
      ∀ {D E : FreeGroup (Fin m)},
      RankAuxiliaryPreparedEndpointHypotheses m n s A X D →
      RankAuxiliaryPreparedEndpointHypotheses m n s A Y E →
      IsSemicanonicalTurnEquivalent n s D E := by
    intro X Y hpath
    induction hpath with
    | refl =>
      intro D E hD hE
      exact hlocal A X X D E (Or.inl rfl) hD hE
    | @tail Y Z _ hstep ih =>
      intro D E hD hE
      have hsmallY : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) Y := hstep.1.2
      obtain ⟨F, hF⟩ := exists_rank_auxiliary_wide_prepared_endpoint
        m n hm hn hbound s hs hprev A Y hD.left hstep.1.1 hD.left_bounded hsmallY
      have hDF := ih hD hF
      have hFE := hlocal A Y Z F E (Or.inr hstep.2.2) hF hE
      exact hDF.trans hFE
  exact lift ((isSemicanonicalTurnEquivalent_iff n s B B').mp hequivalent).2.2 hD hE

end BurnsideX.Proof
