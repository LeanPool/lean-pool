/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPreparedEndpoints
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPreparedCompatibility
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationFixed
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Simultaneous descent of the actual auxiliary seam product to classes -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: actual prepared/high-refined products give a well-defined
operation on bounded-turn classes, for all representative choices at once.
Prove the source's one-turn/seam comparison, its iteration, output-choice
compatibility and inverse-side comparison before quotient lifting. Neither
the new-rank quotient classification nor an auxiliary Group is available. -/
theorem exists_rank_auxiliary_mul_realization_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles) :
    ∃ mul : RankAuxiliaryClass m n s → RankAuxiliaryClass m n s →
      RankAuxiliaryClass m n s, RankAuxiliaryMulRealizationHypotheses m n s mul := by
  classical
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 46) (auxiliary_half_add_le
        (Nat.le_add_right 46 31))
  have hex := fun A B => exists_rank_auxiliary_prepared_endpoint
    m n hm hn hbound s hs hcores A B
  choose endpoint p₀ q₀ X C L Q R U V hprepared hpath using hex
  let representative := Function.surjInv (rankAuxiliaryClassOf_surjective (m := m) n s)
  let mul := fun a b : RankAuxiliaryClass m n s =>
    rankAuxiliaryClassOf n s (endpoint (representative a) (representative b))
  have hreal : ∀ A B D : {Y : FreeGroup (Fin m) //
        Y ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) Y},
      ∀ p q Z H P M S E F : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
        A.val B.val p q Z H P M S E F →
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) H D.val →
      mul (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B) =
        rankAuxiliaryClassOf n s D := by
    intro A B D p q Z H P M S E F hprepare htrace
    let A' := representative (rankAuxiliaryClassOf n s A)
    let B' := representative (rankAuxiliaryClassOf n s B)
    have hA : IsSemicanonicalTurnEquivalent n s A'.val A.val :=
      (rankAuxiliaryClassOf_eq_iff n s heq A' A).mp
        (Function.surjInv_eq (rankAuxiliaryClassOf_surjective n s) _)
    have hB : IsSemicanonicalTurnEquivalent n s B'.val B.val :=
      (rankAuxiliaryClassOf_eq_iff n s heq B' B).mp
        (Function.surjInv_eq (rankAuxiliaryClassOf_surjective n s) _)
    apply (rankAuxiliaryClassOf_eq_iff n s heq (endpoint A' B') D).mpr
    exact rank_auxiliary_prepared_outputs_equivalent_of_representatives
      m n hm hn hbound s hs triangles hprev A' B' A B (endpoint A' B') D hA hB
      (p₀ A' B') (q₀ A' B') (X A' B') (C A' B') (L A' B') (Q A' B')
      (R A' B') (U A' B') (V A' B') p q Z H P M S E F
      (hprepared A' B') hprepare (hpath A' B') htrace
  refine ⟨mul, ⟨hreal, ?_⟩⟩
  intro A B D hD
  obtain ⟨p, q, Z, H, P, M, S, E, F, hprepare⟩ :=
    exists_rank_auxiliary_preparation m n hm hn hbound s hs hcores A B
  have hfixed : H = D.val := by
    have hnorm := hprepare.eq_normalized_product_of_bound ((Nat.succ_pos 490).trans_le hbound)
      (by rw [show (n : ℚ) / 2 + 77 + 46 = (n : ℚ) / 2 + 123 from
          auxiliary_half_add_add n 77 46]
          exact auxiliary_half_add_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 76)))
      (by rw [← hD]; exact D.property.2)
    exact hnorm.trans hD.symm
  apply hreal A B D p q Z H P M S E F hprepare
  rw [hfixed]

end BurnsideX.Proof
