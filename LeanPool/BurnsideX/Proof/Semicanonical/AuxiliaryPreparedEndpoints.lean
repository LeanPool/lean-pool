/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparation
public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Actual prepared products and high-refined endpoints before quotient lifting -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The old selected triangle and the already proved preparation supply an
actual wide-band seam history for every pair in the auxiliary carrier. -/
theorem exists_rank_auxiliary_preparation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
    ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
        A.val B.val p₀ q₀ X C L Q R U V := by
  rcases hselected : triangles (s - 1) A.val B.val with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ :=
    exists_semicanonical_product_preparation_of_bounds m n hm hn hbound s hs hprev
      ((n : ℚ) / 2 + 77) (auxiliary_half_add_le (Nat.le_add_right 15 62))
      (auxiliary_half_add_le (Nat.le_add_right 77 12))
      A.val B.val p₀ q₀ X e₁ e₂ e₃ A.property.1 B.property.1
      (fun h => A.property.2 (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))
      (fun h => B.property.2 (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))
          hselected
  exact ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared⟩

/-- Prepare a product in the given band and refine its endpoint into the
auxiliary carrier. The refinement may reach the band `κ + 46 + 31`. -/
theorem exists_rank_auxiliary_prepared_endpoint_with_band (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    (hA : ¬HasLargeRankPower n s κ A.val) (hB : ¬HasLargeRankPower n s κ B.val) :
    ∃ D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
    ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s κ
        A.val B.val p₀ q₀ X C L Q R U V ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D.val := by
  rcases hselected : triangles (s - 1) A.val B.val with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ :=
    exists_semicanonical_product_preparation_of_bounds m n hm hn hbound s hs hprev κ hmin
      (hmax.trans (auxiliary_half_add_le (Nat.le_add_right 77 12)))
      A.val B.val p₀ q₀ X e₁ e₂ e₃ A.property.1 B.property.1 hA hB hselected
  have hRefinementMax : (n : ℚ) / 2 + 77 + 46 ≤ (n : ℚ) - 108 := by
    simpa only [Nat.cast_ofNat] using
      auxiliary_preparation_refinement_le (wide := 77) ((Nat.le_add_right 462 29).trans hbound)
  have hBand : (n : ℚ) / 2 + 15 + 31 ≤ κ + 46 := by
    rw [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 from
          auxiliary_half_add_add n 15 31]
    calc
      _ ≤ (n : ℚ) / 2 + 61 := auxiliary_half_add_le (Nat.le_add_right 46 15)
      _ = ((n : ℚ) / 2 + 15) + 46 := (auxiliary_half_add_add n 15 46).symm
      _ ≤ _ := add_le_add hmin le_rfl
  obtain ⟨D, hD, hsmallD, hpath⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hprev
    ((n : ℚ) / 2 + 15) (κ + 46)
    (auxiliary_half_add_le le_rfl) hBand ((add_le_add hmax le_rfl).trans hRefinementMax)
    C hprepared.canonical hprepared.bounded
  have hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D := by
    simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 from
          auxiliary_half_add_add n 15 31] using hsmallD
  refine ⟨⟨D, hD, hsmall⟩, p₀, q₀, X, C, L, Q, R, U, V, hprepared, ?_⟩
  exact Relation.ReflTransGen.mono
    (r := fun E F => ¬HasLargeRankPower n s (κ + 46 + 31) E ∧
      ¬HasLargeRankPower n s (κ + 46 + 31) F ∧
        IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15) E F)
    (fun _ _ hstep => hstep.2.2) C D hpath

/-- A wide preparation and high descent produce an endpoint for the auxiliary product. -/
theorem exists_rank_auxiliary_prepared_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
    ∃ D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
    ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
      RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
        A.val B.val p₀ q₀ X C L Q R U V ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D.val := by
  exact exists_rank_auxiliary_prepared_endpoint_with_band m n hm hn hbound s hs hprev A B
    ((n : ℚ) / 2 + 77) (auxiliary_half_add_le (Nat.le_add_right 15 62)) le_rfl
    (fun h => A.property.2 (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))
    (fun h => B.property.2 (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))

end BurnsideX.Proof
