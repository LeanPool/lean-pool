/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedTurn

/-! # A continuing preparation turn must lie above n minus forty-six -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The interior bounded-turn theorem rules out continued preparation after
a mark of length at most (n-46) periods. The original input bounds control
the actual left and right contexts of this SAME positioned mark. -/
theorem rank_product_preparation_continuing_turn_measure (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (C' : FreeGroup (Fin m))
    (hC' : C' = rankCanonicalForm n (s - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hlarge : HasLargeRankPower n s (κ + 46) C') :
    ((n : ℚ) - 46) * a.toWord.length < (u.length : ℚ) := by
  have hL : L <+: A.toWord :=
    ⟨x ++ U.toWord ++ X.toWord, by
      simpa only [hP, List.append_assoc] using hstate.left.symm⟩
  have hR : R <:+ B.toWord :=
    ⟨X⁻¹.toWord ++ V.toWord ++ y, by
      simpa only [hS, List.append_assoc] using hstate.right.symm⟩
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hmark.reduced_parts.1.reduce_eq]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, hmark.reduced_parts.2.2.reduce_eq]
  have hboundedL : ¬HasLargeRankPower n s κ (FreeGroup.mk L) :=
    not_hasLargeRankPower_of_infix hsmallA (by rw [hLword]; exact hL.isInfix)
  have hboundedR : ¬HasLargeRankPower n s κ (FreeGroup.mk R) :=
    not_hasLargeRankPower_of_infix hsmallB (by rw [hRword]; exact hR.isInfix)
  apply lt_of_not_ge
  intro hbad
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_mul, Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
    exact hbad
  have hlo : κ * (a.toWord.length : ℚ) ≤ u.length :=
    (mul_le_mul_of_nonneg_right (by linarith : κ ≤ κ + 46)
      (Nat.cast_nonneg _)).trans hmeasure.le
  obtain ⟨D, _, _, _, _, _, _, hD, hsmallD, _⟩ :=
    exists_bounded_long_rank_turn m n hm hn hbound s hs hprev κ κ hmin le_rfl
      C a hstate.canonical ha L u R K hmark hu hboundedL hboundedR hlo hhi
  have hDC' : D = C' := hD.trans hC'.symm
  rw [hDC'] at hsmallD
  exact hsmallD (hlarge.mono_threshold (by linarith))

end BurnsideX.Proof
