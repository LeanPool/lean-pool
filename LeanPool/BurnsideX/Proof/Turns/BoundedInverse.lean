/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Turns.Reversible

/-! # Reversing measured turns inside the auxiliary semicanonical band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A turn of measure at least fifteen starting in the auxiliary band has
an inverse of measure at least fifteen. The inverse uses the constructed
maximal complement, not an unrelated witness of the unmeasured relation. -/
theorem IsRankTurnAtLeast.inverse_of_auxiliary_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmall : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) A) :
    IsRankTurnAtLeast n r 15 B A := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 15 A B).mp hturn
  have huBound := IsMaximalRankOccurrence.length_le_of_not_hasLargeRankPower n r (by omega) hr
    ((n : ℚ) / 2 + 77) A L u R hmax a ha K hu hsmall
  have hiQ : (u.length : ℚ) ≤ ((n - 46 : ℕ) : ℚ) * a.toWord.length :=
    huBound.trans (mul_le_mul_of_nonneg_right (auxiliary_turn_band_bound n hbound)
        (Nat.cast_nonneg _))
  have hlo : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by exact_mod_cast hiQ
  obtain ⟨C, L₀, w, R₀, b, J, hC, hforward, _, hmaxC, hb, hw, hblen, hinverse, hlower, _⟩ :=
    exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev A hA
      L u R hmax a ha K hu hlo hhi
  have hCB : C = B := hC.trans hB.symm
  rw [hCB] at hforward hmaxC
  have hnlink : (n - 30) * a.toWord.length = (n - 46) * a.toWord.length + 16 * a.toWord.length := by
    rw [← Nat.add_mul, show (n - 46) + 16 = n - 30 by omega]
  have hwlong : 15 * b.toWord.length ≤ w.length := by rw [hblen]; omega
  exact (isRankTurnAtLeast_iff n r 15 B A).mpr
    ⟨hforward.mem_canonicalWords (hprev (r - 1) le_rfl), L₀, w, R₀, b, J, hmaxC, hb, hw,
      by exact_mod_cast hwlong, hinverse⟩

/-- The same inverse construction works for every explicit source bound up
to n−46. This form is needed by nonempty refinement, whose intermediate
band is wider than the auxiliary-class band. -/
theorem IsRankTurnAtLeast.inverse_of_upper_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : κ ≤ ((n - 46 : ℕ) : ℚ))
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmall : ¬HasLargeRankPower n r κ A) : IsRankTurnAtLeast n r 15 B A := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 15 A B).mp hturn
  have huBound := IsMaximalRankOccurrence.length_le_of_not_hasLargeRankPower n r (by omega) hr
    κ A L u R hmax a ha K hu hsmall
  have hiQ : (u.length : ℚ) ≤ ((n - 46 : ℕ) : ℚ) * a.toWord.length :=
    huBound.trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _))
  have hlo : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by exact_mod_cast hiQ
  obtain ⟨C, L₀, w, R₀, b, J, hC, hforward, _, hmaxC, hb, hw, hblen, hinverse, hlower, _⟩ :=
    exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev A hA
      L u R hmax a ha K hu hlo hhi
  have hCB : C = B := hC.trans hB.symm
  rw [hCB] at hforward hmaxC
  have hnlink : (n - 30) * a.toWord.length = (n - 46) * a.toWord.length + 16 * a.toWord.length := by
    rw [← Nat.add_mul, show (n - 46) + 16 = n - 30 by omega]
  have hwlong : 15 * b.toWord.length ≤ w.length := by rw [hblen]; omega
  exact (isRankTurnAtLeast_iff n r 15 B A).mpr
    ⟨hforward.mem_canonicalWords (hprev (r - 1) le_rfl), L₀, w, R₀, b, J, hmaxC, hb, hw,
      by exact_mod_cast hwlong, hinverse⟩

end BurnsideX.Proof
