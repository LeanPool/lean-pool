/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundedInverse
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Input turn measure for the auxiliary seam comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual complement budget gives the 61 periods needed on the input side.
The paths produced by the seam comparison have a separate threshold. -/
theorem IsRankTurnAtLeast.seam_input_of_auxiliary_endpoint_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) B) :
    IsRankTurnAtLeast n r 61 A B := by
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 15 A B).mp hturn
  have hn30 : 30 ≤ n := (show 30 ≤ 491 from Nat.le_add_right 30 461).trans hbound
  have hnpos : 0 < n := (show 0 < 30 from Nat.succ_pos 29).trans_le hn30
  have huBound := hmax.length_le_of_not_hasLargeRankPower n r hnpos hr
    ((n : ℚ) / 2 + 77) A L u R a ha K hu hsmallA
  have hband : (n : ℚ) / 2 + 77 ≤ ((n - 46 : ℕ) : ℚ) :=
    auxiliary_turn_band_bound n hbound
  have hiQ := huBound.trans
    (mul_le_mul_of_nonneg_right hband (Nat.cast_nonneg a.toWord.length))
  have hlo : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by exact_mod_cast hiQ
  obtain ⟨C, M, v, T, b, J, hC, _hforward, _hback, hmaxV, hb, hv,
    hblen, _hinverse, hbudget, _hupper⟩ :=
    exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
      A hA L u R hmax a ha K hu hlo hhi
  have hCB : C = B := hC.trans hB.symm
  cases hCB
  have hvBound := hmaxV.length_le_of_not_hasLargeRankPower n r hnpos hr
    ((n : ℚ) / 2 + 77) B M v T b hb J hv hsmallB
  rw [hblen] at hvBound
  have hbudgetQ : ((n : ℚ) - 30) * a.toWord.length < (u.length : ℚ) + v.length := by
    have hq : ((n - 30 : ℕ) : ℚ) * a.toWord.length < (u.length : ℚ) + v.length := by
      exact_mod_cast hbudget
    simpa only [Nat.cast_sub hn30, Nat.cast_ofNat] using hq
  have hnum : (61 : ℚ) + ((n : ℚ) / 2 + 77) ≤ (n : ℚ) - 30 := by
    rw [add_comm 61]
    simpa only [Nat.cast_ofNat] using
      (auxiliary_half_add_add_le_sub_iff n 77 61 30).mpr
        ((show 336 ≤ 491 from Nat.le_add_right 336 155).trans hbound)
  have hmul := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg (α := ℚ) a.toWord.length)
  rw [add_mul] at hmul
  have htotal := (add_le_add (le_refl ((61 : ℚ) * a.toWord.length)) hvBound).trans hmul
  have huInput := (lt_of_add_lt_add_right (htotal.trans_lt hbudgetQ)).le
  exact (isRankTurnAtLeast_iff n r 61 A B).mpr
    ⟨hA, L, u, R, a, K, hmax, ha, hu, huInput, hB⟩

end BurnsideX.Proof
