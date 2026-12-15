/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedMaskLocality
public import LeanPool.BurnsideX.Proof.Turns.BoundedSource
public import LeanPool.BurnsideX.ART.Word.OrderedMaskPath
public import Mathlib.Tactic.Linarith

/-! # Directed high turns from any signed mask to a small endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- The two actual signed sides across the same face satisfy the original
complement lower budget, in either orientation of that face. -/
theorem rank_signed_opposite_length_lower (T : Finset (Fin N)) (j : Fin N) :
    (n - 30) * lengths j < (signedOcc T j).2.1.length +
      (signedOcc (if j ∈ T then T.erase j else insert j T) j).2.1.length := by
  classical
  by_cases hj : j ∈ T
  · have h := ((hSigned.side T j).processed hj).1
    have hu := ((hSigned.side (T.erase j) j).unprocessed (Finset.notMem_erase j T)).1
    simp only [ite_eq_left hj, hu]
    omega
  · have h := ((hSigned.side (insert j T) j).processed (Finset.mem_insert_self j T)).1
    have hu := ((hSigned.side T j).unprocessed hj).1
    simp only [Finset.erase_insert hj] at h
    simpa only [ite_eq_right hj, hu] using h

/-- The side at the current interpolation label has already adopted the
target bit after the step. Its length is bounded by the target plus one
other-label face, hence by kappa+31. -/
theorem rank_signed_target_corner_length_le
    (hn : 0 < n) (hr : 0 < r)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (κ : ℚ) (S T M : Finset (Fin N)) (cut : ℕ)
    (hM : ∀ k : Fin N, k ∈ M ↔ if k.val < cut then k ∈ T else k ∈ S)
    (j : Fin N) (hj : j.val < cut)
    (hT : ¬HasLargeRankPower n r κ (words T)) :
    ((signedOcc M j).2.1.length : ℚ) ≤ (κ + 31) * (lengths j : ℚ) := by
  obtain ⟨U, hU, hown, hneighbours⟩ :=
    exists_target_neighbour_corner_of_ordered_mix S T M cut hM j hj
  have hword := rank_signed_side_word_eq_of_matching_local_bits hSigned hE M U j hown
    (fun k hk => hneighbours k ((hE j k).mp hk))
  obtain ⟨J, hperiod⟩ := (hSigned.side T j).fractional
  have hbound : ((signedOcc T j).2.1.length : ℚ) ≤ κ * (lengths j : ℚ) := by
    have h := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side T
        j).maximal).length_le_of_not_hasLargeRankPower
      n r hn hr κ (words T) (signedOcc T j).1 (signedOcc T j).2.1
      (signedOcc T j).2.2 (signedRoots T j) (hSigned.side T j).relator J hperiod hT
    simpa only [(hSigned.side T j).period_length] using h
  rw [hword]
  rcases hU with rfl | ⟨i, hji, rfl⟩
  · have hnonneg : (0 : ℚ) ≤ 31 * (lengths j : ℚ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    rw [add_mul]
    linarith only [hbound, hnonneg]
  · have hchange :
        ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) <
          ((signedOcc T j).2.1.length : ℚ) + 31 * (lengths j : ℚ) := by
      exact_mod_cast (rank_signed_side_toggle_length_bounds hSigned T i j hji).2
    rw [add_mul]
    exact (hchange.trans_le (add_le_add hbound le_rfl)).le

/-- Process labels from left to right. The target bound pays 31 periods
at the changed label, and the opposite-face comparison pays another 30.
The remaining budget is a lower bound for every turn in the directed path.
No bound on the source or intermediate masks is required. -/
theorem rank_signed_masks_high_chain_to_endpoint_of_budget
    (hn : 30 ≤ n) (hr : 0 < r)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (κ θ : ℚ) (hbudget : θ + κ + 61 ≤ (n : ℚ))
    (S T : Finset (Fin N))
    (hT : ¬HasLargeRankPower n r κ (words T)) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r θ) (words S) (words T) := by
  classical
  have hnpos : 0 < n := (Nat.succ_pos 29).trans_le hn
  have hsum : (31 : ℚ) + 30 = 61 := (Nat.cast_add 31 30).symm
  have hcoeff : θ ≤ (n : ℚ) - 30 - (κ + 31) := by
    apply (le_sub_iff_add_le).mpr
    apply (le_sub_iff_add_le).mpr
    rw [← add_assoc θ κ 31, add_assoc (θ + κ) 31 30, hsum]
    exact hbudget
  obtain ⟨mix, hzero, hlast, hmix, hsteps⟩ := exists_ordered_mask_interpolation S T
  have hstep (k : ℕ) (hk : k < N) :
      Relation.ReflTransGen (IsRankTurnAtLeast n r θ)
        (words (mix k)) (words (mix (k + 1))) := by
    rcases hsteps k hk with heq | heq
    · rw [heq]
    · let j : Fin N := ⟨k, hk⟩
      have hside := hSigned.side (mix k) j
      have hdest := rank_signed_target_corner_length_le hSigned hnpos hr hE
        κ S T (mix (k + 1)) (k + 1) (hmix (k + 1)) j
        (Nat.lt_succ_self k) hT
      have hface : ((n : ℚ) - 30) * (lengths j : ℚ) <
          ((signedOcc (mix k) j).2.1.length : ℚ) +
            ((signedOcc (mix (k + 1)) j).2.1.length : ℚ) := by
        have h := rank_signed_opposite_length_lower hSigned (mix k) j
        have hQ := (Nat.cast_lt (α := ℚ)).mpr h
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hn, Nat.cast_ofNat] at hQ
        rw [heq]
        exact hQ
      have hprod := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (lengths j) :
        (0 : ℚ) ≤ lengths j)
      have hsource : ((n : ℚ) - 30 - (κ + 31)) * (lengths j : ℚ) <
          ((signedOcc (mix k) j).2.1.length : ℚ) := by
        rw [sub_mul]
        exact (sub_lt_iff_lt_add).mpr (hface.trans_le (add_le_add le_rfl hdest))
      have hmeasure : θ * ((signedRoots (mix k) j).toWord.length : ℚ) ≤
          ((signedOcc (mix k) j).2.1.length : ℚ) := by
        rw [hside.period_length]
        exact hprod.trans hsource.le
      obtain ⟨J, hperiod⟩ := hside.fractional
      apply Relation.ReflTransGen.single
      apply (isRankTurnAtLeast_iff n r θ _ _).mpr
      refine ⟨hside.canonical, (signedOcc (mix k) j).1, (signedOcc (mix k) j).2.1,
        (signedOcc (mix k) j).2.2, signedRoots (mix k) j, J, hside.maximal,
        hside.relator, hperiod, hmeasure, ?_⟩
      rw [heq]
      exact hside.output
  have hprefix : ∀ k, k ≤ N →
      Relation.ReflTransGen (IsRankTurnAtLeast n r θ) (words (mix 0)) (words (mix k)) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      exact (ih ((Nat.le_succ k).trans hk)).trans (hstep k (Nat.lt_of_succ_le hk))
  simpa only [hzero, hlast] using hprefix N le_rfl

/-- The current auxiliary carrier fits the directed 139-period path budget. -/
theorem rank_signed_masks_high_chain_to_small_endpoint
    (hstrong : 493 ≤ n) (hr : 0 < r)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (S T : Finset (Fin N))
    (hT : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words T)) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (words S) (words T) := by
  have hbound : 491 ≤ n := (Nat.le_add_right 491 2).trans hstrong
  exact rank_signed_masks_high_chain_to_endpoint_of_budget hSigned
    ((Nat.le_add_right 30 461).trans hbound) hr hE ((n : ℚ) / 2 + 46) 139
    (rational_half_directed_endpoint_budget ((Nat.le_succ 492).trans hstrong)) S T hT

/-- A chosen endpoint in the integral short-side band supports the same
139-period directed path from 491. The signed family is supplied directly. -/
theorem rank_signed_masks_high_chain_to_integral_small_endpoint
    (hbound : 491 ≤ n) (hr : 0 < r)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (S T : Finset (Fin N))
    (hT : ¬HasLargeRankPower n r (((n / 2 : ℕ) : ℚ) + 46) (words T)) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (words S) (words T) := by
  exact rank_signed_masks_high_chain_to_endpoint_of_budget hSigned
    ((Nat.le_add_right 30 461).trans hbound) hr hE (((n / 2 : ℕ) : ℚ) + 46) 139
    (natural_half_directed_endpoint_budget hbound) S T hT

end

end BurnsideX.Proof
