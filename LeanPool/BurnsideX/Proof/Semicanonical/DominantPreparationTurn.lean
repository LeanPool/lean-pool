/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.DominantSeamUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence

/-! # Preparation targets are forced above the comparison band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Above mu, the dominant occurrence fixes the target of every permitted
preparation step, even when the two steps use different seam cuts. -/
theorem RankProductPreparationStepHypotheses.target_eq_of_large_source
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ μ θ₁ θ₂ : ℚ) (hκ : 32 ≤ κ) (hμ : κ + 62 ≤ μ)
    (hθ₁ : κ + 46 ≤ θ₁) (hθ₂ : κ + 46 ≤ θ₂)
    {H C₁ C₂ P Q S P₁ Q₁ S₁ P₂ Q₂ S₂ T₁ T₂ T₃ : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n s θ₁ H C₁ P Q S P₁ Q₁ S₁)
    (h' : RankProductPreparationStepHypotheses m n s θ₂ H C₂ T₁ T₂ T₃ P₂ Q₂ S₂)
    (hP : ¬HasLargeRankPower n s κ P) (hS : ¬HasLargeRankPower n s κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord)
    (hlarge : HasLargeRankPower n s μ H) : C₁ = C₂ := by
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound s hs hprev μ (by linarith) H
  obtain ⟨L₁, u₁, R₁, _x₁, _y₁, a₁, K₁, hmax₁, ha₁, hu₁, hmeasure₁, hC₁, _⟩ := h.witness
  obtain ⟨L₂, u₂, R₂, _x₂, _y₂, a₂, K₂, hmax₂, ha₂, hu₂, hmeasure₂, hC₂, _⟩ := h'.witness
  have hdominant : (κ + (46 : ℕ) + 16) * a.toWord.length ≤ (u.length : ℚ) := by
    have hle := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℚ) a.toWord.length)
    norm_num only [Nat.cast_ofNat] at *
    linarith only [hle, hmeasure]
  have hsmall₁ : (κ + (46 : ℕ)) * a₁.toWord.length < (u₁.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg _)).trans_lt hmeasure₁
  have hsmall₂ : (κ + (46 : ℕ)) * a₂.toWord.length < (u₂.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hθ₂ (Nat.cast_nonneg _)).trans_lt hmeasure₂
  have hcuts₁ := hmax.eq_of_dominant_free_middle m n hm hn hbound s hs hprev κ hκ 46
    H P S Q.toWord h.source hP hS hQ L u R L₁ u₁ R₁ hmax₁ a a₁ ha ha₁ K K₁ hu hu₁ hdominant hsmall₁
  have hcuts₂ := hmax.eq_of_dominant_free_middle m n hm hn hbound s hs hprev κ hκ 46
    H P S Q.toWord h.source hP hS hQ L u R L₂ u₂ R₂ hmax₂ a a₂ ha ha₂ K K₂ hu hu₂ hdominant hsmall₂
  have hlong : 16 * a.toWord.length ≤ u.length := by
    have hle : (16 : ℚ) * a.toWord.length ≤ (u.length : ℚ) :=
      (mul_le_mul_of_nonneg_right (by linarith : 16 ≤ κ + 46 + 16)
        (Nat.cast_nonneg _)).trans hdominant
    exact_mod_cast hle
  have hroot₁ := eq_of_aligned_rank_periods_long n s (by omega) hs a a₁ ha ha₁ u K K₁
    hu (by simpa only [hcuts₁.2.1] using hu₁) hlong
  have hroot₂ := eq_of_aligned_rank_periods_long n s (by omega) hs a a₂ ha ha₂ u K K₂
    hu (by simpa only [hcuts₂.2.1] using hu₂) hlong
  rw [hC₁, hC₂, ← hcuts₁.1, ← hcuts₁.2.1, ← hcuts₁.2.2,
    ← hcuts₂.1, ← hcuts₂.2.1, ← hcuts₂.2.2, ← hroot₁, ← hroot₂]

/-- Compare the forced preparation target with any supplied higher turn. -/
theorem RankProductPreparationStepHypotheses.target_eq_of_large_source_and_high_turn
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ μ θ₁ θ₂ : ℚ) (hκ : 32 ≤ κ) (hμ : κ + 62 ≤ μ)
    (hθ₁ : κ + 46 ≤ θ₁) (hθ₂ : κ + 46 < θ₂)
    {H C₁ C₂ P Q S P₁ Q₁ S₁ : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n s θ₁ H C₁ P Q S P₁ Q₁ S₁)
    (h' : IsRankTurnAtLeast n s θ₂ H C₂)
    (hP : ¬HasLargeRankPower n s κ P) (hS : ¬HasLargeRankPower n s κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord)
    (hlarge : HasLargeRankPower n s μ H) : C₁ = C₂ := by
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound s hs hprev μ (by linarith) H
  obtain ⟨L₁, u₁, R₁, _x₁, _y₁, a₁, K₁, hmax₁, ha₁, hu₁, hmeasure₁, hC₁, _⟩ := h.witness
  obtain ⟨_hcan₂, L₂, u₂, R₂, a₂, K₂, hmax₂, ha₂, hu₂, hmeasure₂, hC₂⟩ :=
    (isRankTurnAtLeast_iff n s θ₂ H C₂).mp h'
  have hdominant : (κ + (46 : ℕ) + 16) * a.toWord.length ≤ (u.length : ℚ) := by
    have hle := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℚ) a.toWord.length)
    norm_num only [Nat.cast_ofNat] at *
    linarith only [hle, hmeasure]
  have hsmall₁ : (κ + (46 : ℕ)) * a₁.toWord.length < (u₁.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg _)).trans_lt hmeasure₁
  have ha₂pos : (0 : ℚ) < a₂.toWord.length := Nat.cast_pos.mpr
    (List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n s (by omega) hs a₂ ha₂).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have hsmall₂ : (κ + (46 : ℕ)) * a₂.toWord.length < (u₂.length : ℚ) :=
    (mul_lt_mul_of_pos_right hθ₂ ha₂pos).trans_le hmeasure₂
  have hcuts₁ := hmax.eq_of_dominant_free_middle m n hm hn hbound s hs hprev κ hκ 46
    H P S Q.toWord h.source hP hS hQ L u R L₁ u₁ R₁ hmax₁ a a₁ ha ha₁ K K₁ hu hu₁ hdominant hsmall₁
  have hcuts₂ := hmax.eq_of_dominant_free_middle m n hm hn hbound s hs hprev κ hκ 46
    H P S Q.toWord h.source hP hS hQ L u R L₂ u₂ R₂ hmax₂ a a₂ ha ha₂ K K₂ hu hu₂ hdominant hsmall₂
  have hlong : 16 * a.toWord.length ≤ u.length := by
    have hle : (16 : ℚ) * a.toWord.length ≤ (u.length : ℚ) :=
      (mul_le_mul_of_nonneg_right (by linarith : 16 ≤ κ + 46 + 16)
        (Nat.cast_nonneg _)).trans hdominant
    exact_mod_cast hle
  have hroot₁ := eq_of_aligned_rank_periods_long n s (by omega) hs a a₁ ha ha₁ u K K₁
    hu (by simpa only [hcuts₁.2.1] using hu₁) hlong
  have hroot₂ := eq_of_aligned_rank_periods_long n s (by omega) hs a a₂ ha ha₂ u K K₂
    hu (by simpa only [hcuts₂.2.1] using hu₂) hlong
  rw [hC₁, hC₂, ← hcuts₁.1, ← hcuts₁.2.1, ← hcuts₁.2.2,
    ← hcuts₂.1, ← hcuts₂.2.1, ← hcuts₂.2.2, ← hroot₁, ← hroot₂]

end BurnsideX.Proof
