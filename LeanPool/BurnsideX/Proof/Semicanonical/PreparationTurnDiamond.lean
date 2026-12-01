/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.DominantSeamOtherOccurrences
public import LeanPool.BurnsideX.Proof.Turns.MergingFactorDiamond
public import LeanPool.BurnsideX.Proof.Turns.Reversible

/-! # Synchronizing two unbounded preparation sources with one actual input turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two unbounded preparation sources linked by an actual31-period turn
either coincide after one chosen step, or their chosen steps admit the
same measured link at the fourth corner. A cancelled fourth corner has the
very high reverse link. The arbitrary size of a seam turn is allowed. -/
theorem rank_preparation_turn_diamond_of_unbounded_link
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ μ θ₁ θ₂ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    (hμ : κ + 46 + 1 / 2 ≤ μ) (hθ₁ : κ + 46 ≤ θ₁) (hθ₂ : κ + 46 ≤ θ₂)
    {A B A' B' P Q S P' Q' S' U V W U' V' W' : FreeGroup (Fin m)}
    (f : RankProductPreparationStepHypotheses m n r θ₁ A A' P Q S P' Q' S')
    (g : RankProductPreparationStepHypotheses m n r θ₂ B B' U V W U' V' W')
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord)
    (hU : ¬HasLargeRankPower n r κ U) (hW : ¬HasLargeRankPower n r κ W)
    (hV : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: V.toWord)
    (hlargeA : HasLargeRankPower n r μ A) (hlargeB : HasLargeRankPower n r μ B)
    (hlink : IsRankTurnAtLeast n r 31 A B) :
    A' = B ∨ B' = A ∨
      IsRankTurnAtLeast n r 31 A' B' ∨ IsRankTurnAtLeast n r ((n : ℚ) - 61) B' A' := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨hA, L, u, R, a, K, hmaxOwn, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 31 A B).mp hlink
  have hapos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr
    (List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have h31 : 31 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  by_cases hbounded : (u.length : ℚ) ≤ (κ + 15) * a.toWord.length
  · have hhi : u.length ≤ (n - 46) * a.toWord.length := by
      have hboundκ : κ + 15 ≤ ((n - 46 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 46 ≤ n), Nat.cast_ofNat]
        linarith only [hnQ, hmax]
      exact_mod_cast hbounded.trans
        (mul_le_mul_of_nonneg_right hboundκ (Nat.cast_nonneg a.toWord.length))
    by_cases h94 : 94 * a.toWord.length ≤ u.length
    · obtain ⟨M, z, T, _x, _y, b, J, hmaxSeam, hb, hz, hseamMeasure,
          hA', _⟩ := f.witness
      have hseam : (κ + 46) * b.toWord.length < (z.length : ℚ) :=
        (mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg _)).trans_lt hseamMeasure
      have hz47 : 47 * b.toWord.length ≤ z.length := by
        have hle : (47 : ℚ) * b.toWord.length ≤ (z.length : ℚ) :=
          (mul_le_mul_of_nonneg_right (by linarith only [hmin] : (47 : ℚ) ≤ κ + 46)
            (Nat.cast_nonneg _)).trans hseam.le
        exact_mod_cast hle
      have hstartNe : L.length ≠ M.length := by
        intro heq
        have htuple : (L, u, R) = (M, z, T) :=
          maximalRankOccurrence_start_injOn n r A hmaxOwn hmaxSeam heq
        have hbody : u = z := congrArg (fun p => p.2.1) htuple
        have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb u K J
          hu (by simpa only [hbody] using hz) (by omega)
        rw [← hroot, ← hbody] at hseam
        have hmul := mul_pos (by norm_num : (0 : ℚ) < 31) hapos
        nlinarith only [hbounded, hseam, hmul]
      by_cases horder : L.length < M.length
      · obtain ⟨B₀, M₀, z₀, c, I, x, _ht, hB₀, hmaxZ₀, hc, hclen, hz₀,
            hx, hx₀, hxlong, hchange, _hchange', _htrace, _htrace'⟩ :=
          exists_rank_turn_with_right_correspondence m n hm hn hbound r hr hprev
            A a b hA ha hb L u R M z T K J hmaxOwn hmaxSeam hu hz (by omega) hhi hz47 horder
        have hB₀B : B₀ = B := hB₀.trans hB.symm
        rw [hB₀B] at hmaxZ₀
        let C := rankCanonicalForm n (r - 1)
          (FreeGroup.mk M₀ * (c ^ n)⁻¹ * FreeGroup.mk z₀ * FreeGroup.mk T)
        have hchangeQ : (z.length : ℚ) < (z₀.length : ℚ) + 31 * b.toWord.length := by
          exact_mod_cast hchange
        have hCturn : IsRankTurnAtLeast n r (κ + 15) B C := by
          apply (isRankTurnAtLeast_iff n r (κ + 15) B C).mpr
          refine ⟨g.canonical, M₀, z₀, T, c, I, hmaxZ₀, hc, hz₀, ?_, rfl⟩
          rw [hclen]
          nlinarith only [hseam, hchangeQ]
        have hB'C : B' = C :=
          g.target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hr hprev
            κ μ θ₂ (κ + 15) (by linarith only [hmin]) hμ hθ₂ (by linarith)
            hCturn hU hW hV hlargeB
        have hdiamond := merging_factor_diamond_of_retained_right_occurrence
          m n hm hn hbound r hr hprev A B A' C a b c hA L u R M z T M₀ z₀ x K J I
          hmaxOwn hmaxSeam ha hb hc hu hz hz₀ horder h94 (by omega) hB hA'
          hmaxZ₀ hx hx₀ hxlong rfl
        rw [← hB'C] at hdiamond
        exact Or.inr (Or.inr hdiamond)
      · obtain ⟨B₀, z₀, T₀, I, x, _ht, hB₀, hmaxZ₀, hz₀,
            hx, hx₀, hxlong, hchange, _hchange', _htrace, _htrace'⟩ :=
          exists_rank_turn_with_left_correspondence m n hm hn hbound r hr hprev
            A a b hA ha hb L u R M z T K J hmaxOwn hmaxSeam hu hz
              (by omega) hhi hz47 (by omega)
        have hB₀B : B₀ = B := hB₀.trans hB.symm
        rw [hB₀B] at hmaxZ₀
        let C := rankCanonicalForm n (r - 1)
          (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk z₀ * FreeGroup.mk T₀)
        have hchangeQ : (z.length : ℚ) < (z₀.length : ℚ) + 31 * b.toWord.length := by
          exact_mod_cast hchange
        have hCturn : IsRankTurnAtLeast n r (κ + 15) B C := by
          apply (isRankTurnAtLeast_iff n r (κ + 15) B C).mpr
          refine ⟨g.canonical, M, z₀, T₀, b, I, hmaxZ₀, hb, hz₀, ?_, rfl⟩
          nlinarith only [hseam, hchangeQ]
        have hB'C : B' = C :=
          g.target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hr hprev
            κ μ θ₂ (κ + 15) (by linarith only [hmin]) hμ hθ₂ (by linarith)
            hCturn hU hW hV hlargeB
        have hdiamond := merging_factor_diamond_of_retained_left_occurrence
          m n hm hn hbound r hr hprev A B A' C a b b hA L u R M z T T₀ z₀ x K J I
          hmaxOwn hmaxSeam ha hb hb hu hz hz₀ (by omega) h94 (by omega) hB hA'
          hmaxZ₀ hx hx₀ hxlong rfl
        rw [← hB'C] at hdiamond
        exact Or.inr (Or.inr hdiamond)
    · obtain ⟨C, M, v, T, b, J, hC, _hForward, _hBackward, hmaxV, hb, hv,
          hDenom, hInverse, hBudget, _hUpper⟩ :=
        exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
          A hA L u R hmaxOwn a ha K hu (by omega) hhi
      have hCB : C = B := hC.trans hB.symm
      rw [hCB] at hmaxV
      have hBudgetQ : ((n : ℚ) - 30) * a.toWord.length < (u.length : ℚ) + v.length := by
        have hcast : ((n - 30 : ℕ) : ℚ) = (n : ℚ) - 30 := by
          rw [Nat.cast_sub (by omega : 30 ≤ n), Nat.cast_ofNat]
        have hq : ((n - 30 : ℕ) : ℚ) * a.toWord.length < (u.length : ℚ) + v.length := by
          exact_mod_cast hBudget
        simpa only [hcast] using hq
      have hu94 : (u.length : ℚ) < 94 * a.toWord.length := by exact_mod_cast (show u.length < 94 *
          a.toWord.length by omega)
      have hReverse : IsRankTurnAtLeast n r (κ + 15) B A := by
        apply (isRankTurnAtLeast_iff n r (κ + 15) B A).mpr
        refine ⟨g.canonical, M, v, T, b, J, hmaxV, hb, hv, ?_, hInverse⟩
        rw [hDenom]
        have hnum : κ + 15 ≤ (n : ℚ) - 124 := by linarith only [hnQ, hmax]
        have hmul := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)
        nlinarith only [hBudgetQ, hu94, hmul]
      exact Or.inr (Or.inl
        (g.target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hr hprev
          κ μ θ₂ (κ + 15) (by linarith only [hmin]) hμ hθ₂ (by linarith)
          hReverse hU hW hV hlargeB))
  · let θ : ℚ := (u.length : ℚ) / a.toWord.length
    have hθ : κ + 15 ≤ θ := ((lt_div_iff₀ hapos).mpr (by linarith only [hbounded])).le
    have hOwn : IsRankTurnAtLeast n r θ A B := by
      apply (isRankTurnAtLeast_iff n r θ A B).mpr
      refine ⟨hA, L, u, R, a, K, hmaxOwn, ha, hu, ?_, hB⟩
      dsimp only [θ]
      rw [div_mul_cancel₀ _ hapos.ne']
    exact Or.inl
      (f.target_eq_of_large_source_and_turn_above_seam_allowance hm hn hbound hr hprev
        κ μ θ₁ θ (by linarith only [hmin]) hμ hθ₁ hθ hOwn hP hS hQ hlargeA)

end BurnsideX.Proof
