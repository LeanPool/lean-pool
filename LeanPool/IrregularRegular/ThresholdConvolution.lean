/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.ConvolutionBoundary
import Mathlib.Tactic

/-! Uniform double-binomial point masses in the threshold geometry. -/

public section
open Real
namespace IrregularRegular

private theorem bounded_threshold_convolution (δ B K : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ s n m k : ℕ, 1 ≤ s → n + m ≤ s → s ≤ 2 * (n + m) → k ≤ n + m →
      ∀ p y : ℝ, δ / (s : ℝ) ≤ p → p ≤ y → δ / (s : ℝ) ≤ 1 - y →
      |(k : ℝ) - (n : ℝ) * p - (m : ℝ) * y| ≤ K →
      binVariance n p ≤ B → binVariance m y ≤ B →
      (16 ≤ (s : ℝ) → 1 / 4 ≤ y) → (16 ≤ (s : ℝ) → 7 / 8 ≤ y → 1 / 2 ≤ p) →
      c ≤ convolutionMass n m k p y := by
  obtain ⟨L, c, hc, hloc⟩ := convolutionMass_ge_bounded_mean (δ / 4) (8 * B) (1 / 8) K
    (by positivity) (by norm_num)
  obtain ⟨T, hT⟩ := exists_nat_ge (32 * B)
  let S := 16 + 8 * L + 4 * T
  let η := δ / (S : ℝ)
  have hη : 0 < η := by dsimp [η, S]; positivity
  refine ⟨min c (η ^ S * η ^ S), lt_min hc (by positivity), ?_⟩
  intro s n m k hs hnm hns hk p y hp hpy hy he hnB hmB hy4 hp2
  have hs0 : (0 : ℝ) < s := by positivity
  have hp0 : 0 < p := (div_pos hδ hs0).trans_le hp
  have hy0 : 0 < y := hp0.trans_le hpy
  have hy1 : y < 1 := by have h := (div_pos hδ hs0).trans_le hy; linarith only [h]
  have hp1 := hpy.trans_lt hy1
  by_cases hsmall : s ≤ S
  · apply (min_le_right _ _).trans
    have hδS : η ≤ δ / (s : ℝ) := div_le_div_of_nonneg_left hδ.le hs0 (by exact_mod_cast hsmall)
    exact convolutionMass_ge_small hk (hnm.trans hsmall) hη (hδS.trans hp)
      (by linarith only [hδS, hy, hpy]) (by linarith only [hδS, hp, hpy]) (hδS.trans hy)
  apply (min_le_left _ _).trans
  have hbig : S < s := lt_of_not_ge hsmall
  have hs16 : (16 : ℝ) ≤ s := by exact_mod_cast (show 16 ≤ s by dsimp [S] at hbig; omega)
  have hsNM : (s : ℝ) ≤ 2 * ((n : ℝ) + m) := by exact_mod_cast hns
  have hlarge (j : ℕ) (hj : (s : ℝ) ≤ 4 * (j : ℝ)) {q : ℝ} (hq : δ / (s : ℝ) ≤ q) :
      δ / 4 ≤ (j : ℝ) * q ∧ 2 * L ≤ j := by
    have hm := (div_le_iff₀ hs0).1 hq
    have hh := mul_le_mul_of_nonneg_right hj ((div_pos hδ hs0).le.trans hq)
    have hj' : s ≤ 4 * j := by exact_mod_cast hj
    exact ⟨by nlinarith only [hm, hh], by dsimp [S] at hbig; omega⟩
  by_cases hy7 : 7 / 8 ≤ y
  · have hpHalf := hp2 hs16 hy7
    have hnp : (n : ℝ) * (1 - p) ≤ 8 * B := by
      have hh := mul_le_mul_of_nonneg_right hpHalf (show 0 ≤ (n : ℝ) * (1 - p) by positivity)
      change (n : ℝ) * (p * (1 - p)) ≤ B at hnB
      nlinarith only [hh, hnB, hB]
    have hmy : (m : ℝ) * (1 - y) ≤ 8 * B := by
      have hh := mul_le_mul_of_nonneg_right hy7 (show 0 ≤ (m : ℝ) * (1 - y) by positivity)
      change (m : ℝ) * (y * (1 - y)) ≤ B at hmB
      nlinarith only [hh, hmB, hB]
    have hm' : δ / (s : ℝ) ≤ 1 - p := by linarith only [hy, hpy]
    have hlong : (δ / 4 ≤ (n : ℝ) * (1 - p) ∧ 2 * L ≤ n) ∨
        (δ / 4 ≤ (m : ℝ) * (1 - y) ∧ 2 * L ≤ m) := by
      rcases le_total n m with h | h
      · right
        apply hlarge m _ hy
        have h' : (n : ℝ) ≤ m := by exact_mod_cast h
        linarith only [hsNM, h']
      · left
        apply hlarge n _ hm'
        have h' : (m : ℝ) ≤ n := by exact_mod_cast h
        linarith only [hsNM, h']
    rw [← convolutionMass_symm hk]
    apply hloc n m (n + m - k) (1 - p) (1 - y) (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hy1.le)
      (by linarith only [hpHalf]) (by linarith only [hy7]) hnp hmy hlong
    rw [Nat.cast_sub hk, Nat.cast_add]
    linarith only [(abs_le.mp he).1]
  · have hηP : 1 / 8 ≤ 1 - p := by linarith only [hpy, not_le.mp hy7]
    have hηY : 1 / 8 ≤ 1 - y := by linarith only [not_le.mp hy7]
    have hnp : (n : ℝ) * p ≤ 8 * B := by
      have hh := mul_le_mul_of_nonneg_right hηP (show 0 ≤ (n : ℝ) * p by positivity)
      change (n : ℝ) * (p * (1 - p)) ≤ B at hnB
      nlinarith only [hh, hnB]
    have hmy : (m : ℝ) * y ≤ 8 * B := by
      have hh := mul_le_mul_of_nonneg_right hηY (show 0 ≤ (m : ℝ) * y by positivity)
      change (m : ℝ) * (y * (1 - y)) ≤ B at hmB
      nlinarith only [hh, hmB]
    have hmT : m ≤ T := by
      have hh := mul_le_mul_of_nonneg_left (hy4 hs16) (Nat.cast_nonneg (α := ℝ) m)
      exact_mod_cast (show (m : ℝ) ≤ T by linarith only [hh, hmy, hT])
    have hlong := hlarge n (by exact_mod_cast (show s ≤ 4 * n by dsimp [S] at hbig; omega)) hp
    exact hloc n m k p y hp0.le hy0.le hηP hηY hnp hmy (Or.inl hlong) (by linarith only [(abs_le.mp
      he).2])

/-- A uniform point bound with the two trial counts and probabilities of the
threshold problem, stated using their already normalized mean error. -/
theorem threshold_convolution_normalized (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ s n m k : ℕ, 1 ≤ s → n + m ≤ s → s ≤ 2 * (n + m) → k ≤ n + m →
      ∀ p y : ℝ, δ / (s : ℝ) ≤ p → p ≤ y → δ / (s : ℝ) ≤ 1 - y →
      |(k : ℝ) - (n : ℝ) * p - (m : ℝ) * y| ≤ K →
      (16 ≤ (s : ℝ) → 1 / 4 ≤ y) → (16 ≤ (s : ℝ) → 7 / 8 ≤ y → 1 / 2 ≤ p) →
      c / sqrt ((s + 1 : ℕ) : ℝ) ≤ convolutionMass n m k p y := by
  let B := 2 * K + 32
  obtain ⟨c₁, hc₁, hLarge⟩ := convolutionMass_ge_of_large_variance K hK
  obtain ⟨c₂, hc₂, hSmall⟩ := bounded_threshold_convolution δ B K hδ (by dsimp [B]; positivity)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro s n m k hs hnm hns hk p y hp hpy hy he hy4 hp2
  have hs0 : (0 : ℝ) < s := by positivity
  have hp0 := (div_pos hδ hs0).trans_le hp
  have hy0 := hp0.trans_le hpy
  have hy1 : y < 1 := by have h := (div_pos hδ hs0).trans_le hy; linarith only [h]
  have hp1 := hpy.trans_lt hy1
  have hcmin := (lt_min hc₁ hc₂).le
  have hden (l : ℕ) (hl : l ≤ s) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      sqrt (binVariance l r + 1) ≤ sqrt ((s + 1 : ℕ) : ℝ) := by
    apply sqrt_le_sqrt
    have h := (binVariance_le_means l r).1
    have hh := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) l)
    have hL : (l : ℝ) ≤ s := by exact_mod_cast hl
    push_cast
    linarith only [h, hh, hL]
  by_cases hb : B ≤ max (binVariance n p) (binVariance m y)
  · rcases le_total (binVariance m y) (binVariance n p) with h | h
    · rw [max_eq_left h] at hb
      refine (div_le_div_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans ?_
      have hpos : 0 < sqrt (binVariance n p + 1) :=
        sqrt_pos.2 (by linarith only [binVariance_nonneg n hp0.le hp1.le])
      exact (div_le_div_of_nonneg_left hc₁.le hpos
        (hden n (by omega) p hp0.le hp1.le)).trans (hLarge n m k p y hp0 hp1 hy0.le hy1.le h hb he)
    · rw [max_eq_right h] at hb
      rw [convolutionMass_comm]
      have he' : |(k : ℝ) - (m : ℝ) * y - (n : ℝ) * p| ≤ K := by
        convert he using 2
        ring
      refine (div_le_div_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans ?_
      have hpos : 0 < sqrt (binVariance m y + 1) :=
        sqrt_pos.2 (by linarith only [binVariance_nonneg m hy0.le hy1.le])
      exact (div_le_div_of_nonneg_left hc₁.le hpos
        (hden m (by omega) y hy0.le hy1.le)).trans (hLarge m n k y p hy0 hy1 hp0.le hp1.le h hb he')
  · have hnB := le_of_lt ((le_max_left (binVariance n p) (binVariance m y)).trans_lt (not_le.mp hb))
    have hmB := le_of_lt ((le_max_right (binVariance n p) (binVariance m y)).trans_lt (not_le.mp
      hb))
    have hsqrt : 1 ≤ sqrt ((s + 1 : ℕ) : ℝ) := by
      rw [← sqrt_one]
      apply sqrt_le_sqrt
      exact_mod_cast (show 1 ≤ s + 1 by omega)
    exact ((div_le_self hcmin hsqrt).trans (min_le_right _ _)).trans
      (hSmall s n m k hs hnm hns hk p y hp hpy hy he hnB hmB hy4 hp2)

end IrregularRegular
