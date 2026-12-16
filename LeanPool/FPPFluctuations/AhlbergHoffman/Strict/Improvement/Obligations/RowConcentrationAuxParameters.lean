/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowConcentrationAuxEstimate

/-! Choice of parameters for row concentration. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.RowConcentrationAux

lemma choose_parameters (q : ℕ+) (B l d₀ C : ℝ) (hB : 0 ≤ B)
    (hd₀ : 0 < d₀) (hC : 0 < C) (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℝ) (b : ℕ) (δ η : ℝ) (N₀ : ℕ),
      0 < t ∧ 0 < b ∧ (q : ℕ) ∣ b ∧ 2 * l ≤ (b : ℝ) * d₀ ∧
      0 < δ ∧ 0 < η ∧ δ ≤ 1 / (b : ℝ) ∧
      ∀ N : ℕ, N₀ ≤ N → b ≤ N ∧
        (t * N + 2 * B * ((b : ℝ) * δ * N + b + η * N)) +
          (2 * B * b) * (C * (((2 * (N / b) + 1 : ℕ) : ℝ) + 1) *
            Real.sqrt (2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2))) ≤ ε * N := by
  let t := ε / 4
  let r := ε / (32 * (B + 1) * C)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (2 * l / d₀)
    (2 * (c : ℝ) * B ^ 2 / (t ^ 2 * r ^ 2))))
  let b : ℕ := (q : ℕ) * n
  have hnb : n ≤ b := Nat.le_mul_of_pos_left n q.pos
  have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hb : 0 < b := by
    have hbpos : (0 : ℝ) < b := by linarith only [hn1, hnbR]
    exact_mod_cast hbpos
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hgeo : 2 * l ≤ (b : ℝ) * d₀ := by
    have h := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact (div_le_iff₀ hd₀).1 (h.le.trans hnbR)
  have hprob : 2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2) ≤ r ^ 2 := by
    have h := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hh := (div_le_iff₀ (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hr))).1 (h.le.trans hnbR)
    apply (div_le_iff₀ (mul_pos hbR (sq_pos_of_pos ht))).2
    nlinarith only [hh]
  have hsqrt := (Real.sqrt_le_left hr.le).2 hprob
  let δ := min (1 / (b : ℝ)) (ε / (16 * (B + 1) * b))
  let η := ε / (16 * (B + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (b : ℝ) (16 * (B + 1) * b / ε))
  refine ⟨t, b, δ, η, N₀, ht, hb, ⟨n, rfl⟩, hgeo, hδ, hη, min_le_left _ _, ?_⟩
  intro N hN
  have hNreal : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hbN : (b : ℝ) ≤ N := (le_max_left _ _).trans (hN₀.le.trans hNreal)
  have hrem : 16 * (B + 1) * b ≤ ε * N := by
    have h := (le_max_right _ _).trans (hN₀.le.trans hNreal)
    have := (div_le_iff₀ hε).1 h
    linarith only [this]
  refine ⟨by exact_mod_cast hbN, ?_⟩
  have hbud := budget_size b N hb (by exact_mod_cast hbN)
  have hδbound : 16 * (B + 1) * b * δ ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 16 * (B + 1) * (b : ℝ) by positivity)).1 (min_le_right
      (1 / (b : ℝ)) (ε / (16 * (B + 1) * b)))
    dsimp only [δ]
    linarith only [h]
  have hηbound : 16 * (B + 1) * η = ε := by dsimp [η]; field_simp
  have hrbound : 32 * (B + 1) * C * r = ε := by dsimp [r]; field_simp
  have hδcost : 2 * B * (b : ℝ) * δ ≤ ε / 8 := by
    have hh : 0 ≤ (b : ℝ) * δ := mul_nonneg hbR.le hδ.le
    nlinarith only [hδbound, hh]
  have hηcost : 2 * B * η ≤ ε / 8 := by nlinarith only [hηbound, hη.le]
  have hremcost : 2 * B * (b : ℝ) ≤ ε * N / 8 := by nlinarith only [hrem, hbR.le]
  have hmark : (2 * B * b) * (C * (((2 * (N / b) + 1 : ℕ) : ℝ) + 1) *
      Real.sqrt (2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2))) ≤ ε * N / 4 := by
    calc _ ≤ (2 * B * b) * (C * (4 * N / (b : ℝ)) * r) := by
               gcongr
         _ = 8 * B * C * r * N := by field_simp; ring
         _ ≤ ε * N / 4 := by
               have hh : 0 ≤ C * r := mul_nonneg hC.le hr.le
               have hx : 8 * B * C * r ≤ ε / 4 := by nlinarith only [hrbound, hh]
               have := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
               linarith only [this]
  have hdN := mul_le_mul_of_nonneg_right hδcost (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have heN := mul_le_mul_of_nonneg_right hηcost (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  dsimp only [t]
  nlinarith only [hmark, hdN, heN, hremcost, mul_nonneg hε.le (Nat.cast_nonneg N)]

end AhlbergHoffman.Strict.Improvement.RowConcentrationAux
