/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The absorption lemma for radii

This file proves the absorption lemma for radii (Giusti, *Direct Methods*, Lemma 6.1, with no
additive constant): for `0 ≤ θ < 1` and `γ > 0` there is `c > 0` such that every nonnegative
`Z`, bounded on `[r, R]`, with `Z ρ ≤ θ Z σ + A (σ - ρ)^(-γ)` for `r ≤ ρ < σ ≤ R`, satisfies
`Z r ≤ c A (R - r)^(-γ)`.

The proof picks `λ ∈ (0, 1)` with `θ λ^(-γ) < 1`, iterates the hypothesis along the radii
`t_k = R - λ^k (R - r)`, bounds the geometric sum, and lets `θ^k sup Z → 0`.

## Main statements

* `PLaplace.Positive.U4_exists_ratio`: choice of the ratio `λ`.
* `PLaplace.Positive.U4_rpow_step`: splitting `((1 - λ) λ^k D)^(-γ)`.
* `PLaplace.Positive.le_mul_rpow_of_absorb`: the absorption lemma.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- Helper for `le_mul_rpow_of_absorb`: for `0 ≤ θ < 1` and `γ > 0` there is a ratio
`λ ∈ (0, 1)` with `θ λ^(-γ) < 1`. -/
theorem U4_exists_ratio {θ γ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hγ : 0 < γ) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ θ * l ^ (-γ) < 1 := by
  have hs0 : 0 ≤ θ ^ γ⁻¹ := Real.rpow_nonneg hθ0 _
  have hs1 : θ ^ γ⁻¹ < 1 := Real.rpow_lt_one hθ0 hθ1 (inv_pos.2 hγ)
  have hl : 0 < (1 + θ ^ γ⁻¹) / 2 := by linarith
  refine ⟨(1 + θ ^ γ⁻¹) / 2, hl, by linarith, ?_⟩
  have hlt : θ < ((1 + θ ^ γ⁻¹) / 2) ^ γ :=
    calc θ = (θ ^ γ⁻¹) ^ γ := (Real.rpow_inv_rpow hθ0 hγ.ne').symm
      _ < ((1 + θ ^ γ⁻¹) / 2) ^ γ := Real.rpow_lt_rpow hs0 (by linarith) hγ
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv]
  exact (div_lt_one (Real.rpow_pos_of_pos hl _)).2 hlt

/-- Helper for `le_mul_rpow_of_absorb`: the gap between consecutive radii, raised to `-γ`,
splits as `(1 - λ)^(-γ) (λ^(-γ))^k D^(-γ)`. -/
theorem U4_rpow_step {l D γ : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hD : 0 ≤ D) (k : ℕ) :
    ((1 - l) * l ^ k * D) ^ (-γ) = (1 - l) ^ (-γ) * (l ^ (-γ)) ^ k * D ^ (-γ) := by
  have h1 : 0 ≤ 1 - l := sub_nonneg.2 hl1
  rw [Real.mul_rpow (mul_nonneg h1 (pow_nonneg hl0 k)) hD, Real.mul_rpow h1 (pow_nonneg hl0 k),
    ← Real.rpow_natCast_mul hl0, mul_comm (k : ℝ), Real.rpow_mul_natCast hl0]

/-- Absorption lemma for radii (Giusti, *Direct Methods*, Lemma 6.1,
with no additive constant). For `0 ≤ θ < 1` and `γ > 0` there is `c > 0` such that every
`Z ≥ 0`, bounded on `[r, R]`, with `Z ρ ≤ θ Z σ + A (σ - ρ)^(-γ)` for `r ≤ ρ < σ ≤ R`, satisfies
`Z r ≤ c A (R - r)^(-γ)`. -/
theorem le_mul_rpow_of_absorb {θ γ : ℝ} (hθ : 0 ≤ θ ∧ θ < 1) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Z : ℝ → ℝ) (r R A : ℝ), r < R → 0 ≤ A →
      (∀ t ∈ Set.Icc r R, 0 ≤ Z t) → BddAbove (Z '' Set.Icc r R) →
      (∀ ρ σ : ℝ, r ≤ ρ → ρ < σ → σ ≤ R → Z ρ ≤ θ * Z σ + A * (σ - ρ) ^ (-γ)) →
      Z r ≤ c * A * (R - r) ^ (-γ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨l, hl0, hl1, hq1⟩ := U4_exists_ratio hθ0 hθ1 hγ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = θ * l ^ (-γ) := ⟨_, rfl⟩
  rw [← hq] at hq1
  have hq0 : 0 ≤ q := hq ▸ mul_nonneg hθ0 (Real.rpow_nonneg hl0.le _)
  refine ⟨(1 - l) ^ (-γ) / (1 - q),
    div_pos (Real.rpow_pos_of_pos (sub_pos.2 hl1) _) (sub_pos.2 hq1), ?_⟩
  intro Z r R A hrR hA _ hZb hZ
  obtain ⟨M, hM⟩ := hZb
  have hD0 : 0 < R - r := sub_pos.2 hrR
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A * (1 - l) ^ (-γ) * (R - r) ^ (-γ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (sub_pos.2 hl1).le _))
    (Real.rpow_nonneg hD0.le _)
  -- The radii `t_k = R - λ^k (R - r)` lie in `[r, R]`.
  have ht_mem : ∀ k : ℕ, R - l ^ k * (R - r) ∈ Set.Icc r R := fun k =>
    ⟨by nlinarith [mul_le_of_le_one_left hD0.le (pow_le_one₀ (n := k) hl0.le hl1.le)],
      by nlinarith [mul_nonneg (pow_nonneg hl0.le k) hD0.le]⟩
  -- One step of the hypothesis between consecutive radii.
  have hstep : ∀ k : ℕ, Z (R - l ^ k * (R - r)) ≤
      θ * Z (R - l ^ (k + 1) * (R - r)) + B * (l ^ (-γ)) ^ k := by
    intro k
    have hlt : l ^ (k + 1) * (R - r) < l ^ k * (R - r) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hl0 hl1 k.lt_succ_self) hD0
    have h := hZ _ _ (ht_mem k).1 (by linarith) (ht_mem (k + 1)).2
    have hdiff : R - l ^ (k + 1) * (R - r) - (R - l ^ k * (R - r)) =
        (1 - l) * l ^ k * (R - r) := by ring
    rw [hdiff, U4_rpow_step hl0.le hl1.le hD0.le] at h
    calc Z (R - l ^ k * (R - r))
        ≤ θ * Z (R - l ^ (k + 1) * (R - r)) +
          A * ((1 - l) ^ (-γ) * (l ^ (-γ)) ^ k * (R - r) ^ (-γ)) := h
      _ = θ * Z (R - l ^ (k + 1) * (R - r)) + B * (l ^ (-γ)) ^ k := by rw [hB]; ring
  -- Iterating the step.
  have key : ∀ k : ℕ, Z r ≤ θ ^ k * Z (R - l ^ k * (R - r)) + B * ∑ i ∈ Finset.range k, q ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hθ0 k)
      rw [Finset.sum_range_succ]
      calc Z r ≤ θ ^ k * Z (R - l ^ k * (R - r)) + B * ∑ i ∈ Finset.range k, q ^ i := ih
        _ ≤ θ ^ k * (θ * Z (R - l ^ (k + 1) * (R - r)) + B * (l ^ (-γ)) ^ k) +
            B * ∑ i ∈ Finset.range k, q ^ i := by linarith
        _ = θ ^ (k + 1) * Z (R - l ^ (k + 1) * (R - r)) +
            B * (∑ i ∈ Finset.range k, q ^ i + q ^ k) := by rw [hq, mul_pow]; ring
  -- Bounding the geometric sum and `Z` by its supremum.
  have hbound : ∀ k : ℕ, Z r ≤ θ ^ k * M + B / (1 - q) := by
    intro k
    have hsum : ∑ i ∈ Finset.range k, q ^ i ≤ 1 / (1 - q) := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hq0 hq1
      rwa [← Finset.range_eq_Ico, pow_zero] at h
    have hZM : Z (R - l ^ k * (R - r)) ≤ M := hM ⟨_, ht_mem k, rfl⟩
    calc Z r ≤ θ ^ k * Z (R - l ^ k * (R - r)) + B * ∑ i ∈ Finset.range k, q ^ i := key k
      _ ≤ θ ^ k * M + B * (1 / (1 - q)) :=
        add_le_add (mul_le_mul_of_nonneg_left hZM (pow_nonneg hθ0 k))
          (mul_le_mul_of_nonneg_left hsum hB0)
      _ = θ ^ k * M + B / (1 - q) := by ring
  -- Letting `k → ∞`.
  have hlim : Tendsto (fun k : ℕ => θ ^ k * M + B / (1 - q)) atTop (𝓝 (0 * M + B / (1 - q))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M).add_const _
  calc Z r ≤ 0 * M + B / (1 - q) := ge_of_tendsto' hlim hbound
    _ = (1 - l) ^ (-γ) / (1 - q) * A * (R - r) ^ (-γ) := by rw [hB]; ring

end PLaplace.Positive

end
