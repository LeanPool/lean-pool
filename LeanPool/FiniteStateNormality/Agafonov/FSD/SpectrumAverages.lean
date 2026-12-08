/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumStages
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Prefix averages from length-lexicographic stage estimates

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
A uniform error bound for partial stages suffices for prefix convergence
when the stage lengths are the successive powers of two.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

private theorem cutoff_in_stage (n : ℕ) :
    ∃ m t : ℕ, n = spectrumStageStart m + t ∧ t < 2 ^ m := by
  let m := Nat.log 2 (n + 1)
  have hlo : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have hpos : 0 < (2 : ℕ) ^ m := by positivity
  rw [pow_succ] at hhi
  refine ⟨m, n + 1 - 2 ^ m, ?_, by omega⟩
  unfold spectrumStageStart
  omega

private theorem spectrumStageStart_mono : Monotone spectrumStageStart := by
  intro i j hij
  unfold spectrumStageStart
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hij) _

private theorem average_stage_bound (f : ℕ → ℝ) (δ : ℝ) (M : ℕ)
    (hδ : 0 ≤ δ)
    (h : ∀ m ≥ M, ∀ t ≤ 2 ^ m,
      |∑ i ∈ Finset.range t, f (spectrumStageStart m + i)| ≤ δ * (2 : ℝ) ^ m) :
    ∀ m, M ≤ m → |∑ i ∈ Finset.range (spectrumStageStart m), f i| ≤
      |∑ i ∈ Finset.range (spectrumStageStart M), f i| + δ * spectrumStageStart m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (mul_nonneg hδ (Nat.cast_nonneg _))
  | succ m hm ih =>
      have hs := h m hm (2 ^ m) le_rfl
      rw [spectrumStageStart_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      calc
        |(∑ i ∈ Finset.range (spectrumStageStart m), f i) +
            (∑ i ∈ Finset.range (2 ^ m), f (spectrumStageStart m + i))| ≤
          |∑ i ∈ Finset.range (spectrumStageStart m), f i| +
            |∑ i ∈ Finset.range (2 ^ m), f (spectrumStageStart m + i)| := abs_add_le _ _
        _ ≤ _ := by linarith only [ih, hs]

/-- If the error over every partial stage is small relative to its full
length, the errors over the entire prefix average to zero. -/
theorem tendsto_spectrum_stage_averages (f : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ 2 ^ m,
      |∑ i ∈ Finset.range t, f (spectrumStageStart m + i)| ≤ δ * (2 : ℝ) ^ m) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := h δ hδ
  let K := |∑ i ∈ Finset.range (spectrumStageStart M), f i|
  have hK : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hK (ε / 2) (by positivity)
  refine ⟨max (max N 1) (spectrumStageStart M), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn)
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnM : spectrumStageStart M ≤ n := (le_max_right _ _).trans hn
  obtain ⟨m, t, he, ht⟩ := cutoff_in_stage n
  have hm : M ≤ m := by
    by_contra! hlt
    have hh := spectrumStageStart_mono (Nat.succ_le_of_lt hlt)
    rw [spectrumStageStart_succ] at hh
    omega
  have hpow : (2 : ℝ) ^ m ≤ (n : ℝ) + 1 := by
    have h : 2 ^ m ≤ n + 1 := by
      unfold spectrumStageStart at he
      have hp : 0 < (2 : ℕ) ^ m := by positivity
      omega
    exact_mod_cast h
  have hs : (spectrumStageStart m : ℝ) ≤ n := by
    exact_mod_cast (show spectrumStageStart m ≤ n by omega)
  have hb : |∑ i ∈ Finset.range n, f i| ≤ K + δ * (3 * n) := by
    have hpartial := hM m hm t ht.le
    have hprevious := average_stage_bound f δ M hδ.le hM m hm
    change _ ≤ K + _ at hprevious
    have hn₁R : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
    have htotal : (spectrumStageStart m : ℝ) + (2 : ℝ) ^ m ≤ 3 * n := by linarith
    conv_lhs => rw [he, Finset.sum_range_add]
    calc
      |(∑ i ∈ Finset.range (spectrumStageStart m), f i) +
          (∑ i ∈ Finset.range t, f (spectrumStageStart m + i))| ≤
        |∑ i ∈ Finset.range (spectrumStageStart m), f i| +
          |∑ i ∈ Finset.range t, f (spectrumStageStart m + i)| := abs_add_le _ _
      _ ≤ K + δ * (spectrumStageStart m + (2 : ℝ) ^ m) := by linarith only [hprevious, hpartial]
      _ ≤ K + δ * (3 * n) := add_le_add_right (mul_le_mul_of_nonneg_left htotal hδ.le) _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hnR.le)] at hsmall
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
  have hsmall' := (div_lt_iff₀ hnR).mp hsmall
  unfold δ at hb
  linarith only [hb, hsmall']

end Agafonov.FSD
