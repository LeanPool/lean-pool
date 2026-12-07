/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.FloorPow

/-! Generic Borel--Cantelli and interpolation adapters for finite occupation estimates. -/
@[expose] public section
namespace Agafonov
open MeasureTheory Filter
open scoped ENNReal
open Topology

/-- A summable quadratic tail bound proves almost-sure convergence without independence. -/
theorem ae_tendsto_of_quadratic_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (l C : ℝ)
    (hbound : ∀ n ε, 0 < ε →
      μ {ω | ε ≤ |f n ω - l|} ≤ ENNReal.ofReal (C / ((n : ℝ) + 1) ^ 2 / ε ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 l) := by
  have htail (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f n ω - l| < ε := by
    have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    have hs : Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2 / ε ^ 2) := by
      apply (hp.mul_left (C / ε ^ 2)).congr
      intro n
      ring
    have hsum : (∑' n, μ {ω | ε ≤ |f n ω - l|}) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum (fun n => hbound n ε hε))
    simpa only [Set.mem_ofPred_eq, not_le] using ae_eventually_notMem hsum
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hpos : ∀ k, 0 < e k := by intro k; dsimp [e]; positivity
  filter_upwards [ae_all_iff.mpr (fun k => htail (e k) (hpos k))] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hω k] with n hn
  simpa only [Real.dist_eq] using hn.trans hk

/-- A monotone count is determined asymptotically by its values at square times. -/
theorem tendsto_div_of_square_subsequence (u : ℕ → ℝ) (l : ℝ) (hmono : Monotone u)
    (hlim : Tendsto (fun n : ℕ => u ((n + 1) ^ 2) / ((n + 1) ^ 2 : ℕ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l) := by
  apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div u l hmono
  intro a ha
  refine ⟨fun n => (n + 1) ^ 2, ?_, ?_, hlim⟩
  · have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        (1 : ℝ)) atTop (𝓝 1)).add hzero).pow 2
    filter_upwards [hratio.eventually (gt_mem_nhds ha)] with n hn
    have hnpos : (0 : ℝ) < n + 1 := by positivity
    have heq : (1 + 1 / ((n : ℝ) + 1)) ^ 2 =
        ((n : ℝ) + 2) ^ 2 / ((n : ℝ) + 1) ^ 2 := by field_simp; ring
    rw [heq] at hn
    have hh := (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    push_cast
    nlinarith
  · apply (show StrictMono (fun n : ℕ => (n + 1) ^ 2) from ?_).tendsto_atTop
    intro i j hij
    nlinarith

end Agafonov
