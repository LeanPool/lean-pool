/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.FactOneLeOfReal
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A dominated sub-subsequence

Every subsequence of a norm-convergent `Lʳ` sequence has a further subsequence that converges
almost everywhere and is dominated, together with its limit, by one nonnegative real `Lʳ`
function; on a finite measure space the majorant can be taken `≥ 1`.

The further subsequence is chosen with `‖Z (σ (τ k)) - z‖ < 2⁻ᵏ`. The majorant is
`‖z‖ + ∑ₖ ‖Z (σ (τ k)) - z‖`, plus the constant `1` on a finite measure space; the series
converges in the real `Lʳ` space, which is complete even when the target space `E` is not, and
its pointwise sum is finite almost everywhere, which also gives the a.e. convergence.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- The pointwise norm of an `Lᵖ` function, as a real `Lᵖ` function with the same norm. -/
theorem D1_exists_norm_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} [Fact (1 ≤ p)] (f : Lp E p μ) :
    ∃ g : Lp ℝ p μ, (∀ᵐ x ∂μ, g x = ‖f x‖) ∧ ‖g‖ₑ = ‖f‖ₑ := by
  have hm := (Lp.memLp f).norm
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hm.coeFn_toLp,
    eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

/-- Every subsequence of a norm-convergent `Lʳ` sequence has a further subsequence converging
a.e., dominated together with its limit by one nonnegative scalar `Lʳ` function, which can be
taken `≥ 1` on a finite measure space. -/
theorem exists_dominated_subsubsequence {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} [Fact (1 ≤ r)]
    (Z : ℕ → Lp E (ENNReal.ofReal r) μ) (z : Lp E (ENNReal.ofReal r) μ)
    (hz : Tendsto Z atTop (𝓝 z)) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (H : Lp ℝ (ENNReal.ofReal r) μ), StrictMono τ ∧
      (∀ᵐ x ∂μ, 0 ≤ H x ∧ ‖z x‖ ≤ H x ∧ (∀ k, ‖Z (σ (τ k)) x‖ ≤ H x) ∧
        Tendsto (fun k => Z (σ (τ k)) x) atTop (𝓝 (z x))) ∧
      (μ Set.univ < ⊤ → ∀ᵐ x ∂μ, 1 ≤ H x) := by
  have hZσ : Tendsto (fun n => ‖Z (σ n) - z‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hz).comp hσ.tendsto_atTop
  obtain ⟨τ, hτ, hτsmall⟩ :=
    extraction_forall_of_eventually (P := fun k n => ‖Z (σ n) - z‖ < ((1 : ℝ) / 2) ^ k)
      fun k => hZσ.eventually (gt_mem_nhds (pow_pos (by norm_num) k))
  choose g hg hgn using fun k => D1_exists_norm_Lp (Z (σ (τ k)) - z)
  obtain ⟨n, hn, -⟩ := D1_exists_norm_Lp z
  have hsum : ∑' k, ‖g k‖ₑ ≠ ⊤ := by
    have hle : ∀ k, ‖g k‖ₑ ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := fun k => by
      rw [hgn, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hτsmall k).le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hS := Lp.hasSum_coeFn_tsum hsum
  have hg' : ∀ᵐ x ∂μ, ∀ k, g k x = ‖Z (σ (τ k)) x - z x‖ := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hg k, Lp.coeFn_sub (Z (σ (τ k))) z] with x hx hsub
    rw [hx, hsub, Pi.sub_apply]
  have hS0 : ∀ᵐ x ∂μ, 0 ≤ (∑' k, g k) x := by
    filter_upwards [hS, hg'] with x hSx hgx
    exact (hgx 0 ▸ norm_nonneg _).trans (le_hasSum hSx 0 fun j _ => hgx j ▸ norm_nonneg _)
  obtain ⟨c, hc0, hc1⟩ : ∃ c : Lp ℝ (ENNReal.ofReal r) μ,
      (∀ᵐ x ∂μ, 0 ≤ c x) ∧ (μ Set.univ < ⊤ → ∀ᵐ x ∂μ, 1 ≤ c x) := by
    by_cases hμ : μ Set.univ < ⊤
    · have : IsFiniteMeasure μ := ⟨hμ⟩
      have hm := memLp_const (μ := μ) (p := ENNReal.ofReal r) (1 : ℝ)
      refine ⟨hm.toLp _, ?_, fun _ => ?_⟩ <;>
        filter_upwards [hm.coeFn_toLp] with x hx <;> simp only [hx, zero_le_one, le_refl]
    · refine ⟨0, ?_, fun h => absurd h hμ⟩
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal r) μ] with x hx
      rw [hx]
      exact le_rfl
  have hH : ∀ᵐ x ∂μ, (n + (∑' k, g k) + c) x = ‖z x‖ + (∑' k, g k) x + c x := by
    filter_upwards [Lp.coeFn_add (n + ∑' k, g k) c, Lp.coeFn_add n (∑' k, g k), hn]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3]
  refine ⟨τ, n + (∑' k, g k) + c, hτ, ?_, fun hμ => ?_⟩
  · filter_upwards [hH, hS, hg', hS0, hc0] with x hHx hSx hgx hS0x hcx
    rw [hHx]
    have hle : ∀ k, ‖Z (σ (τ k)) x - z x‖ ≤ (∑' k, g k) x := fun k => by
      rw [← hgx k]
      exact le_hasSum hSx k fun j _ => hgx j ▸ norm_nonneg _
    refine ⟨by positivity, by linarith, fun k => ?_, ?_⟩
    · have := norm_sub_norm_le (Z (σ (τ k)) x) (z x)
      linarith [hle k]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have := hSx.summable.tendsto_atTop_zero
      simpa only [hgx] using this
  · filter_upwards [hH, hS0, hc1 hμ] with x hHx hS0x hcx
    rw [hHx]
    linarith [norm_nonneg (z x)]

end PLaplace

end
