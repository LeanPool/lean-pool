/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Maximal
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives

/-!
# Quasi-everywhere convergent subsequences

If `u j → w` in `W^{1,p}(ℝⁿ)`, then for any quasi continuous representatives `a j` of `u j` and
`f` of `w` some strictly increasing subsequence `a (k j)` converges to `f` quasi everywhere
`exists_subseq_qe_tendsto`.

* Capacity. The empty set has capacity zero, capacity is finitely subadditive
  (`wholeCap_iUnion_le` on `A, B, ∅, ∅, …`), and adding a polar set does not increase it.
* Differences. If `a`, `f` are quasi continuous representatives of `u`, `w`, then `a - f` is one
  of `u - w` (`PR4_rep_sub`): the exceptional open sets are united.
* Chebyshev bound (`capacity_superlevel_le_of_quasiContinuousRep`). With the constant `C` of the
capacitary maximal estimate, every quasi
  continuous representative `f` of `w` has `capacity p {t < |f|} ≤ C t^{-p} ‖w‖^p`: `f` agrees
  quasi everywhere (quasi-everywhere uniqueness) with the precise representative `g` of the
  quasi-continuous representative theorem, and at a point where
  `f x = g x` and the ball means of `|w - g x|` tend to zero, `t < |f x|` forces some ball mean
  of `|w|` above `t` (`lt_avg_abs_of_avg_abs_sub_lt`), so the point lies in the maximal-function
  superlevel set.
* Main proof. Choose `k` strictly increasing with `C 2^{jp} ‖u (k j) - w‖^p < 2^{-j}`
  (`Filter.extraction_forall_of_eventually`). The sets `A j = {2^{-j} < |a (k j) - f|}` have
  capacity `≤ 2^{-j}`. A point where `a (k j) x` does not converge to `f x` lies in every tail
  union `⋃_{i} A (i + m)`, of capacity `≤ 2 · 2^{-m}` (capacity subadditivity,
  `ENNReal.tsum_geometric`), so the
  failure set is polar.
-/

public section

section PR4Helpers

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The difference of two functions quasi continuous on `univ` is quasi continuous on `univ`. -/
theorem PR4_qc_sub {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {a f : (Fin n → ℝ) → ℝ}
    (ha : IsQuasiContinuousOn p univ a) (hf : IsQuasiContinuousOn p univ f) :
    IsQuasiContinuousOn p univ (fun x => a x - f x) := by
  intro ε hε
  obtain ⟨Oa, hOa, hOac, hac⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨Of, hOf, hOfc, hfc⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨Oa ∪ Of, hOa.union hOf, ?_, ?_⟩
  · calc capacity p (Oa ∪ Of) ≤ capacity p Oa + capacity p Of := capacity_union_le hp Oa Of
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hOac hOfc
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · exact (hac.mono (sdiff_subset_sdiff_right subset_union_left)).sub
      (hfc.mono (sdiff_subset_sdiff_right subset_union_right))

theorem PR4_value_sub_ae {p : ℝ} [Fact (1 ≤ p)]
    (u w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    (u - w).value =ᵐ[volume] fun y => u.value y - w.value y := by
  have h := Lp.coeFn_sub u.value w.value
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  exact h

/-- `a - f` is a quasi continuous representative of `u - w`. -/
theorem PR4_rep_sub {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {u w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p} {a f : (Fin n → ℝ) → ℝ}
    (ha : IsQuasiContinuousRep p u a) (hf : IsQuasiContinuousRep p w f) :
    IsQuasiContinuousRep p (u - w) (fun x => a x - f x) := by
  refine ⟨PR4_qc_sub hp ha.1 hf.1, ?_⟩
  filter_upwards [ha.2, hf.2, PR4_value_sub_ae u w] with x h1 h2 h3
  rw [h3, h1, h2]

theorem PR4_mem_ball (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    x ∈ (euclidBall x r : Set (Fin n → ℝ)) := by
  change len (x - x) < r
  simpa [len, dot] using hr

theorem PR4_tail_sum_eq (m : ℕ) :
    ∑' i : ℕ, (2⁻¹ : ENNReal) ^ (i + m) = 2 * (2⁻¹ : ENNReal) ^ m := by
  have h : ∀ i : ℕ, (2⁻¹ : ENNReal) ^ (i + m) = 2⁻¹ ^ m * 2⁻¹ ^ i := fun i => by
    rw [pow_add, mul_comm]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]

end PLaplace.Capacity

end PR4Helpers

section PR4Chebyshev

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

end PLaplace.Capacity

end PR4Chebyshev

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

/-- If `u j → w` in `W^{1,p}(ℝⁿ)`, then for any quasi continuous representatives `a j` of `u j`
and `f` of `w` some strictly increasing subsequence `a (k j)` converges to `f` quasi everywhere. -/
theorem exists_subseq_qe_tendsto {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p}
    {u : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p}
    (hu : Tendsto u atTop (𝓝 w)) {f : (Fin n → ℝ) → ℝ} {a : ℕ → (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousRep p w f) (ha : ∀ j, IsQuasiContinuousRep p (u j) (a j)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      QuasiEverywhereOn p Set.univ (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x))) := by
  obtain ⟨C, -, hcheb⟩ := capacity_superlevel_le_of_quasiContinuousRep hn hp
  have hp0 : 0 < p := by linarith
  -- step 1: a fast subsequence
  have hev : ∀ j : ℕ, ∀ᶠ m in atTop,
      C * ((1 / 2 : ℝ) ^ j) ^ (-p) * ‖u m - w‖ ^ p < (1 / 2 : ℝ) ^ j := by
    intro j
    have h1 : Tendsto (fun m => ‖u m - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hu
    have h2 : Tendsto (fun m => ‖u m - w‖ ^ p) atTop (𝓝 0) := by
      have h3 := ((Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto).comp h1
      rwa [Real.zero_rpow hp0.ne'] at h3
    have h4 := h2.const_mul (C * ((1 / 2 : ℝ) ^ j) ^ (-p))
    rw [mul_zero] at h4
    exact h4.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk, hkj⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨k, hk, ?_⟩
  -- step 2: the bad sets have small capacity
  set A : ℕ → Set (Fin n → ℝ) := fun j => {x | (1 / 2 : ℝ) ^ j < |a (k j) x - f x|} with hAdef
  have hA : ∀ j, capacity p (A j) ≤ (2⁻¹ : ENNReal) ^ j := by
    intro j
    calc capacity p (A j)
        ≤ ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ j) ^ (-p) * ‖u (k j) - w‖ ^ p) :=
          hcheb _ _ (PR4_rep_sub hp (ha (k j)) hf) _ (by positivity)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal (hkj j).le
      _ = (2⁻¹ : ENNReal) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]
  -- step 3: the failure set lies in every tail union
  have htail : ∀ m, {x | x ∈ Set.univ ∧ ¬ Tendsto (fun j => a (k j) x) atTop (𝓝 (f x))} ⊆
      ⋃ i, A (i + m) := by
    intro m x hx
    by_contra hcon
    apply hx.2
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hle : ∀ j, m ≤ j → |a (k j) x - f x| ≤ (1 / 2 : ℝ) ^ j := by
      intro j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact not_lt.1 (hcon i)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [Real.dist_eq]
    exact hle j hj
  -- step 4: Borel–Cantelli
  have hlim : Tendsto (fun m : ℕ => 2 * (2⁻¹ : ENNReal) ^ m) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ENNReal) < 1))
      (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    rwa [mul_zero] at h
  change capacity p _ = 0
  refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) zero_le
  calc capacity p {x | x ∈ Set.univ ∧ ¬ Tendsto (fun j => a (k j) x) atTop (𝓝 (f x))}
      ≤ capacity p (⋃ i, A (i + m)) := wholeCap_mono hp (htail m)
    _ ≤ ∑' i, capacity p (A (i + m)) := wholeCap_iUnion_le hp _
    _ ≤ ∑' i : ℕ, (2⁻¹ : ENNReal) ^ (i + m) := tsum_le_tsum fun i => hA (i + m)
    _ = 2 * (2⁻¹ : ENNReal) ^ m := PR4_tail_sum_eq m

end PLaplace.Capacity

end
