/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Allowance
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale comparisons and the common lower allowance along the sequence of frames. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

theorem sc_tight_eventually_scale (μ : PtNorm 1)
    (c : ℕ → ScStripFrame) (N : ℕ → ℕ) {h : ℝ} (hh : 0 < h)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (n₀ : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in atTop, n₀ ≤ (c j).n ∧ (c j).width μ ≤ e * (c j).n ∧
      2 ≤ N j ∧ (N j : ℝ) ≤ (h + 1) * (c j).n := by
  obtain ⟨m, hm⟩ := exists_nat_ge (4 / h)
  filter_upwards [hn.eventually_ge_atTop n₀, hn.eventually_ge_atTop m, hw.eventually_lt_const he,
    hN.eventually_const_lt (half_lt_self hh),
    hN.eventually_lt_const (show h < h + 1 by linarith)] with j hnj hmj hwj hNj hNj'
  have hnpos : 0 < ((c j).n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (c j).hn)
  have hlo : h / 2 * (c j).n ≤ N j := (le_div_iff₀ hnpos).mp hNj.le
  have hm' : 4 ≤ (c j).n * h := (div_le_iff₀ hh).mp (hm.trans (by exact_mod_cast hmj))
  exact ⟨hnj, (div_le_iff₀ hnpos).mp hwj.le, by exact_mod_cast (show (2 : ℝ) ≤ N j by
    nlinarith only [hlo, hm']), (div_le_iff₀ hnpos).mp hNj'.le⟩

theorem sc_tight_exists_scale_lower (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j)
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t) :
    ∃ q : ℝ, 0 < q ∧ ∀ j, q * ((c j).n : ℝ) ^ ρ ≤ (c j).Q ∧
      q * (c j).Q ≤ (c j).width μ ∧
      |(c j).secant μ| + (c j).Q / (c j).width μ ≤ μ.val (pt2 0 1) := by
  obtain ⟨q, hq, hbounds⟩ := scWidth_bounds μ hρ hρ'.le
  refine ⟨q, hq, fun j => ?_⟩
  have hz := one_le_mul_of_one_le_of_one_le (hA j) (hx j)
  obtain ⟨hlo, hw, _, hp⟩ :=
    hbounds (c j).n (A j * x j) (c j).t (c j).hn hz ((ht j).trans (by norm_num))
  rw [← hQ j] at hlo hw hp
  have hm : q ≤ q * (A j * x j) ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hz) hq.le
  exact ⟨(mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hlo, hw, hp⟩

theorem sc_tight_exists_shortfall_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ᶠ j in atTop, 2 ≤ N j ∧ ∀ l : ℝ, 0 ≤ l →
      P {ω | ∃ i k : ℤ, (c j).freeKernel μ 0 (N j) ω i k <
        (β * |(c j).startHeight μ i - (c j).endHeight μ (N j) k| -
          (|(c j).startHeight μ i| + |(c j).endHeight μ (N j) k|) / 4) - l} ≤
        ENNReal.ofReal (C * Real.exp (-(β * (1 + l) ^ (1 / 4 : ℝ)))) := by
  have hH : 0 < h + 1 := by linarith
  obtain ⟨C, β, e, n₀, hC, hβ, he, _, htail⟩ :=
    sc_measure_free_kernel_shortfall_le_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      X₀ (h + 1) hX₀ hH
  refine ⟨C, β, hC, hβ, ?_⟩
  filter_upwards [sc_tight_eventually_scale μ c N hh hn hw hN n₀ he] with j hj
  obtain ⟨hnj, hwj, hNj, hNj'⟩ := hj
  refine ⟨hNj, fun l hl => (measure_mono ?_).trans
    (htail (c j) (A j) (x j) hnj (hA j) (hx j).1 (hx j).2 (ht j) (hreg j) (hQ j)
      hwj 0 (N j) hNj hNj' l hl)⟩
  rintro ω ⟨i, k, hk⟩
  exact ⟨i, k, hk.trans_le (by ring_nf; exact le_rfl)⟩

theorem sc_tight_choose_allowance {C β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧ C * Real.exp (-(β * (1 + Z) ^ (1 / 4 : ℝ))) ≤ ε := by
  have hp := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp
    (tendsto_atTop_mono (fun l : ℝ => by linarith : ∀ l : ℝ, l ≤ 1 + l) tendsto_id)
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hp.const_mul_atTop hβ))).const_mul C
  have he' : Tendsto (fun l : ℝ => C * Real.exp (-(β * (1 + l) ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using he
  obtain ⟨Z, hZ⟩ := ((he'.eventually_lt_const hε).and (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨Z, hZ.2, hZ.1.le⟩

end FPPLattice
