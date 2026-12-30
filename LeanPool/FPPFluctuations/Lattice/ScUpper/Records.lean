/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Violator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Sequences

/-! Scale and compactness estimates for the bounded records in the upper-tail proof. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem sc_upper_record_limits (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ) (y : ℕ → ℤ)
    (ht : ∀ j, (c j).t = (y j : ℝ) / (c j).n)
    (hA₁ : ∀ j, 1 ≤ A j) (hA : Tendsto A atTop atTop) (hx : ∀ j, 1 ≤ x j)
    (hy : ∀ j, |(y j : ℝ)| ≤ 2 * (c j).n)
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | (c j).Q / 4 <
        |(passageTime ω 0 (vtx (c j).n (y j)) : ℝ) - (c j).n * slopeCost μ (c j).t|}) :
    (∀ j, |(c j).t| ≤ 2) ∧ Tendsto (fun j => (c j).n) atTop atTop ∧
    Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0) ∧
    Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0) ∧
    (∃ k : ℝ, 0 < k ∧ ∀ j, k * ((c j).n : ℝ) ^ ρ ≤ (c j).Q) ∧
    Tendsto (fun j => (c j).width μ) atTop atTop ∧
    (∀ j, (c j).Q / (c j).width μ ∈ Icc 0 (μ.val (pt2 0 1))) := by
  have hnpos (j : ℕ) : 0 < ((c j).n : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le (c j).hn)
  have ht₂ (j : ℕ) : |(c j).t| ≤ 2 := by
    rw [ht, abs_div, abs_of_pos (hnpos j), div_le_iff₀ (hnpos j)]
    exact hy j
  have hz (j : ℕ) : 1 ≤ A j * x j :=
    one_le_mul_of_one_le_of_one_le (hA₁ j) (hx j)
  obtain ⟨k, hk, hbounds⟩ := scWidth_bounds μ hρ hρ'.le
  have hb (j : ℕ) := hbounds (c j).n (A j * x j) (c j).t (c j).hn (hz j)
    ((ht₂ j).trans (by norm_num))
  simp_rw [← hQ] at hb
  have hwpos (j : ℕ) : 0 < (c j).width μ :=
    (mul_pos hk (c j).hQ).trans_le (hb j).2.1
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      1 / ε ≤ ((c j).n : ℝ) ∧ (c j).width μ ≤ ε * (c j).n := by
    obtain ⟨A₁, _, hv⟩ := sc_violator_small_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' ε hε
    filter_upwards [hA.eventually_ge_atTop A₁] with j hj
    have hf := hfail j
    rw [hQ j, ht j] at hf
    obtain ⟨hn, _, _, hw⟩ := hv _ _ _ _ (c j).hn hj (hx j) (hy j) hf
    exact ⟨hn, by simpa only [ScStripFrame.width, hQ, ht] using hw⟩
  have hn : Tendsto (fun j => (c j).n) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    have hm : 0 < (m : ℝ) + 1 := by positivity
    filter_upwards [hsmall (1 / ((m : ℝ) + 1)) (one_div_pos.mpr hm)] with j hj
    have hj' := hj.1
    rw [one_div_one_div] at hj'
    exact_mod_cast (show (m : ℝ) ≤ ((c j).n : ℝ) by linarith only [hj'])
  have hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun j => ha.trans_le (div_nonneg (hwpos j).le
      (hnpos j).le), ?_⟩
    intro ε hε
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with j hj
    exact ((div_le_iff₀ (hnpos j)).2 hj.2).trans_lt (half_lt_self hε)
  have hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun j => ha.trans_le (div_nonneg (hwpos j).le
      (sq_nonneg _)), ?_⟩
    intro ε hε
    let B : ℝ := max 1 (2 / ε)
    filter_upwards [hA.eventually_ge_atTop B] with j hj
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
    have hAx : B ≤ A j * x j :=
      hj.trans (le_mul_of_one_le_right (zero_le_one.trans (hA₁ j)) (hx j))
    have hsq : B ≤ (A j * x j) ^ 2 := by nlinarith only [hAx, hz j]
    have hle : B * (c j).width μ ≤ (c j).Q ^ 2 :=
      (mul_le_mul_of_nonneg_right hsq (hwpos j).le).trans (hb j).2.2.1
    have hεB : 2 ≤ ε * B := by
      have h := (div_le_iff₀ hε).1 (le_max_right 1 (2 / ε))
      rwa [mul_comm] at h
    apply (div_lt_iff₀ (sq_pos_of_pos (c j).hQ)).2
    have hmul := mul_le_mul_of_nonneg_left hle hε.le
    have hmul' := mul_le_mul_of_nonneg_right hεB (hwpos j).le
    nlinarith only [hmul, hmul', hwpos j]
  have hfloor (j : ℕ) : k * ((c j).n : ℝ) ^ ρ ≤ (c j).Q := calc
    _ ≤ k * (A j * x j) ^ 2 * ((c j).n : ℝ) ^ ρ := by
      have hsq : 1 ≤ (A j * x j) ^ 2 := by nlinarith only [hz j]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk.le hsq) (by positivity)
    _ ≤ _ := (hb j).1
  have hwTop : Tendsto (fun j => (c j).width μ) atTop atTop := by
    have hp := (tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hn)
    refine tendsto_atTop_mono (fun j => ?_)
      ((tendsto_mul_const_atTop_of_pos (mul_pos hk hk)).mpr hp)
    calc
      _ = k * (k * ((c j).n : ℝ) ^ ρ) := by dsimp only [Function.comp_apply]; ring
      _ ≤ k * (c j).Q := mul_le_mul_of_nonneg_left (hfloor j) hk.le
      _ ≤ _ := (hb j).2.1
  refine ⟨ht₂, hn, hw, hwQ, ⟨k, hk, hfloor⟩, hwTop, fun j => ⟨div_nonneg (c j).hQ.le (hwpos j).le,
    ?_⟩⟩
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb j).2.2.2

end FPPLattice
