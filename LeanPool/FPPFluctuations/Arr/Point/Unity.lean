/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Cells.Main
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Step
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Attainment of the exponential norm at a record

The cell estimate at duration one supplies an integrable majorant for the
exponential moments whose denominators approach the record scale from below.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal Topology

namespace FPPFluctuations.Arr

universe u

private theorem lintegral_exp_eq_two_qScale_of_double_moment (X : Setting.{u} 1)
    {L : ℝ} (hq : 0 < qScale X L)
    (hfin : (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (|X.TRV L ω - L| / qScale X L))) ∂X.P) ≠ ∞) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV L ω - L| / qScale X L)) ∂X.P = 2 := by
  let q := qScale X L
  let Y (ω : X.Ω) := |X.TRV L ω - L| / q
  let a (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  let F (n : ℕ) (ω : X.Ω) := ENNReal.ofReal (Real.exp (a n * Y ω))
  have ha (n : ℕ) : 1 < a n := lt_add_of_pos_right _ (by positivity)
  have ha₂ (n : ℕ) : a n ≤ 2 := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [a]
    linarith only [h]
  have hat : Tendsto a atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hY : AEMeasurable Y X.P :=
    (Proofs.Induction.aemeasurable_abs_TRV_sub X L).div_const q
  have ht : Tendsto (fun n => ∫⁻ ω, F n ω ∂X.P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂X.P)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun ω => ENNReal.ofReal (Real.exp (2 * Y ω)))
      (fun n => ((hY.const_mul (a n)).exp.ennreal_ofReal)) ?_ hfin ?_
    · exact fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (ha₂ n) (div_nonneg (abs_nonneg _) hq.le)))
    · refine ae_of_all _ fun ω => ?_
      have hmul : Tendsto (fun n => a n * Y ω) atTop (𝓝 (Y ω)) := by
        simpa only [one_mul] using hat.mul (tendsto_const_nhds (x := Y ω))
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hmul)
  have hgt (n : ℕ) : 2 < ∫⁻ ω, F n ω ∂X.P := by
    have ha₀ : 0 < a n := zero_lt_one.trans (ha n)
    have hqa : 0 < q / a n := div_pos hq ha₀
    have hlt : q / a n < q := (div_lt_iff₀ ha₀).mpr (lt_mul_of_one_lt_right hq (ha n))
    by_contra! hle
    have hmem : q / a n ∈ {b : ℝ | 0 < b ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV L ω - L| / b)) ∂X.P ≤ 2} := by
      have hform (ω : X.Ω) : |X.TRV L ω - L| / (q / a n) = a n * Y ω := by
        dsimp only [Y]
        field_simp [hq.ne', ha₀.ne']
      exact ⟨hqa, by simpa only [F, hform] using hle⟩
    have hbd : BddBelow {b : ℝ | 0 < b ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV L ω - L| / b)) ∂X.P ≤ 2} :=
      ⟨0, fun _ hb => hb.1.le⟩
    exact hlt.not_ge (csInf_le hbd hmem)
  exact le_antisymm (lintegral_exp_le_two_qScale X hq)
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => (hgt n).le)

private theorem lintegral_exp_axial_double_ne_top (m M : ℝ) (X : Setting.{u} 1)
    (hn : X.IsNormalized) (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (|X.TRV L ω - L| / qScale X L))) ∂X.P) ≠ ∞ := by
  obtain ⟨C, ε, L₁, hε, hcell⟩ := lintegral_exp_cellDev_of_trialScale.{u} m M 1 2 1
    one_pos (by norm_num) one_pos le_rfl
  have hevent := (tendsto_envelope_div X hn hm hρ).eventually_lt_const hε
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp hevent
  refine ⟨max L₁ L₂, fun L hL hrec => ?_⟩
  let A := envelope X L
  have hLpos : 0 < L := zero_lt_one.trans_le hrec.1
  have htrial : TrialScale X L A := trialScale_envelope X hrec.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hLpos _).trans_le htrial.2.1
  have hAε : A ≤ ε * L := (div_le_iff₀ hLpos).mp (hL₂ L ((le_max_right _ _).trans hL)).le
  have hw : 0 ≤ trialW L A L := Real.sqrt_nonneg _
  have hb := hcell X hn hm hρ L A ((le_max_left _ _).trans hL) htrial hAε L
    (by rw [one_mul]) le_rfl 0 0 0 0 0 hw hw (by simp [hLpos.le])
  have hq : trialQ L A L = A := by rw [trialQ, div_self hLpos.ne', Real.one_rpow, one_mul]
  rw [zero_add, hq] at hb
  have hbounded (t : ℝ) : Bornology.IsBounded (vseg t 0 0) := by
    rw [tube_vseg_eq_rect, zero_div, tube_rect_zero]
    exact Bornology.isBounded_singleton
  have hmem (t : ℝ) : pt t 0 ∈ vseg t 0 0 := by
    simp only [vseg, Set.mem_ofPred_eq, tube_lon_pt, tube_trv_pt, sub_self, abs_zero, zero_div,
      le_rfl,
      and_self]
  have haxis (t : ℝ) : pt t 0 = t • (e₁ : Pt 1) := by
    simp [pt, Pt.mk, e₁, ← WithLp.toLp_smul]
  have hzero : pt 0 0 = 0 := (haxis 0).trans (zero_smul _ _)
  have hdist : dist (pt 0 0) (pt L 0) = L := by
    rw [tube_dist_axis, zero_sub, abs_neg, abs_of_pos hLpos]
  have hdev (ω : X.Ω) :
      |X.TRV L ω - L| ≤ cellDev X (vseg 0 0 0) (vseg L 0 0) ω := by
    have h := abs_passTime_sub_dist_le_cellDev X hm hρ (hbounded 0) (hbounded L)
      ω (hmem 0) (hmem L)
    rw [hdist, hzero, haxis] at h
    exact h
  rw [hrec.2]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono ?_).trans hb)
  intro ω
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdev ω) hA.le) (by norm_num)

/-- At a sufficiently large record, the exponential expectation of the absolute
prelimit field at the unit time pair and the spatial origin is two. -/
theorem lintegral_exp_prelim_unit_eq_two (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized)
    (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    IsRecord X L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp |prelimReal X L (envelope X L) ω 0 1 (0, 0)|) ∂X.P = 2 := by
  rename_i hn hm hρ
  obtain ⟨L₀, hL₀⟩ := lintegral_exp_axial_double_ne_top m M X hn hm hρ
  refine ⟨L₀, fun L hL hrec => ?_⟩
  have hLpos : 0 < L := zero_lt_one.trans_le hrec.1
  have hA : 0 < envelope X L :=
    (Real.rpow_pos_of_pos hLpos _).trans_le (trialScale_envelope X hrec.1).2.1
  have hq : 0 < qScale X L := hrec.2 ▸ hA
  have hpoint (ω : X.Ω) :
      prelimReal X L (envelope X L) ω 0 1 (0, 0) = (X.TRV L ω - L) / envelope X L := by
    simpa only [prelimField, ContinuousMap.coe_mk, unitPair, pair, TimePair.u, TimePair.v,
      Rat.cast_zero, Rat.cast_one] using prelimField_unitPair_zero X L (envelope X L) ω
  simp only [hpoint, abs_div, abs_of_pos hA]
  rw [← hrec.2]
  exact lintegral_exp_eq_two_qScale_of_double_moment X hq (hL₀ L hL hrec)

end FPPFluctuations.Arr
