/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.CorRate.Lower
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Ordinary upper concentration and nonrandom error give zero rate for negative savings. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corRate_tendsto_log_add_div_sqrt :
    Tendsto (fun r : ℝ => Real.log (2 + r) / Real.sqrt r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log r / Real.sqrt r) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hconst : Tendsto (fun r : ℝ => Real.log 3 / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  apply squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hlog.add hconst)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [← add_div, ← Real.log_mul (by positivity : r ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.sqrt_nonneg _)

private theorem corRate_tendsto_error_div (C M : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun r : ℝ =>
      (M * Real.sqrt r * Real.log (2 + r) + C * (Real.sqrt (r * v) + v)) / r) atTop (𝓝 0) := by
  have h₁ := corRate_tendsto_log_add_div_sqrt.const_mul M
  have h₂ : Tendsto (fun r : ℝ => Real.sqrt v / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h₃ : Tendsto (fun r : ℝ => v / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := h₁.add ((h₂.add h₃).const_mul C)
  simp only [add_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs := Real.sq_sqrt hr.le
  rw [Real.sqrt_mul' _ hv]
  field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
  linear_combination -(M * Real.log (2 + r) + C * Real.sqrt v) * hs

private theorem corRate_eventually_measure_compl_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {k : ℤ} (hk : |k| ≤ 1) (z : {z : Vertex 1 // z ≠ 0}) {a : ℝ} (ha : a < 0)
    {v : ℝ} (hv : 1 ≤ v) :
    ∀ᶠ n : ℕ in atTop,
      P (corFreeEvent 0 (n • z.val) ((n : ℝ) * (μ.val (point z.val) - a * corRadius k z.val)))ᶜ ≤
        ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let R (n : ℕ) := ‖point (n • z.val) - point (0 : Vertex 1)‖
  let r : ℝ := corRadius k z.val
  have hR (n : ℕ) : R n = (n : ℝ) * ‖point z.val‖ := by
    simp only [R, point_zero, sub_zero, point_nsmul, norm_smul, Real.norm_natCast]
  have hnorm : 0 < ‖point z.val‖ := norm_pos_iff.mpr (corRate_point_ne_zero z.property)
  have hRlim : Tendsto R atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hnorm).congr fun n => (hR n).symm
  have hlim := (corRate_tendsto_error_div C M (by linarith : 0 ≤ v)).comp hRlim
  have hevent := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < -a / 3 by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hevent] with n hn herr
  let x := n • z.val
  let E := ∫ ω, (passageTime ω 0 x : ℝ) ∂P
  have hx : 0 ≠ x := (corRate_nsmul_ne_zero z.property hn).symm
  have hRn : 0 < R n := by rw [hR]; positivity
  have hRle : R n ≤ 3 * ((n : ℝ) * r) := by
    rw [hR, show 3 * ((n : ℝ) * r) = (n : ℝ) * (3 * r) by ring]
    exact mul_le_mul_of_nonneg_left (corRate_norm_point_le_radius hk z.val) (Nat.cast_nonneg _)
  change (M * Real.sqrt (R n) * Real.log (2 + R n) +
    C * (Real.sqrt (R n * v) + v)) / R n < -a / 3 at herr
  have herr' : M * Real.sqrt (R n) * Real.log (2 + R n) +
      C * (Real.sqrt (R n * v) + v) < -a * ((n : ℝ) * r) := by
    refine ((div_lt_iff₀ hRn).mp herr).trans_le ?_
    have h := mul_le_mul_of_nonneg_left hRle (show 0 ≤ -a / 3 by linarith)
    linarith only [h]
  have hm : E ≤ (n : ℝ) * μ.val (point z.val) + M * Real.sqrt (R n) * Real.log (2 + R n) := by
    have hh := (hmean P hP μ hμ 0 x hx).2
    change E ≤ μ.val (point (n • z.val) - point 0) +
      M * Real.sqrt (R n) * Real.log (2 + R n) at hh
    rwa [point_zero, sub_zero, point_nsmul, map_smul_eq_mul, Real.norm_natCast] at hh
  refine (measure_mono ?_).trans (hconc P hP 0 x hx v hv)
  intro ω hω
  have hω' : (n : ℝ) * (μ.val (point z.val) - a * r) < (passageTime ω 0 x : ℝ) :=
    lt_of_not_ge hω
  refine lt_of_lt_of_le ?_ (le_abs_self ((passageTime ω 0 x : ℝ) - E))
  change C * (Real.sqrt (R n * v) + v) < (passageTime ω 0 x : ℝ) - E
  nlinarith only [herr', hm, hω']

private theorem corRate_tendsto_measure_one (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {k : ℤ} (hk : |k| ≤ 1) (z : {z : Vertex 1 // z ≠ 0}) {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ => P (corFreeEvent 0 (n • z.val)
      ((n : ℝ) * (μ.val (point z.val) - a * corRadius k z.val)))) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => Eventually.of_forall fun _ => prob_le_one.trans_lt hb⟩
  intro b hb
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      Real.tendsto_exp_neg_atTop_nhds_zero
  have hconst : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have hlim' := hconst.add hlim
  rw [add_zero] at hlim'
  obtain ⟨v, hv, hvb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim'.eventually (gt_mem_nhds hb))).exists
  filter_upwards [corRate_eventually_measure_compl_le F hW P hP μ hμ hk z ha hv] with n hn
  let A := corFreeEvent 0 (n • z.val) ((n : ℝ) * (μ.val (point z.val) - a * corRadius k z.val))
  change b < P A
  by_contra! h
  have hs : P A + P Aᶜ = 1 :=
    (measure_add_measure_compl (corFreeEvent_measurable _ _ _)).trans measure_univ
  exact (not_lt_of_ge hs.ge) ((add_le_add h hn).trans_lt hvb)

theorem corRate_eq_zero_of_neg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {k : ℤ} (hk : |k| ≤ 1) (z : {z : Vertex 1 // z ≠ 0}) {a : ℝ} (ha : a < 0)
    (hp : 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val))) :
    corRate P μ k z a = 0 := by
  let t := μ.val (point z.val) - a * corRadius k z.val
  let p (n : ℕ) := P (corFreeEvent 0 (n • z.val) ((n : ℝ) * t))
  have hf := corFreeCost_lt_top_of_one P hP z.val t hp
  have hpr : Tendsto (fun n => (p n).toReal) atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def, p, t] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp
        (corRate_tendsto_measure_one F hW P hP μ hμ hk z ha)
  have hlog : Tendsto (fun n => (corFreeCost P z.val t n).toReal) atTop (𝓝 0) := by
    have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp hpr).neg
    simp only [Real.log_one, neg_zero] at hl
    refine hl.congr fun n => ?_
    have hpn : p n ≠ 0 := (corFreeCost_lt_top_iff P z.val t n).mp (hf n) |>.ne'
    rw [corFreeCost, ENNReal.log_pos_real hpn (measure_ne_top P _), ← EReal.coe_neg,
      EReal.toReal_coe]
    rfl
  have hr : 0 < (corRadius k z.val : ℝ) := Nat.cast_pos.mpr (corRadius_pos k z.property)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * corRadius k z.val) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr
  have hlim : Tendsto (corRealRateTerm P μ k z.val a) atTop (𝓝 0) := hlog.div_atTop hn
  have ht := corRate_finite_limit P hP μ k z a hp
  have hzero := tendsto_nhds_unique ht.2.2 hlim
  have hnneg := corRate_nonneg P μ k z a
  rw [← EReal.coe_toReal ht.1.ne ((EReal.bot_lt_coe 0).trans_le hnneg).ne',
    hzero, EReal.coe_zero]

end FPPLattice
