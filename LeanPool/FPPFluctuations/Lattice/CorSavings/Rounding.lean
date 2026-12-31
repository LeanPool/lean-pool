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
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.CorRate.Lower
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationTails
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Rounding a chart-normalized direction and controlling the closing displacement. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corSavings_round_length (n r : ℕ) (hr : 0 < r) (z : Vertex 1) :
    ∃ w : Vertex 1, l1Dist 0 (n • z - r • w) ≤ 2 * r := by
  let a := (n : ℤ) * z.1
  let b := (n : ℤ) * z.2 0
  let w := vtx (a / r) (b / r)
  refine ⟨w, ?_⟩
  let q := n • z - r • w
  have ha : q.1 = a % r := by
    change a - (r : ℤ) * (a / r) = a % r
    linarith only [Int.mul_ediv_add_emod a r]
  have hb : q.2 0 = b % r := by
    change b - (r : ℤ) * (b / r) = b % r
    linarith only [Int.mul_ediv_add_emod b r]
  have hpos : (0 : ℤ) < r := by exact_mod_cast hr
  have hr' (c : ℤ) : (c % (r : ℤ)).natAbs ≤ r := by
    have hc := Int.emod_nonneg c hpos.ne'
    have hlt := Int.emod_lt_of_pos c hpos
    have hh : ((c % (r : ℤ)).natAbs : ℤ) ≤ r := by
      simpa only [Int.natCast_natAbs, abs_of_nonneg hc] using hlt.le
    exact_mod_cast hh
  change l1Dist 0 q ≤ _
  rw [← l1Norm_eq_l1Dist]
  simpa only [l1Norm, Fin.sum_univ_one, ha, hb, two_mul] using add_le_add (hr' a) (hr' b)

theorem corSavings_exists_rounded_block
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k : ℤ), |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
      ∀ n : ℕ+, 8 ≤ n.val → ∃ w : Vertex 1,
        (n.val : ℝ) / 4 ≤ ‖point w‖ ∧ ‖point w‖ ≤ 4 * (n.val : ℝ) ∧
        μ.val (point w) ≤ (n.val : ℝ) / corRadius k z.val * μ.val (point z.val) + L ∧
        (2 : ℝ≥0∞)⁻¹ ≤ P (corFreeEvent 0
          (n.val • z.val - corRadius k z.val • w) ((corRadius k z.val : ℝ) * L)) := by
  obtain ⟨b, hb, hmoment⟩ := hexp
  have hI := integrable_coe_of_exp hb hmoment
  have hT := IsIIDWeights.measurePreserving_translate hP
  have hpass := integrable_passageTime_of_exp F ⟨b, hb, hmoment⟩ P hP
  let L : ℝ := 4 * weightMean F + 1
  have hmean₀ := weightMean_nonneg F
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨L, hL, fun k hk z n hn => ?_⟩
  let r := corRadius k z.val
  have hr : 0 < r := corRadius_pos k z.property
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn' : 8 ≤ (n.val : ℝ) := by exact_mod_cast hn
  obtain ⟨w, hw⟩ := corSavings_round_length n.val r hr z.val
  let q := n.val • z.val - r • w
  have he : point q = (n.val : ℝ) • point z.val - (r : ℝ) • point w := by
    simp only [q, point_sub, point_nsmul]
  have hq : ‖point q‖ ≤ 2 * (r : ℝ) := by
    obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist 0 q
    have hh := norm_point_sub_le_length p
    rw [point_zero, zero_sub, norm_neg, hp] at hh
    exact hh.trans (by exact_mod_cast hw)
  have hlo : (r : ℝ) ≤ 2 * ‖point z.val‖ := by
    have hf := stripCompare_abs_fst_le_norm (point z.val)
    have hg := stripCompare_abs_snd_le_norm (point z.val)
    have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
    rw [← corPointRadius_point]
    apply max_le
    · refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have h := mul_le_of_le_one_left (abs_nonneg ((point z.val).snd 0)) hk'
      linarith only [h, hf, hg]
    · linarith only [hg, norm_nonneg (point z.val)]
  have hhi := corRate_norm_point_le_radius hk z.val
  have hdiff := norm_sub_norm_le ((n.val : ℝ) • point z.val) ((r : ℝ) • point w)
  have hdiff' := norm_sub_norm_le ((r : ℝ) • point w) ((n.val : ℝ) • point z.val)
  rw [← he] at hdiff
  rw [norm_sub_rev, ← he] at hdiff'
  simp only [norm_smul, Real.norm_natCast] at hdiff hdiff'
  have hn₀ : 0 ≤ (n.val : ℝ) := by positivity
  have hwrange : (n.val : ℝ) / 4 ≤ ‖point w‖ ∧ ‖point w‖ ≤ 4 * (n.val : ℝ) := by
    constructor
    · apply le_of_mul_le_mul_left _ hr'
      nlinarith only [mul_le_mul_of_nonneg_left hlo hn₀, hdiff, hq,
        mul_le_mul_of_nonneg_right hn' hr'.le]
    · apply le_of_mul_le_mul_left _ hr'
      nlinarith only [mul_le_mul_of_nonneg_left hhi hn₀, hdiff', hq,
        mul_le_mul_of_nonneg_right hn' hr'.le]
  have hm := IsIIDWeights.integral_passageTime_le hP hI 0 q
  have hmean : meanTime P q ≤ 2 * (r : ℝ) * weightMean F :=
    hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hmean₀)
  have hμq := (le_meanTime hT hpass hμ q).trans hmean
  have hμd := μ.val.norm_sub_map_le_sub ((n.val : ℝ) • point z.val) ((r : ℝ) • point w)
  rw [← he, map_smul_eq_mul, map_smul_eq_mul, Real.norm_natCast, Real.norm_natCast] at hμd
  have hμw : μ.val (point w) ≤ (n.val : ℝ) / r * μ.val (point z.val) + L := by
    apply le_of_mul_le_mul_left _ hr'
    have hh : (r : ℝ) * ((n.val : ℝ) / r * μ.val (point z.val) + L) =
        n.val * μ.val (point z.val) + r * L := by field_simp
    rw [hh]
    have hdiffμ := (neg_le_abs _).trans (hμd.trans hμq)
    dsimp only [L]
    nlinarith only [hdiffμ, hr', mul_nonneg hr'.le hmean₀]
  refine ⟨w, hwrange.1, hwrange.2, hμw, ?_⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P (fun ω => NNReal.coe_nonneg (passageTime ω 0 q))) (hpass 0 q) ((r : ℝ) * L)
  have hbad : (P (corFreeEvent 0 q ((r : ℝ) * L))ᶜ).toReal ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hr' hL)
    have hsub : (corFreeEvent 0 q ((r : ℝ) * L))ᶜ ⊆
        {ω | (r : ℝ) * L ≤ (passageTime ω 0 q : ℝ)} := by
      intro ω h
      change ¬ (passageTime ω 0 q : ℝ) ≤ (r : ℝ) * L at h
      exact (lt_of_not_ge h).le
    have hle := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    have hh := mul_le_mul_of_nonneg_left hle (mul_pos hr' hL).le
    change (r : ℝ) * L * _ ≤ meanTime P q at hmark
    change (r : ℝ) * L * (P {ω | (r : ℝ) * L ≤ (passageTime ω 0 q : ℝ)}).toReal ≤
      meanTime P q at hmark
    calc
      _ ≤ meanTime P q := hh.trans hmark
      _ ≤ _ := hmean.trans (by dsimp only [L]; nlinarith only [hr'])
  have hb' : P (corFreeEvent 0 q ((r : ℝ) * L))ᶜ ≤ 2⁻¹ := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) (by norm_num)).mp
    norm_num
    exact hbad
  rw [measure_compl (corFreeEvent_measurable 0 q _ ) (measure_ne_top P _), measure_univ] at hb'
  have h := tsub_le_iff_right.mp hb'
  have hhalf : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hhalf] at h
  exact (ENNReal.add_le_add_iff_left (by norm_num)).mp h

end FPPLattice
