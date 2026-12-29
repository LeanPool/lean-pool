/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs

/-! Quadratic lower bounds for the free rate from ordinary lower concentration. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corRate_norm_point_le_radius {k : ℤ} (hk : |k| ≤ 1) (z : Vertex 1) :
    ‖point z‖ ≤ 3 * corRadius k z := by
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist 0 z
  have hn := norm_point_sub_le_length p
  rw [point_zero, zero_sub, norm_neg, hp, ← l1Norm_eq_l1Dist] at hn
  exact hn.trans (by exact_mod_cast cor_l1Norm_le hk z)

theorem corRate_point_ne_zero {z : Vertex 1} (hz : z ≠ 0) : point z ≠ 0 := by
  intro h
  rw [← point_zero (m := 1)] at h
  have hf : (z.1 : ℝ) = ((0 : Vertex 1).1 : ℝ) := by
    simpa only [point_fst] using congrArg (fun p : Pt 1 => p.fst) h
  have hj : (z.2 0 : ℝ) = ((0 : Vertex 1).2 0 : ℝ) := by
    simpa only [point_snd, transversePoint_apply] using congrArg (fun p : Pt 1 => p.snd 0) h
  exact hz (corVertex_ext (Int.cast_injective hf) (Int.cast_injective hj))

theorem corRate_nsmul_ne_zero {z : Vertex 1} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    n • z ≠ 0 := by
  intro h
  have he := congrArg point h
  rw [point_nsmul, point_zero, smul_eq_zero] at he
  exact he.elim (fun h => hn.ne' (Nat.cast_eq_zero.mp h)) (corRate_point_ne_zero hz)

private theorem corRate_deviation_lt {C d a L r : ℝ} (hC : 0 < C) (hd : 0 < d) (ha : 0 < a)
    (hL : 0 < L) (hr : r ≤ 3 * L) (hCd : C * d ≤ 1 / 4) (hda : d * a ≤ 1) :
    C * (Real.sqrt (r * (d ^ 2 / 3 * a ^ 2 * L)) + d ^ 2 / 3 * a ^ 2 * L) <
      a * L := by
  let v := d ^ 2 / 3 * a ^ 2 * L
  have hv : 0 ≤ v := by positivity
  have hroot : Real.sqrt (r * v) ≤ d * a * L := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc r * v ≤ (3 * L) * v := mul_le_mul_of_nonneg_right hr hv
      _ = (d * a * L) ^ 2 := by dsimp only [v]; ring
  have hv' : v ≤ d * a * L := by
    calc v = (d * a / 3) * (d * a * L) := by dsimp only [v]; ring
      _ ≤ d * a * L := mul_le_of_le_one_left (by positivity) (by linarith)
  calc C * (Real.sqrt (r * v) + v) ≤ C * (d * a * L + d * a * L) :=
        mul_le_mul_of_nonneg_left (add_le_add hroot hv') hC.le
    _ = (2 * (C * d)) * (a * L) := by ring
    _ ≤ (1 / 2) * (a * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha.le hL.le)
    _ < a * L := by nlinarith only [mul_pos ha hL]

private theorem corRate_real_term_ge_of_exp_bound (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a b : ℝ) (n : ℕ)
    (hn : 0 < n) (hf : corFreeCost P z.val (μ.val (point z.val) - a * corRadius k z.val) n < ⊤)
    (hprob : P (corFreeEvent 0 (n • z.val) ((n : ℝ) * (μ.val (point z.val) - a *
        corRadius k z.val))) ≤
      ENNReal.ofReal (Real.exp (-(b * ((n : ℝ) * corRadius k z.val))))) :
    b ≤ corRealRateTerm P μ k z.val a n := by
  have hlog := ENNReal.log_monotone hprob
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  have hcost : ((b * ((n : ℝ) * corRadius k z.val) : ℝ) : EReal) ≤
      corFreeCost P z.val (μ.val (point z.val) - a * corRadius k z.val) n := by
    simpa only [corFreeCost, EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hlog
  apply (le_div_iff₀ (mul_pos (by exact_mod_cast hn)
    (by exact_mod_cast corRadius_pos k z.property))).mpr
  apply EReal.coe_le_coe_iff.mp
  rw [corFreeCost_coe_toReal P _ _ _ hf]
  exact hcost

theorem corRate_exists_quadratic_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ), 0 ≤ a → a ≤ A →
        0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val)) →
        c * a ^ 2 ≤ (corRate P μ k z a).toReal := by
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨M, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let d := min (1 / (4 * C)) (1 / (A + 1))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hCd : C * d ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * C)) (1 / (A + 1))) hC.le
    calc C * d ≤ C * (1 / (4 * C)) := hh
      _ = 1 / 4 := by field_simp
  refine ⟨d ^ 2 / 3, by positivity, ?_⟩
  intro k hk z a ha haA hp
  by_cases ha0 : a = 0
  · simpa only [ha0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      EReal.toReal_nonneg (corRate_nonneg P μ k z 0)
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hda : d * a ≤ 1 := by
    calc d * a ≤ (1 / (A + 1)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha
      _ ≤ (1 / (A + 1)) * (A + 1) := by gcongr; linarith
      _ = 1 := div_mul_cancel₀ _ (by positivity)
  let r : ℝ := corRadius k z.val
  have hr : 0 < r := Nat.cast_pos.mpr (corRadius_pos k z.property)
  let b := d ^ 2 / 3 * a ^ 2
  have hb : 0 < b := by positivity
  have hv : Tendsto (fun n : ℕ => b * ((n : ℝ) * r)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hr).const_mul_atTop hb
  refine ge_of_tendsto (corRate_finite_limit P hP μ k z a hp).2.2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hv.eventually_ge_atTop 1] with n hn hvn
  let x := n • z.val
  let L : ℝ := (n : ℝ) * r
  let E := ∫ ω, (passageTime ω 0 x : ℝ) ∂P
  have hL : 0 < L := mul_pos (by exact_mod_cast hn) hr
  have hx : 0 ≠ x := (corRate_nsmul_ne_zero z.property hn).symm
  have hray : ‖point x - point (0 : Vertex 1)‖ ≤ 3 * L := by
    rw [point_zero, sub_zero, point_nsmul, norm_smul, Real.norm_natCast]
    calc (n : ℝ) * ‖point z.val‖ ≤ n * (3 * r) :=
          mul_le_mul_of_nonneg_left (corRate_norm_point_le_radius hk z.val) (Nat.cast_nonneg _)
      _ = 3 * L := by dsimp only [L]; ring
  have hm : (n : ℝ) * μ.val (point z.val) ≤ E := by
    have hh := (hmean P hP μ hμ 0 x hx).1
    rwa [point_zero, sub_zero, point_nsmul, map_smul_eq_mul, Real.norm_natCast] at hh
  have hdev := corRate_deviation_lt hC hd ha' hL hray hCd hda
  have hsub : corFreeEvent 0 x ((n : ℝ) * (μ.val (point z.val) - a * r)) ⊆
      {ω | C * (Real.sqrt (‖point x - point (0 : Vertex 1)‖ * (b * L)) + b * L) <
        |(passageTime ω 0 x : ℝ) - E|} := by
    intro ω hω
    change (passageTime ω 0 x : ℝ) ≤ (n : ℝ) * (μ.val (point z.val) - a * r) at hω
    refine hdev.trans_le ?_
    have hle : a * L ≤ -((passageTime ω 0 x : ℝ) - E) := by
      dsimp only [L]
      nlinarith only [hm, hω]
    exact hle.trans (neg_le_abs _)
  have hf := corFreeCost_lt_top_of_one P hP z.val _ hp n
  exact corRate_real_term_ge_of_exp_bound P μ k z a b n hn hf
    ((measure_mono hsub).trans (hconc P hP 0 x hx (b * L) hvn))

end FPPLattice
