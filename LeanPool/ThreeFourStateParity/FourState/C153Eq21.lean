/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153Eq21Witness

public import Mathlib.Topology.Order.LiminfLimsup
/-! # Exact lower bound (21), with the two limits taken in the printed order -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

private theorem real_parameter_atTop : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private theorem rate_mul_p {s : ℝ≥0} (hs : 0 < s) : attemptRate s * familyP s = (s : ℝ) := by
  have hd : 0 < attemptRate s := by unfold attemptRate; positivity
  change attemptRate s * ((s : ℝ) / attemptRate s) = _
  exact mul_div_cancel₀ _ hd.ne'

private theorem familyU_eq_hM {s : ℝ≥0} (hs : 0 < s) :
    familyU s = (s : ℝ) * (s : ℝ) ^ 3 / ((s : ℝ) + (s : ℝ) ^ 3) ^ 2 := by
  have ha : 0 < (s : ℝ) + (s : ℝ) ^ 3 := by positivity
  unfold familyU familyP
  push_cast
  field_simp [ha.ne']
  ring

/-- Literal printed form of the asymptotic variance, not just a floating point
comparison between two parametrizations. -/
theorem varianceRate_eq_printed {s : ℝ≥0} (hs : 0 < s) :
    varianceRate s = Real.pi / 4 +
      4 * (s : ℝ) * (s : ℝ) ^ 3 * ((s : ℝ) ^ 2 + ((s : ℝ) ^ 3) ^ 2) /
        ((s : ℝ) + (s : ℝ) ^ 3) ^ 3 := by
  have ha : 0 < (s : ℝ) + (s : ℝ) ^ 3 := by positivity
  unfold varianceRate
  rw [familyU_eq_hM hs]
  unfold attemptRate
  push_cast
  field_simp [ha.ne']
  ring

theorem familyP_limit : Tendsto familyP atTop (𝓝 0) := by
  have ha : Tendsto (fun s : ℝ≥0 ↦ 1 + (s : ℝ) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun s ↦ by nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]) real_parameter_atTop
  apply (ha.const_div_atTop (1 : ℝ)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  exact (familyP_eq ((by norm_num : (0 : ℝ≥0) < 1).trans_le hs)).symm

theorem familyU_limit : Tendsto familyU atTop (𝓝 0) := by
  unfold familyU
  simpa only [sub_zero, zero_mul] using
    familyP_limit.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub familyP_limit)

private theorem attemptRate_atTop : Tendsto attemptRate atTop atTop :=
  tendsto_atTop_mono (fun s ↦ le_add_of_nonneg_right (by positivity)) real_parameter_atTop

theorem varianceDefect_limit :
    Tendsto varianceDefect atTop (𝓝 ((1 - Real.exp (-2 * Real.pi)) / 8)) := by
  have hE := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp attemptRate_atTop)
  have h := tendsto_const_nhds (x := ((1 - Real.exp (-2 * Real.pi)) / 8 : ℝ)) |>.sub
    (((familyU_limit.const_mul 2).mul ((familyU_limit.const_mul 4).const_sub 1)).mul
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hE))
  unfold varianceDefect
  simpa only [Function.comp_apply, mul_zero, sub_zero, zero_mul] using h

theorem varianceRate_div_limit : Tendsto (fun s : ℝ≥0 ↦ varianceRate s / (s : ℝ)) atTop (𝓝 4) := by
  have h₁ := real_parameter_atTop.const_div_atTop (Real.pi / 4)
  have h₂ := (familyP_limit.const_sub (1 : ℝ)).const_mul 4 |>.mul
    ((familyU_limit.const_mul 2).const_sub 1)
  have h := h₁.add h₂
  simp only [mul_zero, sub_zero, mul_one, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs₁
  have hs : 0 < s := (by norm_num : (0 : ℝ≥0) < 1).trans_le hs₁
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hau : attemptRate s * familyU s = (s : ℝ) * (1 - familyP s) := by
    rw [familyU, ← mul_assoc, rate_mul_p hs]
  rw [varianceRate, mul_assoc 4 (attemptRate s) (familyU s), hau]
  field_simp [hsr.ne']

private theorem varianceRate_atTop : Tendsto varianceRate atTop atTop := by
  apply (real_parameter_atTop.atTop_mul_pos (by norm_num : (0 : ℝ) < 4)
    varianceRate_div_limit).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast ((by norm_num : (0 : ℝ≥0) < 1).trans_le hs).ne'
  field_simp [h]

private theorem fraction_limit :
    Tendsto (fun s ↦ varianceDefect s / varianceRate s) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨varianceDefect_limit.div_atTop varianceRate_atTop, ?_⟩
  filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
  exact (div_pos (varianceDefect_pos hs)
    (varianceRate_pos ((by norm_num : (0 : ℝ≥0) < 6).trans_le hs))).ne'

private theorem neg_exp_first_jet :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa only [Function.comp_apply, neg_zero, Real.exp_zero, one_mul, neg_neg] using
      ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg (0 : ℝ))).const_sub 1
  exact h.tendsto_slope.congr (fun x ↦ by rw [slope_def_field, sub_zero, neg_zero,
    Real.exp_zero, sub_self, sub_zero])

/-- Only after the true fixed-s time witness is evaluated, take s→∞. -/
theorem physical_lower_witness_outer_limit :
    Tendsto (fun s : ℝ≥0 ↦ (s : ℝ) * fixedWitnessLower s) atTop
      (𝓝 ((1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1))) := by
  have hV := varianceRate_div_limit.inv₀ (by norm_num : (4 : ℝ) ≠ 0)
  have hD := varianceDefect_limit
  have hE := neg_exp_first_jet.comp fraction_limit
  have h := ((hV.mul hD).mul hE).const_mul (Real.exp (-1) / 2)
  have hconst : Real.exp (-1) / 2 * ((4 : ℝ)⁻¹ * ((1 - Real.exp (-2 * Real.pi)) / 8) * 1) =
      (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) := by
    rw [Real.exp_neg]
    ring
  rw [hconst] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ≥0) < 6).trans_le hs
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs₀
  have hd := (varianceDefect_pos hs).ne'
  have hv := (varianceRate_pos hs₀).ne'
  unfold fixedWitnessLower
  rw [sub_eq_add_neg (-1 : ℝ), Real.exp_add]
  simp only [Function.comp_apply, inv_div]
  field_simp [hd, hv]

private theorem scaled_error_bddAbove :
    IsBoundedUnder (· ≤ ·) atTop (fun s : ℝ≥0 ↦ (s : ℝ) * E s) := by
  let A := 5 * Real.pi / 16 + 15 / 32
  let B := 24 * Real.exp Real.pi / (1 + Real.pi / 2)
  have h := (real_parameter_atTop.const_div_atTop B).const_add A
  apply h.isBoundedUnder_le.mono_le
  filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ≥0) < 6).trans_le hs
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs₀
  have hp : (0 : ℝ) < 1 + Real.pi / 2 := by positivity
  calc
    _ ≤ (s : ℝ) * (A / (s : ℝ) + 24 * Real.exp Real.pi /
        ((1 + Real.pi / 2) * (s : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (theorem6_upper_eq20 hs) hsr.le
    _ = _ := by dsimp [B]; field_simp [hsr.ne', hp.ne']

/-- The exact positive liminf lower bound (21) on the supremum of the
physical total-variation defect. This does not assert winding, gap, or
the separate Theorem 5. -/
theorem theorem6_lower_eq21 :
    (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) ≤
      liminf (fun s : ℝ≥0 ↦ (s : ℝ) * E s) atTop := by
  have hl := physical_lower_witness_outer_limit
  rw [← hl.liminf_eq]
  apply liminf_le_liminf _ hl.isBoundedUnder_ge scaled_error_bddAbove.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
  exact mul_le_mul_of_nonneg_left (fixedWitnessLower_le_error hs) s.val_nonneg

theorem theorem6_lower_constant_pos :
    0 < (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) := by
  have h : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  exact div_pos (sub_pos.mpr h) (by positivity)

end C153.SharpWitness
