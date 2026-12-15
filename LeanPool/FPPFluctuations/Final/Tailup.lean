/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Cells.Amp
import LeanPool.FPPFluctuations.Final.Tail.Moment
import LeanPool.FPPFluctuations.Final.TailInt
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-! # The upper fluctuation moment from the power bound on the ψ₁ scale

The chain moment at reference length `s/k` gives the exponent-three-halves
tail and then the normalized moment in `paper/growth.tex`, lines 808–812.
-/

public section

open FPPFluctuations.Record FPPFluctuations.Cells
open IsotropicVariance IsotropicVariance.Paper MeasureTheory
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- A power bound on `q` gives a trial scale at every length (l.808–809, R2-1 "exponent 1/3"). -/
theorem trialScale_of_qScale_le (X : Setting.{u} 1) {C₁ : ℝ}
    (hq : ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C₁ * s ^ ((1 : ℝ) / 3)) {L : ℝ} (hL : 1 ≤ L) :
    TrialScale X L (max C₁ 1 * L ^ ((1 : ℝ) / 3)) := by
  have hL0 := zero_lt_one.trans_le hL
  have hC : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
  have hρ : rhoExp ≤ 1 / 3 := by norm_num [rhoExp]
  refine ⟨hL, ?_, ?_⟩
  · calc
      L ^ rhoExp ≤ L ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hL hρ
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL0.le _)
  · intro l hl hlL
    have hl0 := zero_lt_one.trans_le hl
    have hratio := div_pos hl0 hL0
    have hfactor : (l / L) ^ ((1 : ℝ) / 3) ≤ (l / L) ^ rhoExp :=
      Real.rpow_le_rpow_of_exponent_ge hratio ((div_le_one hL0).mpr hlL) hρ
    have hsplit : l ^ ((1 : ℝ) / 3) = (l / L) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) := by
      rw [← Real.mul_rpow hratio.le hL0.le, div_mul_cancel₀ _ hL0.ne']
    calc
      qScale X l ≤ C₁ * l ^ ((1 : ℝ) / 3) := hq l hl
      _ ≤ max C₁ 1 * l ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl0.le _)
      _ = (l / L) ^ ((1 : ℝ) / 3) * (max C₁ 1 * L ^ ((1 : ℝ) / 3)) := by rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor
        (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hL0.le _))

/-- **tailup** (l.808–812): from `q(s) ≤ C₁ s^{1/3}`, the normalized form of (goal). -/
theorem lintegral_exp_rpow_le_of_qScale_le (m M : ℝ) : ∀ C₁ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M),
    (∀ s : ℝ, 1 ≤ s → qScale X s ≤ C₁ * s ^ ((1 : ℝ) / 3)) → ∀ s : ℝ, 1 ≤ s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|X.TRV s ω - s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂X.P ≤ 2 := by
  intro C₁
  obtain ⟨θ, C₀, hθ, hchain⟩ := lintegral_exp_chain_le.{u} m M
  let C₂ := max C₁ 1
  have hC₂ : 0 < C₂ := zero_lt_one.trans_le (le_max_right _ _)
  let K := max M 1
  obtain ⟨c, u₀, hc, htail⟩ := measure_gt_le_of_moment_steps.{u} θ C₀ C₂ K 1 hθ hC₂
  obtain ⟨C, hC, hint⟩ := lintegral_exp_rpow_le_two_of_tail.{u} c u₀ hc
  refine ⟨C, hC, fun X hx hm hρ hq s hs => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hY : AEMeasurable (fun ω => X.TRV s ω - s) X.P :=
    (Infra.TimeConstant.integrable_TRV X s).aemeasurable.sub_const s
  apply hint X.P (fun ω => X.TRV s ω - s) (s ^ ((1 : ℝ) / 3)) (Real.rpow_pos_of_pos hs0 _) hY
  refine htail X.P _ s hs hY ?_ ?_
  · intro ω
    have hd : dist (0 : Pt 1) (s • e₁) = s := by
      simpa only [zero_smul, zero_sub, abs_neg, abs_of_nonneg hs0.le] using
        (Infra.TimeConstant.dist_smul_e₁ (m := 1) 0 s)
    have h := Infra.TimeConstant.passage_bounds hm.le (hρ ω) (0 : Pt 1) (s • e₁)
    rw [hd] at h
    change m * s ≤ X.TRV s ω ∧ X.TRV s ω ≤ M * s at h
    have hl := (mul_nonneg hm.le hs0.le).trans h.1
    have hM : M * s ≤ K * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
    have hK : s ≤ K * s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right M 1) hs0.le
    exact abs_le.mpr ⟨by linarith only [hl, hK], by linarith only [h.2, hM, hs0]⟩
  · intro k hk hL
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have heq : (k : ℝ) * (s / k) = s := by
      rw [mul_comm, div_mul_cancel₀ _ hk0.ne']
    apply hchain X hx hm hρ (s / k) (C₂ * (s / k) ^ ((1 : ℝ) / 3))
      (trialScale_of_qScale_le X hq hL) k hk s heq.le
    rw [mul_assoc, heq]
    linarith only [hs]

end FPPFluctuations.Final
