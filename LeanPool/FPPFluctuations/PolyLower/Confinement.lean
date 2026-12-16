/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Geometry
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Tube.Corollary
import LeanPool.FPPFluctuations.Cells.Main
import LeanPool.FPPFluctuations.Cells.Rect
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.TreeGeometry

/-! # Confinement at the classical fluctuation scale

The classical bound gives a trial scale of order `n^(3/4)`. The resulting
one-optimal routes are confined to transverse width `n^(9/10)` with probability
tending to one. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Tube FPPFluctuations.Cells
open scoped ENNReal Topology

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem poly_classical_trialScale (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℝ, 1 ≤ n → TrialScale X n (B * n ^ ((3 : ℝ) / 4)) := by
  obtain ⟨C, hC, hq⟩ := qScale_le_sqrt m M X hnorm hm hX
  have hroot (n : ℝ) (hn : 1 ≤ n) : Real.sqrt (n * Real.log (2 + n)) ≤ 2 * n ^ ((3 : ℝ) / 4) := by
    have hn0 := zero_lt_one.trans_le hn
    have hlog : Real.log (2 + n) ≤ 4 * n ^ ((1 : ℝ) / 2) := calc
      _ ≤ (2 + n) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (4 * n) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) := by
        gcongr
        linarith
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hn0.le, ← Real.sqrt_eq_rpow (x := 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
    have hsquare : n * (4 * n ^ ((1 : ℝ) / 2)) = (2 * n ^ ((3 : ℝ) / 4)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, show (3 : ℝ) / 4 * (2 : ℕ) = 1 + 1 / 2 by
        norm_num,
        Real.rpow_add hn0, Real.rpow_one]
      ring
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hn0.le)).trans_eq
      (by rw [hsquare, Real.sqrt_sq (by positivity)])
  let B := max 1 (2 * C)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, fun n hn => ⟨hn, ?_, ?_⟩⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num [rhoExp])).trans
      (le_mul_of_one_le_left (by positivity) hB)
  intro s hs hsn
  have hs0 := zero_lt_one.trans_le hs
  have hn0 := zero_lt_one.trans_le hn
  have hpow : s ^ ((3 : ℝ) / 4 - rhoExp) ≤ n ^ ((3 : ℝ) / 4 - rhoExp) :=
    Real.rpow_le_rpow hs0.le hsn (by norm_num [rhoExp])
  calc
    _ ≤ C * (2 * s ^ ((3 : ℝ) / 4)) :=
      (hq s hs).trans (mul_le_mul_of_nonneg_left (hroot s hs) hC.le)
    _ ≤ B * s ^ ((3 : ℝ) / 4) := by
      rw [← mul_assoc, mul_comm C 2]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = B * (s ^ rhoExp * s ^ ((3 : ℝ) / 4 - rhoExp)) := by
      rw [← Real.rpow_add hs0]
      ring_nf
    _ ≤ B * (s ^ rhoExp * n ^ ((3 : ℝ) / 4 - rhoExp)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by
      rw [trialQ, Real.div_rpow hs0.le hn0.le, Real.rpow_sub hn0]
      ring

private theorem poly_smul_e₁_eq_pt (n : ℝ) : n • (e₁ : Pt 1) = pt n 0 := by
  apply Proofs.Profiles.pt_ext
  · simp
  · ext i
    fin_cases i
    simp [pt, e₁, Pt.tr, Pt.mk]

/-- At each sufficiently large length the probability of a one-optimal route
exiting the required transverse band is arbitrarily small. -/
theorem eventually_measure_poly_confinement (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℝ in atTop, X.P {ω | ∃ γ : RectifiableCurve (Pt 1),
      IsOneOptimal (X.ρ ω) univ 0 (n • e₁) γ ∧
        ∃ t ∈ Icc (0 : ℝ) 1, n ^ ((9 : ℝ) / 10) < |trv (γ.toFun t)|} ≤ ENNReal.ofReal p := by
  obtain ⟨C, c, ε, L₀, D, hc, hD, hε, hTube⟩ :=
    tube2_of_trialScale_of_cells m M (cell_estimate_holds m M)
      (lintegral_exp_rectDev_of_trialScale m M) 1 one_pos le_rfl
  obtain ⟨B, hB, hTrial⟩ := poly_classical_trialScale m M X hnorm hm hX
  have hB0 := zero_lt_one.trans_le hB
  have hpow₁ : ∀ᶠ n : ℝ in atTop, B / ε ≤ n ^ ((1 : ℝ) / 4) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))) _
  have hpow₂ : ∀ᶠ n : ℝ in atTop, D * Real.sqrt B ≤ n ^ ((3 : ℝ) / 200) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 200))) _
  have htail : ∀ᶠ n : ℝ in atTop, C * Real.exp (-(c * n ^ ((1 : ℝ) / 50))) ≤ p := by
    have hneg : Tendsto (fun n : ℝ => -(c * n ^ ((1 : ℝ) / 50))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).const_mul_atTop hc)
    have ht := (Real.tendsto_exp_atBot.comp hneg).const_mul C
    rw [mul_zero] at ht
    exact ht.eventually_le_const hp
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop L₀, hpow₁, hpow₂, htail]
    with n hn hL₀ h₁ h₂ h₃
  have hn0 := zero_lt_one.trans_le hn
  let A := B * n ^ ((3 : ℝ) / 4)
  let H := n ^ ((1 : ℝ) / 100)
  have hSmall : A ≤ ε * n := by
    have h := (div_le_iff₀ hε).mp h₁
    dsimp only [A]
    calc
      _ ≤ (n ^ ((1 : ℝ) / 4) * ε) * n ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [mul_right_comm, ← Real.rpow_add hn0, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num,
          Real.rpow_one, mul_comm]
  have hScale : trialW n A n = Real.sqrt B * n ^ ((7 : ℝ) / 8) := by
    rw [trialW, trialQ, div_self hn0.ne', Real.one_rpow, one_mul]
    dsimp only [A]
    have hprod : n * n ^ ((3 : ℝ) / 4) = n ^ ((7 : ℝ) / 4) := by
      conv_lhs => congr; rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn0]
      norm_num
    rw [mul_left_comm, hprod, Real.sqrt_mul hB0.le, Real.sqrt_eq_rpow (x := n ^ _),
      ← Real.rpow_mul hn0.le]
    norm_num
  have hWidth : D * (|0 - 0| + H * trialW n A n) ≤ n ^ ((9 : ℝ) / 10) := by
    rw [sub_self, abs_zero, zero_add, hScale]
    dsimp only [H]
    calc
      _ = (D * Real.sqrt B) * n ^ ((177 : ℝ) / 200) := by
        rw [mul_left_comm (n ^ _), ← mul_assoc, ← Real.rpow_add hn0]
        norm_num
      _ ≤ _ := by
        rw [show (9 : ℝ) / 10 = 3 / 200 + 177 / 200 by norm_num, Real.rpow_add hn0]
        exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hw : 0 ≤ trialW n A n := Real.sqrt_nonneg _
  have hend (s : ℝ) : pt s 0 ∈ vseg s 0 (trialW n A n) := by
    simp [vseg, div_nonneg hw (by norm_num : (0 : ℝ) ≤ 2)]
  have hT := hTube X hnorm hm hX n A hL₀ (hTrial n hn) hSmall n (by rw [one_mul])
    le_rfl 0 0 0 H (by simpa using hn0.le) (Real.one_le_rpow hn (by norm_num))
  refine (measure_mono ?_).trans (hT.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨γ, hγ, t, ht, htr⟩
    refine ⟨pt 0 0, hend 0, pt n 0, by simpa only [zero_add] using hend n, γ, ?_,
      t, ht, Or.inr ?_⟩
    · simpa only [zero_add, ← poly_smul_e₁_eq_pt, zero_smul] using hγ
    · simpa only [sub_zero] using hWidth.trans_lt htr
  · have hH : H ^ 2 = n ^ ((1 : ℝ) / 50) := by
      dsimp only [H]
      rw [← Real.rpow_mul_natCast hn0.le]
      norm_num
    simpa only [← hH, neg_mul] using h₃

end FPPFluctuations.PolyLower
