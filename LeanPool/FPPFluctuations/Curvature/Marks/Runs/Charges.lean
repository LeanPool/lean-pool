/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Charges for missed intervals and their bounds in channel units (pl:4572–4594). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

namespace TubeSetup

variable (T : TubeSetup)

/-- Ratio of the short-scale fluctuation unit to the channel fluctuation unit. -/
noncomputable def shortRatio : ℝ := T.Qs / T.channelQ

/-- Normalized charge assigned to a missed encounter in the short-scale window. -/
noncomputable def missedCharge : ℝ := 4 * T.B₁ * T.shortRatio

/-- All short spans used between box visits, including the end pieces. -/
def shortSpan (n : ℕ) : Prop := (n : ℝ) < (T.K : ℝ) ^ (3 / 4 : ℝ)

/-- Scale inequalities used at the forcing stage. The loss is measured in units of `Q_r`. -/
structure RunScales (T : TubeSetup) (η M : ℝ) : Prop where
  Q_pos : 0 < T.channelQ
  short_pos : 0 < T.shortRatio
  gap_pos : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → 0 < T.Qm n
  gap_sqrt : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → T.gapScale n ≤ Real.sqrt n * T.shortRatio
  PK_ge : 1 ≤ T.PK
  PK_le : T.PK ≤ T.B₁
  loss : 8 * T.B₂ * T.shortRatio ≤ η
  step_small : T.missedCharge ≤ η
  short_error : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → T.shortSpan n → T.PK * T.gapScale n ≤ η
  short_time : ∀ n : ℕ, T.shortSpan n → T.D * (n / (T.K : ℝ)) ≤ η
  long_pay : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → ¬ T.shortSpan n →
    M ≤ T.missedCharge * ((n : ℝ) - 2) - T.PK * T.gapScale n
  no_marks : M < T.missedCharge * T.K - 2 * T.PK * T.gapScale T.K

variable {T} {η M : ℝ}

theorem runs_step_nonneg (h : T.RunScales η M) : 0 ≤ T.missedCharge := by
  unfold missedCharge
  exact mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (h.PK_ge.trans h.PK_le)))
    h.short_pos.le

theorem runs_gapScale_pos (h : T.RunScales η M) {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K) :
    0 < T.gapScale n :=
  div_pos (h.gap_pos n hn hK) h.Q_pos

theorem runs_short_gapScale_le (h : T.RunScales η M) {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K)
    (hs : T.shortSpan n) : T.gapScale n ≤ η :=
  (le_mul_of_one_le_left (T.runs_gapScale_pos h hn hK).le h.PK_ge).trans (h.short_error n hn hK hs)

theorem runs_end_charge (h : T.RunScales η M) {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K)
    {A : ℝ} (hA : -T.PK * T.gapScale n ≤ A) : -η ≤ A + T.missedCharge * ((n : ℝ) - 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ n := by
    conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
    apply Real.sqrt_le_sqrt
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg n)
  have hc := mul_le_mul_of_nonneg_left (h.gap_sqrt n hn hK) (zero_le_one.trans h.PK_ge)
  have hc' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt h.short_pos.le)
    (zero_le_one.trans h.PK_ge)
  have hb := mul_le_mul_of_nonneg_right h.PK_le h.short_pos.le
  have hx := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n : ℝ) - 1 by linarith only [hnR])
  have hy : 0 ≤ T.B₁ * T.shortRatio * ((n : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (h.PK_ge.trans h.PK_le)) h.short_pos.le)
      (sub_nonneg.mpr hnR)
  have hb₀ : 0 ≤ T.B₁ * T.shortRatio := mul_nonneg (zero_le_one.trans (h.PK_ge.trans h.PK_le))
    h.short_pos.le
  have hz := h.step_small
  unfold missedCharge at hz ⊢
  nlinarith only [hA, hc, hc', hb, hx, hy, hb₀, hz]

theorem runs_long_charge (h : T.RunScales η M) {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K)
    (hspan : ¬ T.shortSpan n) {A m : ℝ}
    (hA : -T.PK * T.gapScale n ≤ A) (hm : (n : ℝ) - 2 ≤ m) :
    M ≤ A + T.missedCharge * m := by
  have h₁ := h.long_pay n hn hK hspan
  have h₂ := mul_le_mul_of_nonneg_left hm (T.runs_step_nonneg h)
  linarith only [h₁, h₂, hA]

theorem runs_short_displacement_charge (h : T.RunScales η M)
    {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K) (hspan : T.shortSpan n)
    (hη : 0 < η) {A d m : ℝ} (hm : -1 ≤ m)
    (hA : T.c₁ * d / T.gapScale n - 2 * T.PK * T.gapScale n ≤ A)
    (hd : (M + 3 * η) * η ≤ T.c₁ * d) (hM : 0 ≤ M) :
    M ≤ A + T.missedCharge * m := by
  have hg := T.runs_short_gapScale_le h hn hK hspan
  have hp := h.short_error n hn hK hspan
  have hq := T.runs_gapScale_pos h hn hK
  have hmul := mul_le_mul_of_nonneg_left hg (by linarith only [hM, hη] : 0 ≤ M + 3 * η)
  have hdiv := (le_div_iff₀ hq).2 (hmul.trans hd)
  have hm' := mul_le_mul_of_nonneg_left hm (T.runs_step_nonneg h)
  rw [mul_neg_one] at hm'
  linarith only [hA, hp, hdiv, hm', h.step_small]

theorem runs_short_motion (h : T.RunScales η M)
    {n : ℕ} (hn : 1 ≤ n) (hK : n ≤ T.K) (hspan : T.shortSpan n)
    {d A B : ℝ} (hA : T.c₁ * d / T.gapScale n - T.PK * T.gapScale n ≤ A)
    (hB : A ≤ B) (hBη : 0 ≤ B + η) :
    T.c₁ * d ≤ (B + η) * η := by
  have hq := T.runs_gapScale_pos h hn hK
  have hg := T.runs_short_gapScale_le h hn hK hspan
  have hp := h.short_error n hn hK hspan
  exact ((div_le_iff₀ hq).1 (show T.c₁ * d / T.gapScale n ≤ B + η by linarith only [hA, hB,
    hp])).trans
    (mul_le_mul_of_nonneg_left hg hBη)

end TubeSetup
end FPPCurvature
