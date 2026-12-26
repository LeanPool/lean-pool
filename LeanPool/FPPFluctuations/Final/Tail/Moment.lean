/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Tail bounds from exponential moments over chains of steps -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Final

/-- Markov with `k = ⌊δu^{3/2}⌋` (l.810–812), pure. -/
theorem measure_gt_le_of_moment_steps : ∀ θ C₀ C₂ K L₀ : ℝ, 0 < θ → 0 < C₂ →
    ∃ c u₀ : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → ℝ) (s : ℝ), 1 ≤ s → AEMeasurable Y P → (∀ ω, |Y ω| ≤ K * s) →
      (∀ k : ℕ, 1 ≤ k → L₀ ≤ s / k →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |Y ω| / (C₂ * (s / k) ^ ((1 : ℝ) / 3)))) ∂P ≤
          ENNReal.ofReal (C₀ ^ k)) →
      ∀ u : ℝ, u₀ ≤ u → P {ω | u * s ^ ((1 : ℝ) / 3) < |Y ω|} ≤
        ENNReal.ofReal (Real.exp (-(c * u ^ ((3 : ℝ) / 2)))) := by
  intro θ C₀ C₂ K L₀ hθ hC₂
  -- The prescribed moment hypothesis allows any real C₀.
  let B := max |C₀| 1
  let H := max L₀ 1
  let J := max K 1
  have hB : 1 ≤ B := le_max_right _ _
  have hH : 1 ≤ H := le_max_right _ _
  have hJ : 1 ≤ J := le_max_right _ _
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  -- The step-count coefficient is a³. Its cube root controls the Markov exponent.
  let a := min 1 (min (1 / (H * J ^ ((3 : ℝ) / 2))) (θ / (4 * C₂ * (Real.log B + 1))))
  have ha : 0 < a := by
    refine lt_min zero_lt_one (lt_min (one_div_pos.mpr ?_) (div_pos hθ ?_))
    · exact mul_pos (zero_lt_one.trans_le hH) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hJ) _)
    · positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha32 : a ^ 3 ≤ a ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha1)]
  have ha3 : a ^ 3 ≤ a := ha32.trans (by
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1)])
  have hscale : a ^ 3 * (H * J ^ ((3 : ℝ) / 2)) ≤ 1 := by
    apply (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hH)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hJ) _))).mp
    exact ha3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrate : a ^ 3 * Real.log B ≤ θ * a / (4 * C₂) := by
    have haθ : a * (4 * C₂ * (Real.log B + 1)) ≤ θ :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have h₁ : a ^ 3 * Real.log B ≤ a ^ 2 * Real.log B := by
      exact mul_le_mul_of_nonneg_right ha32 hlog
    have h₂ : a ^ 2 * Real.log B ≤ a ^ 2 * (Real.log B + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg a)
    exact h₁.trans (h₂.trans ((le_div_iff₀ (by positivity)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right haθ ha.le])))
  refine ⟨θ * a / (4 * C₂), max 1 (2 / a ^ 3), by positivity, ?_⟩
  intro Ω _ P _ Y s hs hY hbound hmom u hu
  let E := {ω | u * s ^ ((1 : ℝ) / 3) < |Y ω|}
  change P E ≤ _
  by_cases he : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
    exact zero_le
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hcut : u ≤ J * s ^ ((2 : ℝ) / 3) := by
    obtain ⟨ω, hω⟩ := he
    have h := (show u * s ^ ((1 : ℝ) / 3) < |Y ω| from hω).le.trans
      ((hbound ω).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) hs0.le))
    calc
      u ≤ (J * s) / s ^ ((1 : ℝ) / 3) := (le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)).mpr h
      _ = J * s ^ ((2 : ℝ) / 3) := by
        rw [mul_div_assoc, show (2 : ℝ) / 3 = 1 - 1 / 3 by norm_num,
          Real.rpow_sub hs0, Real.rpow_one]
  let v := u ^ ((3 : ℝ) / 2)
  have hv : 0 < v := Real.rpow_pos_of_pos hu0 _
  have huv : u ≤ v := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 3 / 2 by norm_num))
  have hvcut : v ≤ J ^ ((3 : ℝ) / 2) * s := by
    have h := Real.rpow_le_rpow hu0.le hcut (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rw [Real.mul_rpow (zero_lt_one.trans_le hJ).le (Real.rpow_nonneg hs0.le _),
      ← Real.rpow_mul hs0.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one] at h
    exact h
  let k := ⌊a ^ 3 * v⌋₊
  have hkU : (k : ℝ) ≤ a ^ 3 * v := Nat.floor_le (by positivity)
  have h₂ : 2 ≤ a ^ 3 * v := by
    have h := (div_le_iff₀ (pow_pos ha 3)).mp (((le_max_right 1 _).trans hu).trans huv)
    simpa only [mul_comm] using h
  have hkL : a ^ 3 * v / 2 ≤ (k : ℝ) := by
    linarith only [h₂, Nat.lt_floor_add_one (a ^ 3 * v)]
  have hk1 : 1 ≤ k := (Nat.le_floor_iff' Nat.one_ne_zero).2 (by
    rw [Nat.cast_one]
    linarith only [h₂])
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkstep : H ≤ s / k := by
    apply (le_div_iff₀ hk0).mpr
    calc
      H * k ≤ H * (a ^ 3 * v) := mul_le_mul_of_nonneg_left hkU (zero_le_one.trans hH)
      _ ≤ H * (a ^ 3 * (J ^ ((3 : ℝ) / 2) * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvcut (pow_nonneg ha.le 3))
          (zero_le_one.trans hH)
      _ = (a ^ 3 * (H * J ^ ((3 : ℝ) / 2))) * s := by ring
      _ ≤ s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale hs0.le
  have hkroot : (a / 2) * u ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := by
    have hx : 0 ≤ a / 2 * u ^ ((1 : ℝ) / 2) := by positivity
    have hxk : (a / 2 * u ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) ≤ (k : ℝ) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le _), ← Real.rpow_mul hu0.le,
        show (1 : ℝ) / 2 * 3 = 3 / 2 by norm_num, Real.rpow_ofNat]
      change (a / 2) ^ 3 * v ≤ _
      linarith only [hkL, mul_nonneg (pow_nonneg ha.le 3) hv.le]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hxk
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rwa [← Real.rpow_mul hx, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  let D := C₂ * (s / k) ^ ((1 : ℝ) / 3)
  have hD : 0 < D := mul_pos hC₂ (Real.rpow_pos_of_pos (div_pos hs0 hk0) _)
  let t := θ * (u * s ^ ((1 : ℝ) / 3)) / D
  have ht : t = θ * u * (k : ℝ) ^ ((1 : ℝ) / 3) / C₂ := by
    dsimp [t, D]
    rw [Real.div_rpow hs0.le hk0.le]
    field_simp [(Real.rpow_pos_of_pos hs0 ((1 : ℝ) / 3)).ne',
      (Real.rpow_pos_of_pos hk0 ((1 : ℝ) / 3)).ne', hC₂.ne']
  have hdecay : (k : ℝ) * Real.log B - t ≤ -(θ * a / (4 * C₂) * v) := by
    have h₁ := (mul_le_mul_of_nonneg_right hkU hlog).trans (by
      calc
        a ^ 3 * v * Real.log B = (a ^ 3 * Real.log B) * v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrate hv.le)
    have h₂ : θ * a / (2 * C₂) * v ≤ t := by
      rw [ht]
      have h := mul_le_mul_of_nonneg_left hkroot (mul_nonneg hθ.le hu0.le)
      have huv' : u * u ^ ((1 : ℝ) / 2) = v := by
        dsimp [v]
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      calc
        θ * a / (2 * C₂) * v = θ * u * (a / 2 * u ^ ((1 : ℝ) / 2)) / C₂ := by
          rw [← huv']
          ring
        _ ≤ _ := div_le_div_of_nonneg_right h hC₂.le
    have heq : θ * a / (2 * C₂) * v = 2 * (θ * a / (4 * C₂) * v) := by ring
    linarith only [h₁, h₂, heq]
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (θ * |Y ω| / D))) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (((continuous_abs.measurable.comp_aemeasurable hY).const_mul θ).div_const D)).ennreal_ofReal
  calc
    P E ≤ P {ω | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (θ * |Y ω| / D))} := by
      apply measure_mono
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show u * s ^ ((1 : ℝ) / 3) < |Y ω|
          from hω).le hθ.le) hD.le))
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |Y ω| / D)) ∂P) / ENNReal.ofReal (Real.exp t) :=
      meas_ge_le_lintegral_div hf (by positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ^ k) / ENNReal.ofReal (Real.exp t) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_left
      refine (hmom k hk1 ((le_max_left L₀ 1).trans hkstep)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      calc
        C₀ ^ k ≤ |C₀ ^ k| := le_abs_self _
        _ = |C₀| ^ k := abs_pow _ _
        _ ≤ B ^ k := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
    _ = ENNReal.ofReal (Real.exp ((k : ℝ) * Real.log B - t)) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_sub, Real.exp_natCast_mul,
        Real.exp_log (zero_lt_one.trans_le hB)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdecay)

end FPPFluctuations.Final
