/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Scale comparisons for the polynomial corridor lengths of power.tex, lines 722–740. -/

public section

open Filter
open scoped Topology

namespace FPPLattice

theorem powAllContact_log_pos {h : ℝ} (hh : 0 ≤ h) : 0 < Real.log (2 + h) :=
  Real.log_pos (by linarith)

theorem powAllContact_budget_mul {a h : ℝ} (hh : 0 ≤ h) :
    Real.log (2 + h) ^ (-a) * h = h / Real.log (2 + h) ^ a := by
  rw [Real.rpow_neg (powAllContact_log_pos hh).le, div_eq_mul_inv, mul_comm]

private theorem log_tendsto : Tendsto (fun h : ℝ => Real.log (2 + h)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun x : ℝ => show x ≤ 2 + x by linarith) tendsto_id)

private theorem eventually_log_pow_le (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, Real.log (2 + h) ^ a ≤ h ^ δ := by
  have hadd : Tendsto (fun h : ℝ => 2 + h) atTop atTop :=
    tendsto_atTop_mono (fun x : ℝ => show x ≤ 2 + x by linarith) tendsto_id
  have hc : 0 < ((2 : ℝ) ^ δ)⁻¹ := by positivity
  filter_upwards [hadd.eventually ((isLittleO_log_rpow_rpow_atTop a hδ).bound hc),
    eventually_ge_atTop (2 : ℝ)] with h he hh
  have hh0 : 0 ≤ h := by linarith
  have hh' : 0 ≤ 2 + h := by linarith
  have hb : (2 + h) ^ δ ≤ (2 * h) ^ δ :=
    Real.rpow_le_rpow hh' (by linarith) hδ.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh0] at hb
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (powAllContact_log_pos hh0).le a),
    Real.norm_of_nonneg (Real.rpow_nonneg hh' δ)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hb hc.le).trans_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (by positivity : 0 < (2 : ℝ) ^ δ)), one_mul]

theorem powAllContact_eventually_sqrt_le_budget (a : ℝ) :
    ∀ᶠ h : ℝ in atTop, h ^ (1 / 2 : ℝ) ≤ Real.log (2 + h) ^ (-a) * h := by
  filter_upwards [eventually_log_pow_le a (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop (0 : ℝ)] with h hlog hh
  rw [powAllContact_budget_mul hh, le_div_iff₀ (Real.rpow_pos_of_pos (powAllContact_log_pos hh) a)]
  calc
    _ ≤ h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hh _)
    _ = h := by rw [← sq, ← Real.sqrt_eq_rpow, Real.sq_sqrt hh]

theorem powAllContact_budget_tendsto (a : ℝ) :
    Tendsto (fun h : ℝ => Real.log (2 + h) ^ (-a) * h) atTop atTop :=
  tendsto_atTop_mono' _ (powAllContact_eventually_sqrt_le_budget a)
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- The ceiling of the base-two logarithm rounds the search radius upwards. -/
noncomputable def powAllContactIndex (x : ℝ) : ℕ := ⌈x / Real.log 2⌉₊

theorem powAllContact_index_spec {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x ≤ (2 : ℝ) ^ powAllContactIndex x ∧
      (2 : ℝ) ^ powAllContactIndex x < 2 * Real.exp x := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := (div_le_iff₀ hp).mp (Nat.le_ceil (x / Real.log 2))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hp.le)) hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hhi
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, add_comm (Real.log 2),
    Real.log_exp]
  exact ⟨Real.exp_le_exp.mpr (by simpa only [powAllContactIndex, mul_comm] using hlo),
    Real.exp_lt_exp.mpr (by simpa only [powAllContactIndex, mul_comm] using hhi)⟩

theorem powAllContact_eventually_corridor {a ε C D : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hC : 0 < C) (hD : 0 ≤ D) (hsmall : 2 * ε * D < 1) :
    ∀ᶠ h : ℝ in atTop,
      let b := Real.log (2 + h) ^ (-a)
      let L := h ^ ε
      1 ≤ h ∧ 0 < b ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧
        C * (⌈L * h⌉₊ : ℝ) ≤ Real.exp (b * h) := by
  have hs : 0 < 1 - 2 * ε * D := sub_pos.mpr hsmall
  have hpoly := (tendsto_rpow_atTop hs).eventually_ge_atTop C
  have hrad := ((tendsto_exp_div_rpow_atTop (2 * (ε + 1))).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).eventually_ge_atTop (2 * C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), log_tendsto.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hε).eventually_ge_atTop 2, eventually_log_pow_le a hε,
    hpoly, hrad, powAllContact_eventually_sqrt_le_budget a] with h hh hlog hL hlogpow hpoly hrad
      hsqrt
  have hh0 : 0 < h := by linarith
  let L := h ^ ε
  let b := Real.log (2 + h) ^ (-a)
  have hb : 0 < b := Real.rpow_pos_of_pos (powAllContact_log_pos hh0.le) _
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr ha.le)
  change 1 ≤ h ∧ 0 < b ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧
    C * (⌈L * h⌉₊ : ℝ) ≤ Real.exp (b * h)
  refine ⟨hh, hb, hb1, hL, ?_, ?_⟩
  · have hdiv : L / b ≤ h ^ (2 * ε) := by
      dsimp [L, b]
      rw [Real.rpow_neg (powAllContact_log_pos hh0.le).le, div_inv_eq_mul, two_mul,
        Real.rpow_add hh0]
      exact mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hh0.le _)
    calc
      _ ≤ C * (h ^ (2 * ε)) ^ D := by gcongr
      _ ≤ h ^ (1 - 2 * ε * D) * h ^ (2 * ε * D) := by
        rw [← Real.rpow_mul hh0.le]
        exact mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hh0.le _)
      _ = h := by rw [← Real.rpow_add hh0, sub_add_cancel, Real.rpow_one]
  · have hLh : 1 ≤ L * h := by
      nlinarith only [hL, hh, mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hh)]
    have hceil := (Nat.ceil_lt_add_one (by linarith : 0 ≤ L * h)).le
    have hcast : (⌈L * h⌉₊ : ℝ) ≤ 2 * (L * h) := by linarith
    have hpow : (h ^ (1 / 2 : ℝ)) ^ (2 * (ε + 1)) = L * h := by
      rw [← Real.rpow_mul hh0.le, show (1 / 2 : ℝ) * (2 * (ε + 1)) = ε + 1 by ring,
        Real.rpow_add hh0, Real.rpow_one]
    change 2 * C ≤ Real.exp (h ^ (1 / 2 : ℝ)) / (h ^ (1 / 2 : ℝ)) ^ (2 * (ε + 1)) at hrad
    rw [hpow, le_div_iff₀ (by linarith : 0 < L * h)] at hrad
    calc
      _ ≤ C * (2 * (L * h)) := mul_le_mul_of_nonneg_left hcast hC.le
      _ = 2 * C * (L * h) := by ring
      _ ≤ Real.exp (h ^ (1 / 2 : ℝ)) := hrad
      _ ≤ _ := Real.exp_le_exp.mpr hsqrt

theorem powAllContact_tendsto_separation {a ε B : ℝ} (ha : 0 < a) (hB : 1 ≤ B)
    (hsmall : ε * B < a / 2) (R : ℝ → ℕ)
    (hR : ∀ᶠ h : ℝ in atTop, Real.exp (Real.log (2 + h) ^ (-a) * h) ≤ (R h : ℝ)) :
    Tendsto (fun h => (h ^ ε) ^ B / (Real.log (2 + B * R h)) ^ a) atTop (𝓝 0) := by
  have hp : 0 < a / 2 - ε * B := sub_pos.mpr hsmall
  apply squeeze_zero' _ _ (tendsto_rpow_neg_atTop hp)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    exact div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hh ε) B)
      (Real.rpow_nonneg (Real.log_nonneg (by
        have := mul_nonneg (show 0 ≤ B by linarith) (Nat.cast_nonneg (α := ℝ) (R h))
        linarith)) a)
  · filter_upwards [hR, powAllContact_eventually_sqrt_le_budget a, eventually_gt_atTop (0 : ℝ)]
      with h hR hs hh
    have hR' : Real.exp (Real.log (2 + h) ^ (-a) * h) ≤ 2 + B * R h :=
      hR.trans (by nlinarith only [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) (R h))])
    have hlog := Real.log_le_log (Real.exp_pos _) hR'
    rw [Real.log_exp] at hlog
    have hba := Real.rpow_pos_of_pos hh (1 / 2 : ℝ)
    have hden := Real.rpow_le_rpow hba.le (hs.trans hlog) ha.le
    rw [← Real.rpow_mul hh.le, show (1 / 2 : ℝ) * a = a / 2 by ring] at hden
    calc
      _ ≤ (h ^ ε) ^ B / h ^ (a / 2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hh _) hden
      _ = _ := by
        rw [← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
        congr 1
        ring


/-- The integer scale used in the secant estimate. -/
noncomputable def powAllContactScale (ε h : ℝ) : ℕ := ⌊h ^ (ε / 4)⌋₊

theorem powAllContact_eventually_scale {a ε A q M : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hA : 0 < A) (hq : 0 < q) (hM : 0 < M) (s₀ : ℕ) :
    ∀ᶠ h : ℝ in atTop,
      let s := powAllContactScale ε h
      let b := Real.log (2 + h) ^ (-a)
      max 2 s₀ ≤ s ∧ 1 / (s : ℝ) < A ∧
        Real.log (s : ℝ) ^ (-(a + 2)) ≤ b / (100 * M) ∧
        b * h / (⌈h ^ ε * h⌉₊ : ℝ) < q * (1 / (s : ℝ)) ^ 2 := by
  let δ := ε / 8
  let d := δ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hp := tendsto_rpow_atTop hδ
  have hqt := (tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).const_mul_atTop hq
  have hlogt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp log_tendsto
  have hM' : 0 < 100 * M := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ), log_tendsto.eventually_ge_atTop 1,
    hp.eventually_ge_atTop 2, hp.eventually_ge_atTop (max 2 s₀ : ℕ),
    hp.eventually_gt_atTop (1 / A),
    hqt.eventually_gt_atTop 1,
    hlogt.eventually_ge_atTop (100 * M * d ^ (-(a + 2)))] with h hh hlog hpow hs₀ hA' hq' hMbound
  have hh0 : 0 < h := by linarith
  let s := powAllContactScale ε h
  let b := Real.log (2 + h) ^ (-a)
  have hlo : h ^ δ ≤ (s : ℝ) := by
    have hf := Nat.lt_floor_add_one (h ^ (ε / 4))
    change h ^ (ε / 4) < (s : ℝ) + 1 at hf
    have hsq : (h ^ δ) ^ (2 : ℕ) = h ^ (ε / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]
      congr 1
      dsimp [δ]
      ring
    rw [← hsq] at hf
    nlinarith only [hf, hpow]
  have hhi : (s : ℝ) ≤ h ^ (ε / 4) := Nat.floor_le (Real.rpow_nonneg hh0.le _)
  have hs : max 2 s₀ ≤ s := by exact_mod_cast hs₀.trans hlo
  have hspos : 0 < (s : ℝ) := by linarith
  have hlog₂ := powAllContact_log_pos hh0.le
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hspos]
    exact (div_lt_iff₀ hA).mp (hA'.trans_le hlo) |>.trans_eq (mul_comm _ _)
  · have hloglo := Real.log_le_log (Real.rpow_pos_of_pos hh0 _) hlo
    rw [Real.log_rpow hh0] at hloglo
    have hloghi := Real.log_le_log (show 0 < 2 + h by positivity)
      (show 2 + h ≤ h ^ (2 : ℕ) by nlinarith only [hh])
    rw [Real.log_pow] at hloghi
    norm_num at hloghi
    have hdlog : d * Real.log (2 + h) ≤ Real.log (s : ℝ) := by
      have := mul_le_mul_of_nonneg_left hloghi hd.le
      refine this.trans ?_
      rw [show d * (2 * Real.log h) = δ * Real.log h by dsimp [d]; ring]
      exact hloglo
    calc
      _ ≤ (d * Real.log (2 + h)) ^ (-(a + 2)) := by
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hd hlog₂) hdlog (by linarith)
      _ = d ^ (-(a + 2)) * (b / Real.log (2 + h) ^ (2 : ℝ)) := by
        rw [Real.mul_rpow hd.le hlog₂.le, neg_add, Real.rpow_add hlog₂,
          Real.rpow_neg hlog₂.le (2 : ℝ), div_eq_mul_inv]
      _ ≤ b / (100 * M) := by
        have hb : 0 < b := Real.rpow_pos_of_pos hlog₂ _
        change 100 * M * d ^ (-(a + 2)) ≤ Real.log (2 + h) ^ (2 : ℝ) at hMbound
        have hd₀ : d ^ (-(a + 2)) / Real.log (2 + h) ^ (2 : ℝ) ≤ 1 / (100 * M) := by
          apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hlog₂ _) hM').2
          simpa only [mul_comm (d ^ (-(a + 2))), one_mul] using hMbound
        calc
          _ = b * (d ^ (-(a + 2)) / Real.log (2 + h) ^ (2 : ℝ)) := by ring
          _ ≤ b * (1 / (100 * M)) := mul_le_mul_of_nonneg_left hd₀ hb.le
          _ = _ := by ring
  · let ℓ : ℝ := ⌈h ^ ε * h⌉₊
    have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (by linarith)
    have hL : 0 < h ^ ε := Real.rpow_pos_of_pos hh0 _
    have hℓ : h ^ ε * h ≤ ℓ := Nat.le_ceil _
    have hℓpos : 0 < ℓ := (mul_pos hL hh0).trans_le hℓ
    have hbound : b * h / ℓ ≤ 1 / h ^ ε := by
      apply (div_le_div_iff₀ hℓpos hL).mpr
      calc
        b * h * h ^ ε ≤ 1 * h * h ^ ε := by gcongr
        _ = h ^ ε * h := by ring
        _ ≤ 1 * ℓ := by rwa [one_mul]
    refine hbound.trans_lt ?_
    have hsq : (s : ℝ) ^ 2 ≤ h ^ (ε / 2) := calc
      _ ≤ (h ^ (ε / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ hspos.le hhi _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]
        congr 1
        push_cast
        ring
    have he : h ^ (ε / 2) * h ^ (ε / 2) = h ^ ε := by
      rw [← Real.rpow_add hh0, add_halves]
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    apply (div_lt_div_iff₀ hL (sq_pos_of_pos hspos)).mpr
    rw [one_mul]
    refine hsq.trans_lt ?_
    rw [← he, ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq' (Real.rpow_pos_of_pos hh0 _)

end FPPLattice
