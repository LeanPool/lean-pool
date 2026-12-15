/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Uniform asymptotic comparisons for the exponential corridor length in power.tex, lines 172–198.
-/

public section

open Filter
open scoped Topology

namespace FPPLattice

theorem powContact_log_pos {h : ℝ} (hh : 0 ≤ h) : 0 < Real.log (2 + h) :=
  Real.log_pos (by linarith)

private theorem powContact_shift_tendsto : Tendsto (fun h : ℝ => 2 + h) atTop atTop :=
  tendsto_atTop_mono (fun x : ℝ => show x ≤ 2 + x by linarith) tendsto_id

private theorem powContact_log_tendsto : Tendsto (fun h : ℝ => Real.log (2 + h)) atTop atTop :=
  Real.tendsto_log_atTop.comp powContact_shift_tendsto

private theorem powContact_eventually_log_rpow_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, Real.log (2 + h) ^ a ≤ h ^ ε := by
  let c := ((2 : ℝ) ^ ε)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [powContact_shift_tendsto.eventually ((isLittleO_log_rpow_rpow_atTop a hε).bound
    hc),
    eventually_ge_atTop (2 : ℝ)] with h hbound hh
  have hh₀ : 0 ≤ h := by linarith
  have h₂ : 0 ≤ 2 + h := by linarith
  have hnorm : Real.log (2 + h) ^ a ≤ c * (2 + h) ^ ε := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (powContact_log_pos hh₀).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg h₂ _)] using hbound
  refine hnorm.trans ?_
  calc
    _ ≤ c * (2 * h) ^ ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h₂ (by linarith) hε.le) hc.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh₀, ← mul_assoc]
      dsimp [c]
      rw [inv_mul_cancel₀ (by positivity), one_mul]

private theorem powContact_eventually_sqrt_le_budget (a : ℝ) :
    ∀ᶠ h : ℝ in atTop, h ^ (1 / 2 : ℝ) ≤ Real.log (2 + h) ^ (-a) * h := by
  filter_upwards [powContact_eventually_log_rpow_le a (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (0 : ℝ)] with h hlog hh
  have hx := powContact_log_pos hh
  rw [Real.rpow_neg hx.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  calc
    _ ≤ h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hh _)
    _ = h := by rw [← Real.rpow_add' hh (by norm_num), show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]

theorem powContact_budget_tendsto (a : ℝ) :
    Tendsto (fun h : ℝ => Real.log (2 + h) ^ (-a) * h) atTop atTop :=
  tendsto_atTop_mono' _ (powContact_eventually_sqrt_le_budget a)
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- Integer index of the first dyadic radius whose log is at least `t`. -/
@[expose] noncomputable def powContactIndex (t : ℝ) : ℕ := ⌈t / Real.log 2⌉₊

theorem powContact_index_spec {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t ≤ (2 : ℝ) ^ powContactIndex t ∧
      (2 : ℝ) ^ powContactIndex t < 2 * Real.exp t := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := (div_le_iff₀ hlog).mp (Nat.le_ceil (t / Real.log 2))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht hlog.le)) hlog
  rw [add_mul, div_mul_cancel₀ _ hlog.ne', one_mul] at hhi
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, add_comm (Real.log 2),
    Real.log_exp]
  exact ⟨Real.exp_le_exp.mpr (by simpa only [powContactIndex, mul_comm] using hlo),
    Real.exp_lt_exp.mpr (by simpa only [powContactIndex, mul_comm] using hhi)⟩

private theorem powContact_eventually_length_le_rpow {p ε : ℝ} (hp : p < 1) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, Real.exp (Real.log (2 + h) ^ p) ≤ h ^ ε := by
  filter_upwards [
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp powContact_log_tendsto).eventually_ge_atTop (2 / ε),
    eventually_ge_atTop (2 : ℝ)] with h hpow hh
  have hh0 : 0 < h := by linarith
  have hx := powContact_log_pos hh0.le
  have hlog : Real.log (2 + h) ≤ 2 * Real.log h := by
    have hsq : 2 + h ≤ h ^ 2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + 1 by linarith)
      nlinarith only [hm]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) hsq
  apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.rpow_def_of_pos hh0 ε).symm
  change 2 / ε ≤ Real.log (2 + h) ^ (1 - p) at hpow
  have hmul := (div_le_iff₀ hε).mp hpow
  have hmul' := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx.le p)
  rw [mul_right_comm, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one] at hmul'
  linarith only [hmul', mul_le_mul_of_nonneg_left hlog hε.le]

theorem powContact_eventually_corridor {a p C D : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hp₁ : p < 1) (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ h : ℝ in atTop,
      let b := Real.log (2 + h) ^ (-a)
      let L := Real.exp (Real.log (2 + h) ^ p)
      1 ≤ h ∧ 0 < b ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧
        C * (⌈L * h⌉₊ : ℝ) ≤ Real.exp (b * h) := by
  let ε := 1 / (4 * (D + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * ε * D < 1 := by
    dsimp [ε]
    rw [mul_comm 2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hD]
  have hlength : Tendsto (fun h : ℝ => Real.exp (Real.log (2 + h) ^ p)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hp).comp powContact_log_tendsto)
  have hpoly := (tendsto_rpow_atTop (sub_pos.mpr hsmall)).eventually_ge_atTop C
  have hrad := ((tendsto_exp_div_rpow_atTop (2 * (ε + 1))).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).eventually_ge_atTop (2 * C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), powContact_log_tendsto.eventually_ge_atTop 1,
    powContact_eventually_length_le_rpow hp₁ hε, hlength.eventually_ge_atTop 2,
    powContact_eventually_log_rpow_le a hε, hpoly, hrad, powContact_eventually_sqrt_le_budget a]
    with h hh hlog hLp hL hlogp hpoly hrad hsqrt
  let b := Real.log (2 + h) ^ (-a)
  let L := Real.exp (Real.log (2 + h) ^ p)
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hb : 0 < b := Real.rpow_pos_of_pos (powContact_log_pos hh₀.le) _
  have hb₁ : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr ha.le)
  change 1 ≤ h ∧ 0 < b ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧
    C * (⌈L * h⌉₊ : ℝ) ≤ Real.exp (b * h)
  refine ⟨hh, hb, hb₁, hL, ?_, ?_⟩
  · have hdiv : L / b ≤ h ^ (2 * ε) := by
      dsimp only [b]
      rw [Real.rpow_neg (powContact_log_pos hh₀.le).le, div_inv_eq_mul, two_mul,
        Real.rpow_add hh₀]
      exact mul_le_mul hLp hlogp (Real.rpow_nonneg (powContact_log_pos hh₀.le).le _) (by positivity)
    calc
      _ ≤ C * h ^ (2 * ε * D) := by
        rw [Real.rpow_mul hh₀.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg (Real.exp_nonneg _) hb.le) hdiv hD) hC.le
      _ ≤ h ^ (1 - 2 * ε * D) * h ^ (2 * ε * D) :=
        mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hh₀.le _)
      _ = h := by rw [← Real.rpow_add hh₀, sub_add_cancel, Real.rpow_one]
  · have hLh : 1 ≤ L * h := by
      exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1 : ℝ) ≤ 2).trans hL) hh
    have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hLh)).le
    have hpow : (h ^ (1 / 2 : ℝ)) ^ (2 * (ε + 1)) = h ^ ε * h := by
      rw [← Real.rpow_mul hh₀.le, show (1 / 2 : ℝ) * (2 * (ε + 1)) = ε + 1 by ring,
        Real.rpow_add hh₀, Real.rpow_one]
    change 2 * C ≤ Real.exp (h ^ (1 / 2 : ℝ)) / (h ^ (1 / 2 : ℝ)) ^ (2 * (ε + 1)) at hrad
    rw [hpow, le_div_iff₀ (by positivity : 0 < h ^ ε * h)] at hrad
    calc
      _ ≤ C * (2 * (L * h)) := mul_le_mul_of_nonneg_left (by linarith only [hceil, hLh]) hC.le
      _ = (2 * C) * (L * h) := by ring
      _ ≤ (2 * C) * (h ^ ε * h) := by gcongr
      _ ≤ Real.exp (h ^ (1 / 2 : ℝ)) := hrad
      _ ≤ _ := Real.exp_le_exp.mpr hsqrt

theorem powContact_tendsto_separation {a p B : ℝ} (ha : 0 < a) (hp : p < 1) (hB : 1 ≤ B)
    (R : ℝ → ℕ)
    (hR : ∀ᶠ h : ℝ in atTop, Real.exp (Real.log (2 + h) ^ (-a) * h) ≤ (R h : ℝ)) :
    Tendsto (fun h => (Real.exp (Real.log (2 + h) ^ p)) ^ B / (Real.log (2 + B * R h)) ^ a)
      atTop (𝓝 0) := by
  let ε := a / (4 * B)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ε * B < a / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_pos ha hB₀]
  have hgap : 0 < a / 2 - ε * B := sub_pos.mpr hsmall
  apply squeeze_zero' _ _ (tendsto_rpow_neg_atTop hgap)
  · exact Eventually.of_forall fun h =>
      div_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _) (Real.rpow_nonneg
        (Real.log_nonneg (by nlinarith only [mul_nonneg hB₀.le (Nat.cast_nonneg (α := ℝ) (R h))]))
          _)
  · filter_upwards [hR, powContact_eventually_sqrt_le_budget a,
      powContact_eventually_length_le_rpow hp hε, eventually_gt_atTop (0 : ℝ)] with h hR hs hL hh
    have hR' : Real.exp (Real.log (2 + h) ^ (-a) * h) ≤ 2 + B * R h :=
      hR.trans (by nlinarith only [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) (R h))])
    have hlog := Real.log_le_log (Real.exp_pos _) hR'
    rw [Real.log_exp] at hlog
    have hsq := Real.rpow_pos_of_pos hh (1 / 2 : ℝ)
    have hden := Real.rpow_le_rpow hsq.le (hs.trans hlog) ha.le
    rw [← Real.rpow_mul hh.le, show (1 / 2 : ℝ) * a = a / 2 by ring] at hden
    calc
      _ ≤ (h ^ ε) ^ B / h ^ (a / 2) := div_le_div₀
        (Real.rpow_nonneg (Real.rpow_nonneg hh.le _) _)
        (Real.rpow_le_rpow (Real.exp_nonneg _) hL hB₀.le)
        (Real.rpow_pos_of_pos hh _) hden
      _ = _ := by rw [← Real.rpow_mul hh.le, ← Real.rpow_sub hh, neg_sub]

theorem powContact_eventually_secant_window {a A p M d₀ m q : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hp : a * A < p) (hM : 1 ≤ M)
    (hd₀ : 0 < d₀) (hm : 0 < m) (hq : 0 < q) :
    ∀ᶠ h : ℝ in atTop,
      let b := Real.log (2 + h) ^ (-a)
      let L := Real.exp (Real.log (2 + h) ^ p)
      let d := b / (100 * M)
      let u := Real.exp (-(d ^ (-A)))
      0 < d ∧ d < d₀ ∧ u < m / 2 ∧ L⁻¹ < q * u ^ 2 := by
  let K := 100 * M
  have hK : 0 < K := by dsimp [K]; linarith
  have haA : 0 < a * A := mul_pos ha hA
  have hp₀ : 0 < p := haA.trans hp
  have hd := ((tendsto_rpow_neg_atTop ha).comp powContact_log_tendsto).div_const K
  rw [zero_div] at hd
  have hsmall := (tendsto_order.1 hd).2 d₀ hd₀
  have hdecay := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (((tendsto_rpow_atTop haA).comp powContact_log_tendsto).const_mul_atTop
      (Real.rpow_pos_of_pos hK A)))
  have hu := (tendsto_order.1 hdecay).2 (m / 2) (by positivity)
  have hrat := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    powContact_log_tendsto).eventually_ge_atTop
    (4 * K ^ A)
  have hgrow := ((tendsto_rpow_atTop hp₀).comp powContact_log_tendsto).eventually_gt_atTop
    (-(2 * Real.log q))
  filter_upwards [hsmall, hu, hrat, hgrow, eventually_ge_atTop (0 : ℝ)]
    with h hd' hu' hrat' hgrow' hh
  let x := Real.log (2 + h)
  let d := x ^ (-a) / K
  change d < d₀ at hd'
  have hx : 0 < x := powContact_log_pos hh
  have hdp : 0 < d := div_pos (Real.rpow_pos_of_pos hx _) hK
  have heq : d ^ (-A) = K ^ A * x ^ (a * A) := by
    dsimp only [d]
    rw [Real.div_rpow (Real.rpow_nonneg hx.le _) hK.le, ← Real.rpow_mul hx.le,
      neg_mul_neg, Real.rpow_neg hK.le, div_inv_eq_mul, mul_comm]
  change 0 < d ∧ d < d₀ ∧ Real.exp (-(d ^ (-A))) < m / 2 ∧
    (Real.exp (x ^ p))⁻¹ < q * Real.exp (-(d ^ (-A))) ^ 2
  refine ⟨hdp, hd', ?_, ?_⟩
  · rw [heq]
    exact hu'
  · change 4 * K ^ A ≤ x ^ (p - a * A) at hrat'
    change -(2 * Real.log q) < x ^ p at hgrow'
    have hmul := mul_le_mul_of_nonneg_right hrat' (Real.rpow_nonneg hx.le (a * A))
    rw [← Real.rpow_add hx, sub_add_cancel, mul_assoc, ← heq] at hmul
    rw [← Real.exp_neg, sq, ← Real.exp_add, ← Real.exp_log hq, ← Real.exp_add,
      Real.exp_lt_exp]
    linarith only [hmul, hgrow']

end FPPLattice
