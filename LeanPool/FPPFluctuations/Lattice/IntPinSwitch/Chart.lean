/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import Mathlib.Analysis.Convex.Deriv
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Chord
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale, derivative and slope-gap estimates for a bounded displacement of the pin. -/

public section

open CurvatureVariance Filter Set
open scoped Topology

namespace FPPLattice

theorem int_pin_duration_bounds {h : ℚ} (h₁ : 1 ≤ h) (h₂ : h ≤ 2) (n : ℕ) :
    n ≤ intDuration h n ∧ (intDuration h n : ℝ) ≤ 2 * n := by
  have ha : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h₁
  have hb : (h : ℝ) ≤ 2 := by exact_mod_cast h₂
  have hf : (n : ℤ) ≤ ⌊(h : ℝ) * n⌋ := by
    exact Int.le_floor.mpr (by simpa only [Int.cast_natCast, one_mul] using
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n))
  exact ⟨(by simpa only [intDuration, Int.toNat_natCast] using Int.toNat_le_toNat hf),
    (intPoint_duration_bounds (zero_lt_one.trans_le ha) n).1.trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n))⟩

theorem int_pin_eventually_q_lower (μ : PtNorm 1) {C : ℝ}
    (hC : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ (5 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → (n : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ n t := by
  have hp := (tendsto_rpow_atTop (show 0 < (1 / 10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp.eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)] with n hCn hn t ht
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let R : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
  let u : ℝ := (n : ℝ) ^ (-(4 / 5) : ℝ)
  have he : R ^ 2 / n = u := by
    dsimp [R, u]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_sub_one hn₀.ne']
    norm_num
  have hu : 0 < u := Real.rpow_pos_of_pos hn₀ _
  have hu' : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  refine int_le_scaleR_of_mul_secondDiff_le μ hn₀ t (R := R) (Real.rpow_pos_of_pos hn₀ _) ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hC t (ht.trans (by norm_num)) u hu hu') hn₀.le).trans ?_
  have hpow : u ^ (5 / 4 : ℝ) = (n : ℝ)⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_mul hn₀.le]
    norm_num [Real.rpow_neg_one]
  rw [hpow, ← mul_assoc, mul_comm (n : ℝ) C, mul_assoc, mul_inv_cancel₀ hn₀.ne', mul_one]
  exact hCn

theorem int_pin_deriv_support (μ : PtNorm 1) {t : ℝ}
    (ht : DifferentiableAt ℝ (slopeCost μ) t) (s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hst ht
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · simp
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) hts ht
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

theorem int_pin_tilt_error (μ : PtNorm 1) {n t γ : ℝ} (hn : 0 < n) (hγ : |γ| ≤ 1)
    (ht : DifferentiableAt ℝ (slopeCost μ) t) :
    let q := scaleR μ n t
    |symmSecant μ t (q ^ 2 / n) + γ / q - deriv (slopeCost μ) t| ≤ 2 / q := by
  obtain ⟨hq, hqeq⟩ := scaleR_spec μ hn t
  dsimp only
  let q := scaleR μ n t
  have hdiff : secondDiff μ t (q ^ 2 / n) = q / n := (eq_div_iff hn.ne').2 (by
    rw [mul_comm]
    exact hqeq)
  have h := abs_symmSecant_sub_le μ (div_pos (pow_pos hq 2) hn) (int_pin_deriv_support μ ht)
  rw [hdiff] at h
  have he : (q / n) / (q ^ 2 / n) = 1 / q := by field_simp
  rw [he] at h
  have hg : |γ / q| ≤ 1 / q := by rw [abs_div, abs_of_pos hq]; gcongr
  rw [show (2 : ℝ) / q = 1 / q + 1 / q by ring, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h hg)

theorem int_pin_eventually_le_log_neg {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN : ∀ j, n j ≤ N j ∧ (N j : ℝ) ≤ 2 * n j) {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∀ᶠ j in atTop, A * (n j : ℝ) ^ (-d) ≤ (Real.log (N j)) ^ (-50 : ℝ) := by
  let x (j : ℕ) := (n j : ℝ)
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ho := (isLittleO_log_rpow_rpow_atTop 50 hd).bound
    (show 0 < (1 / ((|A| + 1) * (2 : ℝ) ^ (50 : ℝ))) by positivity)
  filter_upwards [hx.eventually ho, hx.eventually_ge_atTop 2] with j hj hj₂
  have hj₀ : 0 < x j := by linarith
  have hN₁ : (1 : ℝ) < N j := lt_of_lt_of_le (by linarith) (by exact_mod_cast (hN j).1)
  have hN₀ : (0 : ℝ) < N j := zero_lt_one.trans hN₁
  have hlog := Real.log_pos hN₁
  have hlx : 0 < Real.log (x j) := Real.log_pos (by linarith)
  have hlogle : Real.log (N j) ≤ 2 * Real.log (x j) := by
    calc
      _ ≤ Real.log (x j ^ 2) := Real.log_le_log hN₀
        ((hN j).2.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hj₂ hj₀.le))
      _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]
  have hs := Real.rpow_le_rpow hlog.le hlogle (by norm_num : (0 : ℝ) ≤ 50)
  rw [Real.mul_rpow (by norm_num) hlx.le] at hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hj₀.le _)] at hj
  rw [Real.rpow_neg hj₀.le, Real.rpow_neg hlog.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hj₀ _) (Real.rpow_pos_of_pos hlog _)]
  have hA : A ≤ |A| + 1 := by linarith only [le_abs_self A]
  have hA' : 0 ≤ |A| + 1 := by positivity
  calc
    _ ≤ (|A| + 1) * Real.log (N j) ^ (50 : ℝ) :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hlog.le _)
    _ ≤ (|A| + 1) * ((2 : ℝ) ^ (50 : ℝ) * Real.log (x j) ^ (50 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs hA'
    _ ≤ _ := by
      rw [← mul_assoc, ← le_div_iff₀' (by positivity : 0 < (|A| + 1) * (2 : ℝ) ^ (50 : ℝ)),
        div_eq_inv_mul, ← one_div]
      simpa only [one_mul] using hj


theorem int_pin_width_ratio_le {x q C ξ : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (hupper : q ≤ C * x ^ (1 / 2 - ξ : ℝ)) :
    q ^ 2 / x ≤ C ^ 2 * x ^ (-(2 * ξ)) := by
  calc
    _ ≤ (C * x ^ (1 / 2 - ξ : ℝ)) ^ 2 / x :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hupper 2) hx.le
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, mul_div_assoc, ← Real.rpow_sub_one hx.ne']
      congr 2
      push_cast
      ring

theorem int_pin_eventually_chart (μ : PtNorm 1) {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hN : ∀ j, n j ≤ N j ∧ (N j : ℝ) ≤ 2 * n j)
    (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) {γ : ℝ} (hγ : |γ| ≤ 1)
    {C ξ A κ K : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (hκ : 0 < κ) (hK : 0 < K)
    (hupper : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s t ≤ C * s ^ (1 / 2 - ξ : ℝ))
    (hlower : ∀ᶠ j in atTop, (n j : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ (n j) (t j))
    (hdiff : ∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t)
    (hholder : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ A * |s - t| ^ (1 / 4 : ℝ))
    (hgap : ∀ t : ℝ, |t| ≤ 1 → |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 5 * κ) :
    ∀ᶠ j in atTop,
      let q := scaleR μ (n j) (t j)
      let u := q ^ 2 / (n j : ℝ)
      let p := symmSecant μ (t j) u + γ / q
      K * u ≤ 1 / 2 ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        ∀ z : ℝ, |z - t j| ≤ K * u →
          |deriv (slopeCost μ) z - p| ≤ (Real.log (N j)) ^ (-50 : ℝ) := by
  let d := min (1 / 10 : ℝ) (ξ / 2)
  let B := A * (K * C ^ 2) ^ (1 / 4 : ℝ)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hx : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hw : Tendsto (fun j => (K * C ^ 2) * (n j : ℝ) ^ (-(2 * ξ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds (x := K * C ^ 2) |>.mul
      ((tendsto_rpow_neg_atTop (show 0 < 2 * ξ by positivity)).comp hx)
  have htilt : Tendsto (fun j => 2 * (n j : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds (x := (2 : ℝ)) |>.mul
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 10 : ℝ) by norm_num)).comp hx)
  filter_upwards [hlower, hx.eventually_ge_atTop 1, hw.eventually_lt_const (by norm_num : (0 : ℝ) <
    1 / 2),
    htilt.eventually_lt_const hκ, int_pin_eventually_le_log_neg hn hN hd (B + 2)]
    with j hq hxj hwj hpj hlog
  let x : ℝ := n j
  let q := scaleR μ x (t j)
  let u := q ^ 2 / x
  let p := symmSecant μ (t j) u + γ / q
  have hx₀ : 0 < x := zero_lt_one.trans_le hxj
  have hq₀ : 0 < q := (Real.rpow_pos_of_pos hx₀ _).trans_le hq
  have hu : 0 ≤ u := by positivity
  have hKu : K * u ≤ (K * C ^ 2) * x ^ (-(2 * ξ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (int_pin_width_ratio_le hx₀ hq₀.le (hupper _ (ht j) _ hxj))
      hK.le
  have hKu' : K * u ≤ 1 / 2 := hKu.trans hwj.le
  have hdt := hdiff (t j) ((ht j).trans (by norm_num))
  have hpt : |p - deriv (slopeCost μ) (t j)| ≤ 2 * x ^ (-(1 / 10 : ℝ)) := by
    refine (int_pin_tilt_error μ hx₀ hγ hdt).trans ?_
    rw [Real.rpow_neg hx₀.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hx₀ _) hq
  change K * u ≤ 1 / 2 ∧ |p| ≤ _ ∧ _
  refine ⟨hKu', ?_, fun z hz => ?_⟩
  · have hh := abs_sub_abs_le_abs_sub p (deriv (slopeCost μ) (t j))
    linarith only [hh, hpt, hpj, hgap (t j) (ht j)]
  · have hz' : |z| ≤ 2 := by
      have hh := abs_add_le (z - t j) (t j)
      rw [sub_add_cancel] at hh
      linarith only [hh, hz, hKu', ht j]
    have hht := hholder z (abs_le.mp hz') (t j) (abs_le.mp ((ht j).trans (by norm_num)))
    have hh : |deriv (slopeCost μ) z - deriv (slopeCost μ) (t j)| ≤ B * x ^ (-d) := by
      refine hht.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hz.trans hKu) (by norm_num)) hA.le).trans ?_)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le,
        ← mul_assoc,
        show -(2 * ξ) * (1 / 4 : ℝ) = -(ξ / 2) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxj (neg_le_neg (min_le_right _ _))) (by positivity)
    have hh' : |p - deriv (slopeCost μ) (t j)| ≤ 2 * x ^ (-d) :=
      hpt.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxj (neg_le_neg (min_le_left _ _))) (by norm_num))
    calc
      _ ≤ |deriv (slopeCost μ) z - deriv (slopeCost μ) (t j)| +
          |p - deriv (slopeCost μ) (t j)| := by
        simpa only [sub_add_sub_cancel, abs_sub_comm p] using
          abs_add_le (deriv (slopeCost μ) z - deriv (slopeCost μ) (t j))
            (deriv (slopeCost μ) (t j) - p)
      _ ≤ (B + 2) * x ^ (-d) := by rw [add_mul]; exact add_le_add hh hh'
      _ ≤ _ := hlog


theorem int_pin_fill_ratio :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 20 : ℝ) / n) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (show 0 < (19 / 20 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (n : ℝ) ^ (-(19 / 20) : ℝ) = _
  rw [← Real.rpow_sub_one (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  congr 1
  norm_num

theorem int_pin_fill_deriv (μ : PtNorm 1) {A : ℝ} (hA : 0 < A)
    (hholder : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ A * |s - t| ^ (1 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ (n : ℝ) ^ (1 / 20 : ℝ) / (2 * n) →
      |deriv (slopeCost μ) (0 + u) - deriv (slopeCost μ) 0| ≤
        (Real.log n) ^ (-50 : ℝ) := by
  have hlog := int_pin_eventually_le_log_neg (N := id) (n := id) tendsto_id
    (fun j => ⟨le_rfl, by dsimp; linarith only [Nat.cast_nonneg (α := ℝ) j]⟩)
    (show 0 < (19 / 80 : ℝ) by norm_num) A
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hn hn₁ u hu
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hn'
  have hu' : |u| ≤ (n : ℝ) ^ (-(19 / 20) : ℝ) := by
    refine hu.trans ?_
    rw [show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hn₀.ne']
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn₀.le _) hn₀ (by linarith)
  have hu'' : |u| ≤ 2 := hu'.trans
    ((Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)).trans (by norm_num))
  rw [zero_add]
  refine (hholder u (abs_le.mp hu'') 0 (by norm_num)).trans ?_
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hu' (by norm_num : (0 : ℝ) ≤ 1 / 4)) hA.le).trans ?_
  rw [← Real.rpow_mul hn₀.le, show -(19 / 20 : ℝ) * (1 / 4) = -(19 / 80) by norm_num]
  exact hn

end FPPLattice
