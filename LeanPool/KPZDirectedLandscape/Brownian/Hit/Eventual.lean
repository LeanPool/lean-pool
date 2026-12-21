/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Brownian.Hit.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Moments.Variance

/-! Continuity from below and Gaussian concentration give the eventual lower hitting law. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem map_gaussian_div_horizon (m : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (gaussianReal (m * T) (2 * T)).map (fun x : ℝ => x / T) = gaussianReal m (2 / T) := by
  have hid : HasLaw (fun x : ℝ => x) (gaussianReal (m * T) (2 * T))
      (gaussianReal (m * T) (2 * T)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ht : (T : ℝ) ≠ 0 := (show (0 : ℝ) < T from hT).ne'
  have hm : m * (T : ℝ) / T = m := mul_div_cancel_right₀ _ ht
  have hv : (2 * T : ℝ≥0) / NNReal.mk ((T : ℝ) ^ 2) (sq_nonneg _) = 2 / T := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_mk]
    field_simp
  have hd := (gaussianReal_div_const hid T).map_eq
  rw [hm, hv] at hd
  exact hd

private theorem gaussian_deviation_le (m : ℝ) (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    gaussianReal m v {x | r ≤ |x - m|} ≤ ENNReal.ofReal ((v : ℝ) / r ^ 2) := by
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  simpa only [integral_id_gaussianReal, variance_fun_id_gaussianReal] using
    (meas_ge_le_variance_div_sq hL hr)

private theorem gaussian_upper_compl_limit {m u : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => gaussianReal (-m * (n : ℝ)) (2 * (n : ℝ≥0)) (Ici (-u)))
      atTop (𝓝 0) := by
  let r := m / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 / (n : ℝ)) / r ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).div_const (r ^ 2)
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  obtain ⟨N, hN⟩ := exists_nat_ge (u / r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn₁ : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn₁)
    have hnn : 0 < (n : ℝ≥0) := by exact_mod_cast (show 0 < n from hn₁)
    have hu : u ≤ r * (n : ℝ) := by
      have hh : u / r ≤ (n : ℝ) := hN.trans (by exact_mod_cast hnN)
      exact (div_le_iff₀ hr).mp hh |>.trans_eq (mul_comm _ _)
    have pre : (fun x : ℝ => x / n) ⁻¹' Ici (-u / n) = Ici (-u) := by
      ext x
      exact div_le_div_iff_of_pos_right hn'
    have hmap := map_gaussian_div_horizon (-m) hnn
    simp only [NNReal.coe_natCast] at hmap
    have hdiv : Measurable (fun x : ℝ => x / n) := measurable_id.div_const _
    have hh := congrArg (fun μ : Measure ℝ => μ (Ici (-u / n))) hmap
    change (Measure.map _ _) _ = _ at hh
    rw [Measure.map_apply hdiv measurableSet_Ici, pre] at hh
    rw [hh]
    have hsubset : Ici (-u / (n : ℝ)) ⊆ {x | r ≤ |x - (-m)|} := by
      intro x hx
      have hx' : -u / (n : ℝ) ≤ x := hx
      have hru : -r ≤ -u / (n : ℝ) := (le_div_iff₀ hn').2 (by linarith)
      change r ≤ |x - -m|
      have hxr := hru.trans hx'
      exact (show r ≤ x - -m by dsimp [r] at *; linarith).trans (le_abs_self _)
    simpa only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast] using
      (measure_mono hsubset).trans (gaussian_deviation_le (-m) (2 / (n : ℝ≥0)) hr)

private theorem gaussian_lower_limit {m u : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => gaussianReal (m * (n : ℝ)) (2 * (n : ℝ≥0)) (Iic (-u)))
      atTop (𝓝 0) := by
  have h := gaussian_upper_compl_limit (u := -u) hm
  apply h.congr'
  filter_upwards with n
  let μ := gaussianReal (-m * (n : ℝ)) (2 * (n : ℝ≥0))
  have hmap := (gaussianReal_neg (μ := -m * (n : ℝ)) (v := 2 * (n : ℝ≥0))
    (X := fun x : ℝ => x) (P := μ) ⟨measurable_id.aemeasurable, Measure.map_id⟩).map_eq
  simp only [neg_mul, neg_neg] at hmap
  have hneg : Measurable (fun x : ℝ => -x) := measurable_id.neg
  change Measure.map (fun x : ℝ => -x) μ = _ at hmap
  rw [← hmap, Measure.map_apply hneg measurableSet_Iic]
  have he : (fun x : ℝ => -x) ⁻¹' Iic (-u) = Ici (- -u) := by
    ext x
    change -x ≤ -u ↔ - -u ≤ x
    rw [neg_neg, neg_le_neg_iff]
  rw [he]

theorem measure_hits_lower_eq {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (hm : 0 < m) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) {f | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -u} =
      ENNReal.ofReal (Real.exp (-(m * u))) := by
  let H (n : ℕ) : Set C(ℝ, ℝ) :=
    {f | ∃ t ∈ Icc (0 : ℝ) (n : ℝ), f (s + t) - f s ≤ -u}
  have hmono : Monotone H := by
    intro n k hnk f hf
    obtain ⟨t, ht, h⟩ := hf
    exact ⟨t, ⟨ht.1, ht.2.trans (by exact_mod_cast hnk)⟩, h⟩
  have hUnion : (⋃ n, H n) = {f | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -u} := by
    ext f
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, t, ht, h⟩
      exact ⟨t, ht.1, h⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, ⟨ht, hn⟩, h⟩
  have hfirst := gaussian_lower_limit (u := u) hm
  have hsecond : Tendsto (fun n : ℕ => gaussianReal (-m * (n : ℝ)) (2 * (n : ℝ≥0)) (Iio (-u)))
      atTop (𝓝 1) := by
    have he (n : ℕ) :
        gaussianReal (-m * (n : ℝ)) (2 * (n : ℝ≥0)) (Iio (-u)) =
          1 - gaussianReal (-m * (n : ℝ)) (2 * (n : ℝ≥0)) (Ici (-u)) := by
      rw [← compl_Ici,
        measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ]
    simp only [he]
    simpa only [Function.comp_def, ENNReal.coe_one, tsub_zero] using
      (ENNReal.continuous_nnreal_sub (a := 1)).continuousAt.tendsto.comp
      (gaussian_upper_compl_limit (u := u) hm)
  let a := ENNReal.ofReal (Real.exp (-(m * u)))
  have ht : Tendsto (fun n : ℕ => (W : Measure C(ℝ, ℝ)) (H n)) atTop (𝓝 a) := by
    have hmul := ENNReal.Tendsto.const_mul hsecond (a := a) (by simp [a])
    have hadd := hfirst.add hmul
    simp only [mul_one, zero_add] at hadd
    apply hadd.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ≥0) := by exact_mod_cast (show 0 < n from hn)
    exact (measure_hits_lower_by_eq hW s hn' hu).symm
  rw [← hUnion]
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop (μ := (W : Measure C(ℝ, ℝ))) hmono) ht

end KPZDirectedLandscape.Brownian
