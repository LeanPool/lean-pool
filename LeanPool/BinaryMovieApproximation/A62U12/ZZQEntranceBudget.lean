/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZOVisitMeasure

/-! Linear-in-window renewal budget. At every entrance, the conditional density
is bounded by 1/a. Pay one step using an affine remaining-time potential and
the fact that the probability of duration shorter than a/2 is at most 1/2. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Window MeasureTheory Set Real
open scoped ENNReal NNReal
variable {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
/-- Indicator that the marked duration is shorter than the supplied threshold. -/
def smallTime (u : ℝ) (z : Marked M) : ℝ≥0∞ := if (z.2:ℝ)<u then 1 else 0
omit [Fintype M] [MeasurableSingletonClass M] in
theorem small_meas (u : ℝ) : Measurable (@smallTime M u) := by
  exact Measurable.ite (measurableSet_lt
    (by fun_prop) measurable_const) measurable_const measurable_const
theorem short_row (a : ℝ) (ha : 0 < a) (f : Marked M → ℝ≥0∞) (mf : Measurable f)
    (hf : ∀ z, f z ≤ ENNReal.ofReal (1 / a)) (k : M → ℝ≥0∞) (hk : ∑ j, k j = 1) :
    (∫⁻ z,draw k f z*smallTime (a/2) z ∂(Measure.count.prod clockVol)) ≤ ENNReal.ofReal (1/2) := by
  change (∫⁻ z,(k z.1*f z)*_ ∂_)≤_
  simp_rw [mul_assoc];
  apply draw_le clockVol k hk (fun z => f z*smallTime (a/2) z) (mf.mul (small_meas _))
  intro m
  let s : Set ℝ≥0 := {t | (t:ℝ)<a/2}
  have hs : MeasurableSet s := measurableSet_lt (by fun_prop) measurable_const
  calc
    _ ≤ ∫⁻ t,s.indicator (fun _ => ENNReal.ofReal (1/a)) t ∂clockVol := by
      apply lintegral_mono; intro t; by_cases h : (t:ℝ)<a/2
      · simpa [s,smallTime,h] using hf (m,t)
      · simp [s,smallTime,h]
    _ = ENNReal.ofReal (1/2) := by
      rw [lintegral_indicator hs, setLIntegral_const, time_interval _ (by positivity)]
      rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
/-- Remaining-window allowance, zero after the window endpoint. -/
def credit (W x a : ℝ) := if x≤W then ENNReal.ofReal (2+4*(W-x)/a) else 0
omit [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem credit_progress {W x a : ℝ} (ha : 0 < a) (hx : x ≤ W) (z : Marked M) :
    credit W (x + (z.2 : ℝ)) a ≤
      ENNReal.ofReal (4 * (W - x) / a) + ENNReal.ofReal 2 * smallTime (a / 2) z := by
  by_cases h : x + (z.2 : ℝ) ≤ W
  · rw [credit, ite_eq_left h]; by_cases hs : (z.2 : ℝ) < a / 2
    · rw [smallTime, ite_eq_left hs, mul_one, ←
        ENNReal.ofReal_add (by positivity) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have u :=
        div_le_div_of_nonneg_right
          (by linarith [NNReal.coe_nonneg z.2] : 4 * (W - (x + ↑z.2)) ≤ 4 * (W - x)) ha.le
      linarith
    · rw [smallTime, ite_eq_right hs, mul_zero, add_zero]; apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ ha).mpr; field_simp; linarith
  · simp [credit, h]
omit [Fintype M] [MeasurableSingletonClass M] in
theorem reached_count {f : Tape M × Marked M → ℝ≥0∞} (mf : Measurable f)
    {a : ℝ} (ha : 0 < a)
    (mass : ∀ h, (∫⁻ z, f (h, z) ∂(Measure.count.prod clockVol)) ≤ 1)
    (short : ∀ h, (∫⁻ z, f (h, z) * smallTime
      (a / 2) z ∂(Measure.count.prod clockVol)) ≤ ENNReal.ofReal (1 / 2))
    (color : M → Bool) (W : ℝ) (n : ℕ) (h : Tape M) :
    count (Measure.count.prod clockVol) f (advance color) Prod.fst W n h ≤ credit W h.1 a := by
  induction n generalizing h with
  | zero => simp [count]
  | succ n ih =>
    by_cases hW : h.1≤W
    · rw [count,ite_eq_left hW,credit,ite_eq_left hW]
      let C := ENNReal.ofReal (4*(W-h.1)/a)
      let mu : Measure (Marked M) := Measure.count.prod clockVol
      have fm : Measurable (fun z => f (h,z)) := mf.comp measurable_prodMk_left
      have bd : row mu f (advance color) (count mu f (advance color) Prod.fst W n) h ≤ C+1 := by
        calc
          _ ≤ ∫⁻ z,f (h,z)*(C+ENNReal.ofReal 2*smallTime (a/2) z) ∂mu := by
            apply lintegral_mono; intro z
            exact mul_le_mul_right ((ih _).trans (credit_progress ha hW z)) _
          _ = C*(∫⁻ z,f (h,z) ∂mu)+ENNReal.ofReal 2*(∫⁻ z,f (h,z)*smallTime (a/2) z ∂mu) := by
            simp_rw [mul_add, mul_comm (f (h,_)) C,mul_left_comm (f (h,_)) (ENNReal.ofReal 2)]
            rw [lintegral_add_left (f:=fun z => C*f
              (h,z)) (measurable_const.mul fm),lintegral_const_mul C fm,
              lintegral_const_mul (f:=fun z => f (h,z)*smallTime (a/2) z) _ (fm.mul (small_meas _))]
          _ ≤ C*1+ENNReal.ofReal 2*ENNReal.ofReal (1/2) := by gcongr; exacts [mass h,short h]
          _ = _ := by rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];norm_num
      apply (add_le_add_right bd 1).trans_eq
      rw [ENNReal.ofReal_add (by norm_num) (by positivity)]; unfold C; norm_num; ring
    · simp [count,credit,hW]
end A62U12.Bridge
