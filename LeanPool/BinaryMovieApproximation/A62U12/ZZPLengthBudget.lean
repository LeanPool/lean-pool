/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZOVisitMeasure

/-! Supports the binary-movie formalization, beginning with `gap`. -/

@[expose] public section

noncomputable section

namespace A62U12.Bridge
open A62U12.Mark A62U12.Accuracy MeasureTheory Set Real
open scoped ENNReal NNReal
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- Pointwise absolute difference of two real-valued densities. -/
def gap (f g : ℝ → ℝ) (t : ℝ) := |f t-g t|
/-- Pointwise difference of densities weighted by one plus elapsed time. -/
def wgap (f g : ℝ → ℝ) (t : ℝ) := (1+t)*gap f g t
theorem wgap_meas {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g) :
    Measurable (wgap f g) := by unfold wgap gap; fun_prop
omit [DecidableEq M] in
theorem wgap_int {p : M → ℝ} {r g : ℝ → M → ℝ} (hr : ∀ t, Prob (r t)) (hg : ∀ t, Prob (g t))
    (mr : ∀ m, Measurable (fun t => r t m)) (mg : ∀ m, Measurable (fun t => g t m)) (m : M)
    (hp : 0 < p m) : Integrable (wgap (cond p r m) (cond p g m)) posVol := by
  have v :=
    bounded_int weight_int (fun _ h => (wt_bounds h.le).1) (by unfold wt; fun_prop)
      (continuous_abs.measurable.comp ((mr m).sub (mg m)))
      (fun t => unit_diff (prob_unit (hr t) m) (prob_unit (hg t) m))
  unfold posVol; convert v.div_const (p m) using 1
  funext t; unfold wgap gap cond density;
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hp.le,
    abs_of_nonneg (show 0 ≤ age t from (exp_pos _).le)]
  unfold age wt; simp only [Function.comp_apply, Pi.sub_apply]; ring
theorem two_budgets {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hi : Integrable (wgap f g) posVol) {e : ℝ} (he : (∫ t, wgap f g t ∂posVol) ≤ e) :
    (∫⁻ t,lift (gap f g) t ∂clockVol) ≤ ENNReal.ofReal e ∧
    (∫⁻ t : ℝ≥0,(t:ℝ≥0∞)*lift (gap f g) t ∂clockVol) ≤ ENNReal.ofReal e := by
  have u := (time_integral _ (wgap_meas mf mg) hi (fun t h => mul_nonneg
    (by linarith) (abs_nonneg _))).le.trans (ENNReal.ofReal_le_ofReal he)
  constructor
  · apply le_trans _ u; apply lintegral_mono; intro t; apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (abs_nonneg
      _) (by exact le_add_of_nonneg_right (NNReal.coe_nonneg t) : 1≤1+(t:ℝ))
  · apply le_trans _ u; apply lintegral_mono; intro t
    have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith : (t:ℝ)≤1+t) (abs_nonneg (f t-g t)))
    simpa [lift,wgap,gap,ENNReal.ofReal_mul (show 0≤1+(t:ℝ) by positivity)] using hh
theorem mark_budgets {B J D g a} (G : Guarantees (M := M) B J D g a) (hg : ∀ t,
    Prob (g t)) (mg : ∀ m, Measurable (fun t => g t m))
    (ha : 0 < a) (hp : ∀ m, a ≤ target g m) (m : M) :
    let f := cond (target g) g m
    let q := cond (target g) (finalRow B J D g) m
    let e := ENNReal.ofReal (markAccuracyConstant D*Physical.d J*(1+2/a)/a)
    (∫⁻ t,lift (gap q f) t ∂clockVol)≤e ∧
    (∫⁻ t : ℝ≥0,(t:ℝ≥0∞)*lift (gap q f) t ∂clockVol)≤e := by
  exact two_budgets (cond_meas (corrected_meas B J D g) _) (cond_meas mg _)
    (wgap_int G.normalized hg (corrected_meas B J D g) mg _ (ha.trans_le
      (hp m))) (conditional_error G ha hp m)
theorem origin_exp_mass : (∫⁻ t : ℝ≥0,(t:ℝ≥0∞)*lift age t ∂clockVol)=1 := by
  have h : (∫ t : ℝ in Ioi 0,t*age t)=1 := by simpa [age] using gamma_age 1
  have i : Integrable (fun t : ℝ => t*age
    t) posVol := by unfold posVol; by_contra hn; rw [integral_undef hn] at h; norm_num at h
  have e := time_integral _ (by unfold age;fun_prop) i (fun t ht => mul_nonneg ht.le (exp_pos _).le)
  rw [show (∫ t : ℝ,t*age t ∂posVol)=1 from h,ENNReal.ofReal_one] at e
  calc
    _ = ∫⁻ t : ℝ≥0,lift (fun u => u*age u) t ∂clockVol := by
      apply lintegral_congr; intro t; simp [lift]
    _ = 1 := e
end A62U12.Bridge
