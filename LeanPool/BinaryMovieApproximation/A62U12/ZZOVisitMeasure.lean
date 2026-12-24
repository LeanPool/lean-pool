/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZNConditionalDuration
public import LeanPool.BinaryMovieApproximation.A62U12.ZHFinalJoin

/-! Transport positive-time Lebesgue integrals to actual NNReal durations.
A single weighted conditional loss pays separately for later entrances and
the length-biased origin; the origin normalizes after pooling, not per mark. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Mark A62U12.Accuracy MeasureTheory Set Real
open scoped ENNReal NNReal
/-- Lebesgue measure restricted to strictly positive real durations. -/
def posVol : Measure ℝ := volume.restrict (Ioi 0)
/-- Positive-time Lebesgue measure transported to nonnegative reals. -/
def clockVol : Measure ℝ≥0 := posVol.map Real.toNNReal
instance : SFinite clockVol := by unfold clockVol posVol; infer_instance
/-- Evaluate a real function at a nonnegative time and convert to extended nonnegative reals. -/
def lift (f : ℝ → ℝ) (t : ℝ≥0) := ENNReal.ofReal (f t)
theorem time_integral (f : ℝ → ℝ) (mf : Measurable f) (i : Integrable f posVol)
    (h : ∀ t, 0 < t → 0 ≤ f t) :
    ∫⁻ t,lift f t ∂clockVol = ENNReal.ofReal (∫ t, f t ∂posVol) := by
  rw [clockVol,lintegral_map (by unfold lift;fun_prop) (by fun_prop)]
  have ae := ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
  rw [ofReal_integral_eq_lintegral_ofReal i (ae.mono (fun t ht => h t ht))]
  exact lintegral_congr_ae (ae.mono (fun t ht => by simp [lift,Real.coe_toNNReal _ ht.out.le]))
theorem time_interval (u : ℝ) (_hu : 0 ≤ u) :
    clockVol {t : ℝ≥0 | (t:ℝ)<u} = ENNReal.ofReal u := by
  rw [clockVol,Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const),
      posVol,Measure.restrict_apply (by measurability)]
  have e : Real.toNNReal ⁻¹' {t : ℝ≥0 | (t:ℝ)<u} ∩ Ioi (0:ℝ) = Ioo 0 u := by
    ext x; simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h,hx⟩; exact ⟨hx,by simpa [Real.coe_toNNReal _ hx.le] using h⟩
    · rintro ⟨hx,h⟩; exact ⟨by simpa [Real.coe_toNNReal _ hx.le] using h,hx⟩
  rw [e,Real.volume_Ioo,sub_zero]
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- Density of duration conditional on the mark under the supplied row law. -/
def cond (p : M → ℝ) (g : ℝ → M → ℝ) (m : M) :=
  density p g m
omit [Fintype M] [DecidableEq M] in
theorem cond_meas {p : M → ℝ} {g : ℝ → M → ℝ} (mg : ∀ m, Measurable (fun t => g t m)) (m : M) :
    Measurable (cond p g m) := by unfold cond density age; exact ((by fun_prop :
        Measurable (fun t : ℝ => exp (-t))).mul (mg m)).div_const _
omit [DecidableEq M] in
theorem cond_nonneg {p : M → ℝ} {g : ℝ → M → ℝ} (h : ∀ t, Prob (g t)) {m : M} (hp : 0 < p m)
    (t : ℝ) : 0 ≤ cond p g m t :=
  div_nonneg (mul_nonneg (exp_pos _).le ((h t).1 m)) hp.le
omit [DecidableEq M] in
theorem cond_bound {p : M → ℝ} {g : ℝ → M → ℝ} (h : ∀ t, Prob (g t)) {m : M} {a : ℝ}
    (ha : 0 < a) (hp : a ≤ p m) {t : ℝ} (ht : 0 ≤ t) : cond p g m t ≤ 1 / a := by
  unfold cond density; apply div_le_div₀ zero_le_one _ ha hp
  exact
    (mul_le_of_le_one_right (exp_pos _).le (prob_unit (h t) m).2).trans
      (Real.exp_le_one_iff.mpr (by linarith))
theorem corrected_meas (B J D) (g : ℝ → M → ℝ) (m : M) :
    Measurable (fun t => finalRow B J D g t m) := by
  exact
    Finset.measurable_fun_sum _
      (fun i _ => (raw_meas B J D (target g i) (fun r => g r i)).mul_const _)
omit [DecidableEq M] in
theorem cond_int {p : M → ℝ} {g : ℝ → M → ℝ} (h : ∀ t, Prob (g t))
    (mg : ∀ m, Measurable (fun t => g t m)) (m : M) : Integrable (cond p g m) posVol := by
  exact
    (bounded_int age_int (fun _ _ => (exp_pos _).le) (by unfold age; fun_prop) (mg m)
          (fun t => prob_unit (h t) m)).div_const
      _
omit [DecidableEq M] in
theorem cond_mass {p : M → ℝ} {g : ℝ → M → ℝ} (h : ∀ t, Prob (g t))
    (mg : ∀ m, Measurable (fun t => g t m)) (m : M) (hp : 0 < p m) (hm : target g m = p m) :
    ∫⁻ t, lift (cond p g m) t ∂clockVol = 1 := by
  rw [time_integral _ (cond_meas mg m) (cond_int h mg m) (fun t _ => cond_nonneg h hp t)]
  change ENNReal.ofReal (∫ t : ℝ in Ioi 0, age t * g t m / p m) = 1
  rw [integral_div, show (∫ t : ℝ in Ioi 0, age t * g t m) = p m from hm, div_self hp.ne',
    ENNReal.ofReal_one]
end A62U12.Bridge
