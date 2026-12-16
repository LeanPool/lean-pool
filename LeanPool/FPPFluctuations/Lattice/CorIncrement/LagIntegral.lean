/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite lag windows recover the signed difference of second moments of two increments. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace FPPLattice

private noncomputable def corLagRemainder (M d : ℝ) : ℝ :=
  (max (|d| - M) 0) ^ 2 / 2

private theorem corLag_integral_min (f g M : ℝ) (hM : 0 ≤ M) :
    (∫ c in -M..M, min f (g + c)) =
      2 * M * f - (M + (f - g)) ^ 2 / 2 + corLagRemainder M (f - g) := by
  have hends : -M ≤ M := by linarith
  have hg (a b : ℝ) : (∫ c in a..b, g + c) = (b - a) * g + (b ^ 2 - a ^ 2) / 2 := by
    have hi : IntervalIntegrable (fun x : ℝ => x) volume a b :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hi,
      intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  have hleft {a b : ℝ} (hab : a ≤ b) (hb : b ≤ f - g) :
      (∫ c in a..b, min f (g + c)) = ∫ c in a..b, g + c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro c hc
    exact min_eq_right (by linarith [hc.2])
  have hright {a b : ℝ} (hab : a ≤ b) (ha : f - g ≤ a) :
      (∫ c in a..b, min f (g + c)) = ∫ _ in a..b, f := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro c hc
    exact min_eq_left (by linarith [hc.1])
  by_cases hlo : f - g ≤ -M
  · rw [hright hends hlo, intervalIntegral.integral_const, smul_eq_mul, corLagRemainder,
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  by_cases hhi : M ≤ f - g
  · rw [hleft hends hhi, hg, corLagRemainder, abs_of_nonneg (hM.trans hhi),
      max_eq_left (sub_nonneg.mpr hhi)]
    ring
  have hl := le_of_not_ge hlo
  have hh := le_of_not_ge hhi
  have hm : Continuous (fun c : ℝ => min f (g + c)) :=
    continuous_const.min (continuous_const.add continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (-M) (f - g)) (hm.intervalIntegrable (f - g) M),
    hleft hl le_rfl, hright hh le_rfl, hg, intervalIntegral.integral_const, smul_eq_mul,
    corLagRemainder, max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hl, hh⟩))]
  ring

private theorem corLag_remainder_bound (d : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ‖corLagRemainder M d‖ ≤ d ^ 2 / 2 := by
  have hle : max (|d| - M) 0 ≤ |d| :=
    max_le (sub_le_self _ hM) (abs_nonneg _)
  rw [corLagRemainder, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (le_max_right _ _) hle 2).trans_eq (sq_abs d)) (by norm_num)

private theorem corLag_tendsto_remainder {α : Type*} [MeasurableSpace α] {P : Measure α}
    {d : α → ℝ} (hd : Measurable d) (hd₂ : Integrable (fun x => d x ^ 2) P) :
    Tendsto (fun n : ℕ => ∫ x, corLagRemainder n (d x) ∂P) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun x => corLagRemainder n (d x)) :=
    ((((continuous_abs.measurable.comp hd).sub measurable_const).max measurable_const).pow_const
      2).div_const 2
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n : ℕ => corLagRemainder n (d x)) atTop
      (𝓝 ((fun _ : α => (0 : ℝ)) x)) := by
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |d x|
    filter_upwards [eventually_ge_atTop n] with m hm
    have hle : |d x| ≤ (m : ℝ) := hn.trans (by exact_mod_cast hm)
    simp [corLagRemainder, max_eq_right (sub_nonpos.mpr hle)]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _
    (fun n => (hm n).aestronglyMeasurable) (hd₂.div_const 2)
    (fun n => ae_of_all _ fun x => corLag_remainder_bound (d x) (Nat.cast_nonneg n)) hlim

theorem corLag_integrable_min {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f P) (hgi : Integrable g P) (c : ℝ) :
    Integrable (fun x => min (f x) (g x + c)) P := by
  refine ((hfi.norm.add (hgi.add (integrable_const c)).norm)).mono'
    (hf.min (hg.add measurable_const)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rcases le_total (f x) (g x + c) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)

private theorem corLag_integrable_prod_min {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f P) (hgi : Integrable g P) (M : ℝ) :
    Integrable (fun z : ℝ × α => min (f z.2) (g z.2 + z.1))
      ((volume.restrict (Icc (-M) M)).prod P) := by
  let V : Measure ℝ := volume.restrict (Icc (-M) M)
  let : IsFiniteMeasure V := ⟨by
    simp only [V, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hc : Integrable (fun x : ℝ => x) V := continuous_id.integrableOn_Icc
  have hF := hfi.comp_snd V
  have hG := (hgi.comp_snd V).add (hc.comp_fst P)
  refine corLag_integrable_min (hf.comp measurable_snd)
    ((hg.comp measurable_snd).add measurable_fst) hF hG 0 |>.congr ?_
  exact ae_of_all _ fun z => by simp

private theorem corLag_window_eq {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f P) (hgi : Integrable g P)
    (hd₂ : Integrable (fun x => (f x - g x) ^ 2) P) (M : ℝ) (hM : 0 ≤ M) :
    (∫ c in Icc (-M) M, ∫ x, min (f x) (g x + c) ∂P) =
      2 * M * (∫ x, f x ∂P) -
      (M ^ 2 * P.real univ / 2 + M * ((∫ x, f x ∂P) - ∫ x, g x ∂P) +
        (∫ x, (f x - g x) ^ 2 ∂P) / 2) +
      (∫ x, corLagRemainder M (f x - g x) ∂P) := by
  have hp := corLag_integrable_prod_min hf hg hfi hgi M
  rw [← integral_prod _ hp, integral_prod_symm _ hp]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -M ≤
    M by linarith),
    corLag_integral_min _ _ M hM]
  have hd := hfi.sub hgi
  have hrm : Measurable (fun x => corLagRemainder M (f x - g x)) :=
    (((((continuous_abs.measurable.comp (hf.sub hg)).sub measurable_const).max
      measurable_const).pow_const 2).div_const 2)
  have hr : Integrable (fun x => corLagRemainder M (f x - g x)) P :=
    (hd₂.div_const 2).mono' hrm.aestronglyMeasurable
      (ae_of_all _ fun x => corLag_remainder_bound (f x - g x) hM)
  have he (x : α) : 2 * M * f x - (M + (f x - g x)) ^ 2 / 2 =
      2 * M * f x - (M ^ 2 / 2 + M * (f x - g x) + (f x - g x) ^ 2 / 2) := by ring
  simp_rw [he]
  have hlin : Integrable (fun x => M * (f x - g x)) P := hd.const_mul M
  have ha : Integrable (fun x => M ^ 2 / 2 + M * (f x - g x)) P :=
    (integrable_const _).add hlin
  have hb : Integrable (fun x => M ^ 2 / 2 + M * (f x - g x) + (f x - g x) ^ 2 / 2) P :=
    ha.add (hd₂.div_const 2)
  have hc : Integrable (fun x => 2 * M * f x -
      (M ^ 2 / 2 + M * (f x - g x) + (f x - g x) ^ 2 / 2)) P :=
    (hfi.const_mul (2 * M)).sub hb
  rw [integral_add hc hr, integral_sub (hfi.const_mul (2 * M)) hb,
    integral_add ha (hd₂.div_const 2), integral_add (integrable_const _) hlin,
    integral_const_mul, integral_const_mul, integral_div 2 (fun x => (f x - g x) ^ 2),
    integral_const, integral_sub hfi hgi,
    smul_eq_mul]
  ring

/-- The nonnegative part of an integrable signed cost is controlled in the extended integral. -/
theorem corLag_ofReal_integral_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f : α → ℝ} (hf : Integrable f P) {a : α → ℝ≥0∞}
    (hle : ∀ᵐ x ∂P, ENNReal.ofReal (f x) ≤ a x) :
    ENNReal.ofReal (∫ x, f x ∂P) ≤ ∫⁻ x, a x ∂P := by
  have hi : Integrable (fun x => max (f x) 0) P := by
    refine hf.norm.mono' ((hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  calc
    _ ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂P) :=
      ENNReal.ofReal_le_ofReal (integral_mono hf hi (fun x => le_max_left _ _))
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => le_max_right _ _)]
      congr 1
      funext x
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx]
      · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]
    _ ≤ _ := lintegral_mono_ae hle

/-- An integrated upper bound on the new minus old lag minimum bounds the decrease
of the squared increment. The first coordinates have the same mean. -/
theorem corLag_sq_sub_le_of_integrated_min {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f f' g : α → ℝ} (hf : Measurable f) (hf' : Measurable f')
    (hg : Measurable g) (hfi : Integrable f P) (hfi' : Integrable f' P) (hgi : Integrable g P)
    (hd : Integrable (fun x => (f x - g x) ^ 2) P)
    (hd' : Integrable (fun x => (f' x - g x) ^ 2) P)
    (hm : (∫ x, f x ∂P) = ∫ x, f' x ∂P) (C : ℝ) (hC : 0 ≤ C)
    {a : ℝ → ℝ≥0∞}
    (hcharge : (∫⁻ c, a c) ≤ ENNReal.ofReal C)
    (hcomparison : ∀ᵐ c ∂(volume : Measure ℝ),
      ENNReal.ofReal ((∫ x, min (f' x) (g x + c) ∂P) -
        ∫ x, min (f x) (g x + c) ∂P) ≤ a c) :
    (∫ x, (f x - g x) ^ 2 ∂P) ≤ (∫ x, (f' x - g x) ^ 2 ∂P) + 2 * C := by
  have hwindow (M : ℝ) :
      (∫ c in Icc (-M) M, ∫ x, min (f' x) (g x + c) ∂P) -
      (∫ c in Icc (-M) M, ∫ x, min (f x) (g x + c) ∂P) ≤ C := by
    have hu := (corLag_integrable_prod_min hf' hg hfi' hgi M).integral_prod_left
    have hv := (corLag_integrable_prod_min hf hg hfi hgi M).integral_prod_left
    rw [← integral_sub hu hv]
    apply le_of_not_gt
    intro hlt
    have hle := corLag_ofReal_integral_le (hu.sub hv)
      (ae_restrict_of_ae hcomparison (s := Icc (-M) M))
    have hle' := hle.trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hcharge)
    exact (not_le_of_gt hlt) ((ENNReal.ofReal_le_ofReal_iff hC).mp hle')
  have he (n : ℕ) :
      ((∫ x, (f x - g x) ^ 2 ∂P) - (∫ x, (f' x - g x) ^ 2 ∂P)) / 2 +
        (∫ x, corLagRemainder n (f' x - g x) ∂P) -
        (∫ x, corLagRemainder n (f x - g x) ∂P) ≤ C := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have h := hwindow n
    rw [corLag_window_eq hf' hg hfi' hgi hd' _ hn,
      corLag_window_eq hf hg hfi hgi hd _ hn, hm] at h
    linarith only [h]
  let D := ((∫ x, (f x - g x) ^ 2 ∂P) - (∫ x, (f' x - g x) ^ 2 ∂P)) / 2
  have hc : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) := tendsto_const_nhds
  have ht := (hc.add (corLag_tendsto_remainder (hf'.sub hg) hd')).sub
    (corLag_tendsto_remainder (hf.sub hg) hd)
  have h := le_of_tendsto ht (Eventually.of_forall he)
  dsimp only [D] at h
  linarith only [h]

end FPPLattice
