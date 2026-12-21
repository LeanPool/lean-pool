/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The operational cell path and its actual killing clock -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

/-- The literal lifted operational Brownian path, with a harmless continuous
extension of the Brownian coordinate to negative real dates. -/
def position {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (m b y t : ℝ) (ω : Ω) : ℝ :=
  y + b * t + Real.sqrt (2 * m) * W t.toNNReal ω

/-- The exact integrated killing rate along a path. -/
def clock {Ω : Type*} (Y : ℝ → Ω → ℝ) (q : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ r in 0..t, q (Y r ω)

/-- The actual exponential of the integrated rate. -/
def survival {Ω : Type*} (Y : ℝ → Ω → ℝ) (q : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-clock Y q t ω)

theorem continuous_position_sample {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (Wc : ∀ ω, Continuous (W · ω)) (m b y : ℝ) (ω : Ω) :
    Continuous (fun t : ℝ => position W m b y t ω) := by
  exact
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul ((Wc ω).comp continuous_real_toNNReal))

theorem measurable_clock_section {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (Ym : ∀ t, Measurable (Y t)) (qc : Continuous q) (t : ℝ) :
    Measurable (clock Y q t) := by
  have read : Measurable (fun p : ℝ × Ω => q (Y p.1 p.2)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => qc.comp (Yc ω))
      (fun r => qc.measurable.comp (Ym r))
  have h (a b : ℝ) : Measurable (fun ω => ∫ r in Ioc a b, q (Y r ω)) :=
    (read.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc a b))).measurable
  exact (h 0 t).sub (h t 0)

theorem hasDerivAt_clock_sample {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (t : ℝ) (ω : Ω) :
    HasDerivAt (clock Y q · ω) (q (Y t ω)) t := by
  have hc := qc.comp (Yc ω)
  exact
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_survival_sample {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (t : ℝ) (ω : Ω) :
    HasDerivAt (survival Y q · ω) (-q (Y t ω) * survival Y q t ω) t := by
  simpa only [survival, Pi.neg_apply, mul_comm] using
    (hasDerivAt_clock_sample Yc qc t ω).neg.exp

theorem measurable_survival_joint {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (Ym : ∀ t, Measurable (Y t)) (qc : Continuous q) :
    Measurable (fun p : ℝ × Ω => survival Y q p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω =>
      continuous_iff_continuousAt.mpr
        (fun t => (hasDerivAt_survival_sample Yc qc t ω).continuousAt))
    (fun t => Real.continuous_exp.measurable.comp (measurable_clock_section Yc Ym qc t).neg)

theorem clock_lower {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {c t : ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (qlo : ∀ x, c ≤ q x) (ht : 0 ≤ t)
    (ω : Ω) : c * t ≤ clock Y q t ω := by
  have hi : IntervalIntegrable (fun _ : ℝ => c) volume 0 t :=
    continuous_const.intervalIntegrable _ _
  have hY : IntervalIntegrable (fun r => q (Y r ω)) volume 0 t :=
    (qc.comp (Yc ω)).intervalIntegrable _ _
  simpa only [clock, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using
    (intervalIntegral.integral_mono_on ht hi hY (fun r _ => qlo (Y r ω)))

theorem survival_upper {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {c t : ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (qlo : ∀ x, c ≤ q x) (ht : 0 ≤ t)
    (ω : Ω) : survival Y q t ω ≤ Real.exp (-(c * t)) :=
  Real.exp_le_exp.mpr (neg_le_neg (clock_lower Yc qc qlo ht ω))

theorem survival_step_bound {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {C t h : ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (qlo : ∀ x, 0 ≤ q x)
    (qhi : ∀ x, q x ≤ C) (ht : 0 ≤ t) (hh : 0 ≤ h) (ω : Ω) :
    ‖survival Y q (t + h) ω - survival Y q t ω‖ ≤ C * h := by
  have hbound (r : ℝ) (hr : 0 ≤ r) : ‖-q (Y r ω) * survival Y q r ω‖ ≤ C := by
    have hs : survival Y q r ω ≤ 1 := by simpa using survival_upper Yc qc qlo hr ω
    have hp : 0 ≤ survival Y q r ω := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (qlo _), abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hs (qlo _)).trans (by simpa using qhi (Y r ω))
  have hmem : t + h ∈ Icc t (t + h) := ⟨by linarith, le_rfl⟩
  have hle :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r (_ : r ∈ Icc t (t + h)) =>
        (hasDerivAt_survival_sample Yc qc r ω).hasDerivWithinAt)
      (fun r hr => hbound r (ht.trans hr.1)) _ hmem
  rwa [add_sub_cancel_left] at hle

/-- Exactly the sigma-algebra generated by the Brownian coordinates through date s. -/
abbrev past {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  (inferInstance : MeasurableSpace (Iic s → ℝ)).comap (fun ω r => W r.val ω)

theorem past_le {Ω : Type*} [M : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (Wm : ∀ r, Measurable (W r)) (s : ℝ≥0) : past W s ≤ M :=
  (Measurable.of_eval fun r : Iic s => Wm r.val).comap_le

theorem measurable_past_position {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {s r : ℝ≥0} (hrs : r ≤ s)
    (m b y : ℝ) : @Measurable Ω ℝ (past W s) _ (position W m b y (r : ℝ)) := by
  let : MeasurableSpace Ω := past W s
  have hist : Measurable (fun ω (r : Iic s) => W r.val ω) := Measurable.of_comap_le le_rfl
  have read : Measurable (W r) := (measurable_pi_apply (⟨r, hrs⟩ : Iic s)).comp hist
  change Measurable (fun ω => y + b * (r : ℝ) + Real.sqrt (2 * m) * W (r : ℝ).toNNReal ω)
  rw [Real.toNNReal_coe]
  exact
    (measurable_const : Measurable (fun _ : Ω => y + b * (r : ℝ))).add
      (measurable_const.mul read)

theorem measurable_past_survival {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} (Wc : ∀ ω, Continuous (W · ω))
    (m b y : ℝ) (s : ℝ≥0) {q : ℝ → ℝ} (qc : Continuous q) :
    @Measurable Ω ℝ (past W s) _ (survival (position W m b y) q (s : ℝ)) := by
  let : MeasurableSpace Ω := past W s
  let tcap (r : ℝ) : ℝ≥0 := min s r.toNNReal
  have tc : Continuous tcap := continuous_const.min continuous_real_toNNReal
  let Z (r : ℝ) := position W m b y (tcap r : ℝ)
  have Zc (ω : Ω) : Continuous (Z · ω) :=
    (continuous_position_sample Wc m b y ω).comp (NNReal.continuous_coe.comp tc)
  have Zm (r : ℝ) : Measurable (Z r) := measurable_past_position (min_le_left _ _) m b y
  have he : clock (position W m b y) q (s : ℝ) = clock Z q (s : ℝ) := by
    funext ω
    apply intervalIntegral.integral_congr
    intro r hr
    have hs : (0 : ℝ) ≤ (s : ℝ) := s.val_nonneg
    have hmem : r ∈ Icc (0 : ℝ) (s : ℝ) := by simpa only [uIcc_of_le hs] using hr
    have hr' : r.toNNReal ≤ s := by
      exact_mod_cast
        (show (r.toNNReal : ℝ) ≤ (s : ℝ)
          by
          rw [Real.coe_toNNReal r hmem.1]
          exact hmem.2)
    simp only [Z, tcap, min_eq_right hr', Real.coe_toNNReal r hmem.1]
  unfold survival
  rw [he]
  exact Real.continuous_exp.measurable.comp (measurable_clock_section Zc Zm qc (s : ℝ)).neg

end C201.AppendixB.CellKilling
