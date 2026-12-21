/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellGaussianGenerator
public import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The finite-horizon killed identity on the actual operational cell path -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

/-- The actual killed expectation at a deterministic horizon. -/
def observable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ) (q : ℝ → ℝ)
    (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ω, survival Y q t ω • f (Y t ω) ∂P

private theorem sample_weight_norm_le_one {Ω : Type*} {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) (q0 : ∀ x, 0 ≤ q x) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω) : ‖survival Y q t ω‖ ≤ 1 := by
  have hs0 : 0 ≤ survival Y q t ω := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hs0]
  simpa only [zero_mul, neg_zero, Real.exp_zero] using survival_upper Yc qc q0 ht ω

private theorem survival_section_measurable {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ}
    {q : ℝ → ℝ} (Yc : ∀ ω, Continuous (Y · ω)) (Ym : ∀ t, Measurable (Y t))
    (qc : Continuous q) (t : ℝ) : Measurable (survival Y q t) :=
  Real.continuous_exp.measurable.comp (measurable_clock_section Yc Ym qc t).neg

private theorem integrable_weighted_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a : Ω → ℝ} {v : Ω → ℂ} (ha : Measurable a) (hb : ∀ ω, ‖a ω‖ ≤ 1)
    (hv : Measurable v) {C : ℝ} (_C0 : 0 ≤ C) (hc : ∀ ω, ‖v ω‖ ≤ C) :
    Integrable (fun ω => a ω • v ω) P := by
  refine
    (integrable_const C).mono' (ha.smul hv).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
  rw [norm_smul]
  calc
    _ ≤ 1 * C := mul_le_mul (hb ω) (hc ω) (norm_nonneg _) zero_le_one
    _ = C := one_mul _

theorem observable_continuousOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {f : ℝ → ℂ}
    (Yc : ∀ ω, Continuous (Y · ω)) (Ym : ∀ t, Measurable (Y t)) (qc : Continuous q)
    (q0 : ∀ x, 0 ≤ q x) (fc : Continuous f) {F : ℝ} (fb : ∀ x, ‖f x‖ ≤ F) :
    ContinuousOn (observable P Y q f) (Ici 0) := by
  unfold observable
  apply continuousOn_of_dominated (bound := fun _ => F)
  · intro t _
    exact
      ((survival_section_measurable Yc Ym qc t).smul
          (fc.measurable.comp (Ym t))).aestronglyMeasurable
  · intro t ht
    exact
      Eventually.of_forall fun ω => by
        rw [norm_smul]
        simpa using
          mul_le_mul (sample_weight_norm_le_one Yc qc q0 ht ω) (fb (Y t ω)) (norm_nonneg _)
            zero_le_one
  · exact integrable_const _
  · exact
      Eventually.of_forall fun ω =>
        ((show Continuous (survival Y q · ω) from
                continuous_iff_continuousAt.mpr fun t =>
                  (hasDerivAt_survival_sample Yc qc t ω).continuousAt).smul
            (fc.comp (Yc ω))).continuousOn

/-- The portion of the actual expected slope arising from the cumulative rate. -/
private theorem survival_part_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {f : ℝ → ℂ}
    (Yc : ∀ ω, Continuous (Y · ω)) (Ym : ∀ t, Measurable (Y t)) (qc : Continuous q)
    (q0 : ∀ x, 0 ≤ q x) {Q : ℝ} (qb : ∀ x, q x ≤ Q) (fc : Continuous f) {F : ℝ} (_F0 : 0 ≤ F)
    (fb : ∀ x, ‖f x‖ ≤ F) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun h : ℝ =>
        ∫ ω, (h⁻¹ * (survival Y q (t + h) ω - survival Y q t ω)) • f (Y (t + h) ω) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, (-q (Y t ω) * survival Y q t ω) • f (Y t ω) ∂P)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => Q * F)
  · exact
      Eventually.of_forall fun h =>
        ((measurable_const.mul
                ((survival_section_measurable Yc Ym qc (t + h)).sub
                  (survival_section_measurable Yc Ym qc t))).smul
            (fc.measurable.comp (Ym (t + h)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    exact
      Eventually.of_forall fun ω => by
        rw [norm_smul, norm_mul, Real.norm_eq_abs h⁻¹, abs_of_nonneg (inv_nonneg.2 hpos.le)]
        have hd : h⁻¹ * ‖survival Y q (t + h) ω - survival Y q t ω‖ ≤ Q := by
          calc
            _ ≤ h⁻¹ * (Q * h) :=
              mul_le_mul_of_nonneg_left (survival_step_bound Yc qc q0 qb ht hpos.le ω)
                (inv_nonneg.2 hpos.le)
            _ = Q := by field_simp
        exact mul_le_mul hd (fb (Y (t + h) ω)) (norm_nonneg _) ((q0 (Y t ω)).trans (qb _))
  · exact integrable_const _
  · have shift : Tendsto (fun h : ℝ => t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
      simpa only [add_zero] using
        (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact
      Eventually.of_forall fun ω =>
        ((by
              simpa only [smul_eq_mul] using
                (hasDerivAt_survival_sample Yc qc t ω).tendsto_slope_zero_right :
              Tendsto (fun h : ℝ => h⁻¹ * (survival Y q (t + h) ω - survival Y q t ω))
                (𝓝[>] (0 : ℝ)) (𝓝 (-q (Y t ω) * survival Y q t ω)))).smul
          (((fc.comp (Yc ω)).continuousAt (x := t)).tendsto.comp shift)

/-- Killed right derivative for a solution of the actual operational cell
equation, with derivative and momentum already read on the entire real lift. -/
theorem nativeCellKilledObservable_hasDerivWithinAt {Ω : Type*} [M : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) (Wc : ∀ ω, Continuous (W · ω)) {m b y : ℝ} (hm : 0 ≤ m)
    {q : ℝ → ℝ} (qc : Continuous q) (q0 : ∀ x, 0 ≤ q x) {Q : ℝ} (qb : ∀ x, q x ≤ Q)
    {f f₁ f₂ g : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (f₂c : Continuous f₂) {F C H : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C)
    (f₂b : ∀ x, ‖f₂ x‖ ≤ C) (gc : Continuous g) (H0 : 0 ≤ H) (gb : ∀ x, ‖g x‖ ≤ H)
    (ode : ∀ x, b • f₁ x + m • f₂ x - q x • f x = -g x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (observable P (position W m b y) q f)
      (-observable P (position W m b y) q g t) (Ici t) t := by
  let Y := position W m b y
  let S := survival Y q
  let s := t.toNNReal
  have st : (s : ℝ) = t := Real.coe_toNNReal t ht
  have Yc := continuous_position_sample Wc m b y
  have Ym (r : ℝ) : Measurable (Y r) := measurable_const.add (measurable_const.mul (Wm _))
  have Sm := survival_section_measurable Yc Ym qc
  have Sbound {r : ℝ} (hr : 0 ≤ r) (ω : Ω) : ‖S r ω‖ ≤ 1 :=
    sample_weight_norm_le_one Yc qc q0 hr ω
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have Sp : @Measurable Ω ℝ (past W s) _ (S t) := by
    simpa only [st] using measurable_past_survival Wc m b y s qc
  have Brownian :=
    nativeCellWeightedGenerator B Wm (b := b) (y := y) hm s Sp (fun ω => (Real.exp_pos _).le)
      (fun ω => by
        simpa only [Real.exp_zero, zero_mul, neg_zero] using survival_upper Yc qc q0 ht ω)
      hf hf₁ f₂c F0 fb C0 f₂b
  rw [st] at Brownian
  have killed := survival_part_tendsto (P := P) Yc Ym qc q0 qb fc F0 fb ht
  have iS (r u : ℝ) (hr : 0 ≤ r) : Integrable (fun ω => S r ω • f (Y u ω)) P :=
    integrable_weighted_sample (Sm r) (Sbound hr) (fc.measurable.comp (Ym u)) F0
      (fun _ => fb _)
  have combined :
    Tendsto (fun h : ℝ => h⁻¹ • (observable P Y q f (t + h) - observable P Y q f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (-observable P Y q g t)) := by
    have both := Brownian.add killed
    have iL : Integrable (fun ω => (-q (Y t ω) * S t ω) • f (Y t ω)) P := by
      have qF : 0 ≤ Q * F := mul_nonneg ((q0 y).trans (qb y)) F0
      have hfun (x : ℝ) : ‖-q x • f x‖ ≤ Q * F := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (q0 x)]
        exact mul_le_mul (qb x) (fb x) (norm_nonneg _) ((q0 y).trans (qb y))
      exact
        (integrable_weighted_sample (Sm t) (Sbound ht)
              (((qc.neg.smul fc).measurable).comp (Ym t)) qF (fun ω => hfun (Y t ω))).congr
          (Eventually.of_forall fun ω => by
            change S t ω • (-q (Y t ω) • f (Y t ω)) = (-q (Y t ω) * S t ω) • f (Y t ω)
            rw [smul_smul, mul_comm])
    have iR : Integrable (fun ω => S t ω • (b • f₁ (Y t ω) + m • f₂ (Y t ω))) P := by
      have iG :=
        (integrable_weighted_sample (P := P) (Sm t) (Sbound ht) (gc.measurable.comp (Ym t)) H0
            (fun ω => gb (Y t ω))).neg
      refine (iG.sub iL).congr (Eventually.of_forall fun ω => ?_)
      have e := sub_eq_iff_eq_add.mp (ode (Y t ω))
      change
        -(S t ω • g (Y t ω)) - (-q (Y t ω) * S t ω) • f (Y t ω) =
          S t ω • (b • f₁ (Y t ω) + m • f₂ (Y t ω))
      rw [e, smul_add, smul_neg, smul_smul, mul_comm (S t ω) (q (Y t ω)), neg_mul, neg_smul]
      abel
    have limitEq :
      (∫ ω, S t ω • (b • f₁ (Y t ω) + m • f₂ (Y t ω)) ∂P) +
          (∫ ω, (-q (Y t ω) * S t ω) • f (Y t ω) ∂P) =
        -observable P Y q g t := by
      rw [← integral_add iR iL, observable, ← integral_neg]
      apply integral_congr_ae
      exact
        Eventually.of_forall fun ω => by
          change
            S t ω • (b • f₁ (Y t ω) + m • f₂ (Y t ω)) + (-q (Y t ω) * S t ω) • f (Y t ω) =
              -(S t ω • g (Y t ω))
          rw [← smul_neg, ← ode, smul_sub, smul_smul, neg_mul, neg_smul,
            mul_comm (q (Y t ω)) (S t ω), sub_eq_add_neg]
    rw [limitEq] at both
    refine both.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    have hth : 0 ≤ t + h := add_nonneg ht hp.le
    have iStep1 : Integrable (fun ω => S t ω • h⁻¹ • (f (Y (t + h) ω) - f (Y t ω))) P :=
      (Integrable.smul h⁻¹ ((iS t (t + h) ht).sub (iS t t ht))).congr
        (Eventually.of_forall fun ω => by
          change
            h⁻¹ • (S t ω • f (Y (t + h) ω) - S t ω • f (Y t ω)) =
              S t ω • h⁻¹ • (f (Y (t + h) ω) - f (Y t ω))
          simp only [smul_comm (S t ω) h⁻¹, smul_sub])
    have iStep2 : Integrable (fun ω => (h⁻¹ * (S (t + h) ω - S t ω)) • f (Y (t + h) ω)) P :=
      (Integrable.smul h⁻¹ ((iS (t + h) (t + h) hth).sub (iS t (t + h) ht))).congr
        (Eventually.of_forall fun ω => by
          change
            h⁻¹ • (S (t + h) ω • f (Y (t + h) ω) - S t ω • f (Y (t + h) ω)) =
              (h⁻¹ * (S (t + h) ω - S t ω)) • f (Y (t + h) ω)
          rw [← sub_smul, smul_smul])
    unfold observable
    rw [← integral_sub (iS (t + h) _ hth) (iS t _ ht), ← integral_smul, ←
      integral_add iStep1 iStep2]
    apply integral_congr_ae
    exact
      Eventually.of_forall fun ω => by
        change
          S t ω • h⁻¹ • (f (Y (t + h) ω) - f (Y t ω)) +
              (h⁻¹ * (S (t + h) ω - S t ω)) • f (Y (t + h) ω) =
            h⁻¹ • (S (t + h) ω • f (Y (t + h) ω) - S t ω • f (Y t ω))
        rw [smul_comm (S t ω) h⁻¹, ← smul_smul, ← smul_add, smul_sub, sub_smul]
        congr 1
        abel
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).2
  have eqFilter : Filter.map (fun h : ℝ => t + h) (𝓝[>] (0 : ℝ)) = 𝓝[>] t := by simp
  rw [← eqFilter, tendsto_map'_iff]
  simpa only [Function.comp_def, slope_def_module, add_sub_cancel_left] using combined

end C201.AppendixB.CellKilling
