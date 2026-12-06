/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173DriftMoment
public import LeanPool.C173.C173StateMoment
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Short-time moment scales for the additive-noise Langevin increment. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C173

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product integrability of a drift and its norm power gives an integrable
norm power for the random drift integral. -/
theorem driftNormMoment_integrable {μ : Measure Ω} [SFinite μ] {a b : ℝ}
    (hab : a < b) {F : Ω × ℝ → E} {q : ℝ} (hq : 1 ≤ q)
    (hF : Integrable F (μ.prod (volume.restrict (Ioc a b))))
    (hFq : Integrable (fun z ↦ ‖F z‖ ^ q) (μ.prod (volume.restrict (Ioc a b)))) :
    Integrable (fun w ↦ ‖∫ s in a..b, F (w, s)‖ ^ q) μ := by
  let ν := volume.restrict (Ioc a b)
  have hm : 0 < ν.real univ := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
    exact sub_pos.mpr hab
  let : NeZero ν := ⟨fun h => by simp [h] at hm⟩
  simp_rw [intervalIntegral.integral_of_le hab.le]
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let c := ν.real univ ^ q / ν.real univ
  have hi : Integrable (fun w => c * ∫ s, ‖F (w, s)‖ ^ q ∂ν) μ :=
    hFq.integral_prod_left.const_mul _
  refine hi.mono' (((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable
    hF.integral_prod_left.aestronglyMeasurable) ?_
  filter_upwards [hF.prod_right_ae, hFq.prod_right_ae] with w hw hqw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact norm_integral_rpow_le hq hw hqw

omit [NormedSpace ℝ E] in
/-- Uniform slice moments and joint measurability give product integrability. -/
theorem drift_product_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : Ω × ℝ → E} {q M : ℝ} (hq : 1 ≤ q)
    (hF : AEStronglyMeasurable F (μ.prod ν))
    (hM : ∀ᵐ s ∂ν, Integrable (fun w ↦ ‖F (w, s)‖ ^ q) μ ∧
      (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ M) :
    Integrable F (μ.prod ν) ∧ Integrable (fun w ↦ ‖F w‖ ^ q) (μ.prod ν) := by
  let p (w : Ω × ℝ) := ‖F w‖ ^ q
  have hq0 := zero_le_one.trans hq
  have hp0 (w : Ω × ℝ) : 0 ≤ p w := Real.rpow_nonneg (norm_nonneg _) _
  have hp : AEStronglyMeasurable p (μ.prod ν) :=
    ((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable hF
  have hInt : Integrable (fun s ↦ ∫ w, p (w, s) ∂μ) ν := by
    apply (integrable_const M).mono' hp.prod_swap.integral_prod_right'
    filter_upwards [hM] with s hs
    change ‖∫ w, p (w, s) ∂μ‖ ≤ M
    rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ hp0 (w, s))]
    exact hs.2
  have hpI : Integrable p (μ.prod ν) := by
    refine (integrable_prod_iff' hp).2 ⟨hM.mono (fun _ hs ↦ hs.1), ?_⟩
    simpa only [Real.norm_of_nonneg (hp0 _)] using hInt
  refine ⟨(integrable_norm_iff hF).mp ?_, hpI⟩
  simpa only [Real.rpow_one] using integrable_norm_rpow_of_le hF zero_le_one hq0 hq hpI

/-- The actual increment, written as a Brownian step plus the integrated drift,
has the Brownian order for every finite moment of order at least one. -/
theorem state_increment_moment_bound {μ : Measure Ω} [SFinite μ] {a b : ℝ}
    (hab : a < b) (hsmall : b - a ≤ 1) {q CZ CF : ℝ}
    (hq : 1 ≤ q) (hCF : 0 ≤ CF) {D Z : Ω → E} {F : Ω × ℝ → E}
    (hD : AEStronglyMeasurable D μ)
    (hStep : ∀ᵐ w ∂μ, D w = Z w + ∫ s in a..b, F (w, s))
    (hZ : Integrable (fun w ↦ ‖Z w‖ ^ q) μ)
    (hZscale : (∫ w, ‖Z w‖ ^ q ∂μ) ≤ CZ * (b - a) ^ (q / 2))
    (hF : Integrable F (μ.prod (volume.restrict (Ioc a b))))
    (hFq : Integrable (fun z ↦ ‖F z‖ ^ q) (μ.prod (volume.restrict (Ioc a b))))
    (hFscale : ∀ᵐ s ∂(volume.restrict (Ioc a b)), (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ CF) :
    Integrable (fun w ↦ ‖D w‖ ^ q) μ ∧
      (∫ w, ‖D w‖ ^ q ∂μ) ≤
        ((2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) * (CZ + CF)) * (b - a) ^ (q / 2) := by
  let R (w : Ω) : E := ∫ s in a..b, F (w, s)
  have hR : Integrable (fun w ↦ ‖R w‖ ^ q) μ := driftNormMoment_integrable hab hq hF hFq
  have hRscale : (∫ w, ‖R w‖ ^ q ∂μ) ≤ (b - a) ^ (q / 2) * CF := by
    refine (integral_norm_intervalIntegral_rpow_le hab hq hF hFq hFscale).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hab) hsmall (by linarith)) hCF
  have hne : ∀ᵐ w ∂μ, 0 ≤ ‖D w‖ ∧ 0 ≤ ‖Z w‖ ∧ 0 ≤ ‖R w‖ ∧ 0 ≤ (0 : ℝ) :=
    Eventually.of_forall fun _ ↦ ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, le_rfl⟩
  have hMajor : ∀ᵐ w ∂μ, ‖D w‖ ≤ 2 * ‖Z w‖ + 2 * ‖R w‖ + 2 * (0 : ℝ) := by
    filter_upwards [hStep] with w he
    change D w = Z w + R w at he
    rw [he]
    linarith [norm_add_le (Z w) (R w), norm_nonneg (Z w), norm_nonneg (R w)]
  have hz : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hzero : Integrable (fun _ : Ω ↦ (0 : ℝ) ^ q) μ := by simp [Real.zero_rpow hz.ne']
  obtain ⟨hi, hb⟩ := stateEnergy_moment_of_majorization hq hD.norm hne hMajor hZ hR hzero
  refine ⟨hi, hb.trans ?_⟩
  rw [mul_assoc ((2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.zero_rpow hz.ne', integral_zero, add_zero, add_mul]
  exact add_le_add hZscale (hRscale.trans_eq (mul_comm _ _))

/-- Freezing the drift over a time step gives the `3q/2` moment scale when the
pointwise-in-time drift increment has the `q/2` moment scale. -/
theorem frozen_drift_moment_bound {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) {F : Ω × ℝ → E} {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hF : AEStronglyMeasurable F (μ.prod (volume.restrict (Ioc a b))))
    (hMotion : ∀ s ∈ Ioc a b, Integrable (fun w ↦ ‖F (w, s)‖ ^ q) μ ∧
      (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ C * (s - a) ^ (q / 2)) :
    (∫ w, ‖∫ s in a..b, F (w, s)‖ ^ q ∂μ) ≤ C * (b - a) ^ (3 * q / 2) := by
  have hM : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      Integrable (fun w ↦ ‖F (w, s)‖ ^ q) μ ∧
        (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ C * (b - a) ^ (q / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hi, hsM⟩ := hMotion s hs
    refine ⟨hi, hsM.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (sub_le_sub_right hs.2 a) (by linarith)
  refine (integral_norm_intervalIntegral_rpow_le_of_uniform_moment hab hq hF hM).trans_eq ?_
  calc
    _ = C * ((b - a) ^ q * (b - a) ^ (q / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (sub_pos.mpr hab)]; congr 2; ring

/-- A bound by a constant times `h * √h` gives the requested right derivative. -/
theorem hasRightDeriv_of_sqrt_error {f : ℝ → ℝ} {d C : ℝ}
    (h : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0,
      ‖f r - f 0 - r * d‖ ≤ C * Real.sqrt r * ‖r‖) :
    HasDerivWithinAt f d (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ ↦ C * Real.sqrt r) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
    have ht := (continuous_const.mul Real.continuous_sqrt : Continuous fun r : ℝ ↦ C * Real.sqrt r)
    have hh := ht.continuousWithinAt (s := Ici (0 : ℝ)) (x := 0)
    change Tendsto (fun r : ℝ ↦ C * Real.sqrt r) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (C * Real.sqrt 0)) at hh
    simpa only [Real.sqrt_zero, mul_zero] using hh
  have hs : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, C * Real.sqrt r < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [h, hs] with r hr he
  simpa only [sub_zero, smul_eq_mul] using
    hr.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg r))

end C173
