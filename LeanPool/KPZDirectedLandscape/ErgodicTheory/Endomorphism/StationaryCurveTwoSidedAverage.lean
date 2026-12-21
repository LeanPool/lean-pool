/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.Pointwise
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Stationary curve two sided average -/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

/-- Translation of a continuous real curve in its time coordinate. -/
def curveTimeShift (t : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  f.comp ⟨fun s => s + t, continuous_id.add continuous_const⟩

/-- Time translation is measurable by evaluation. This is the shift used in
DOV P:uniq-sheet. -/
theorem measurable_curveTimeShift (t : ℝ) : Measurable (curveTimeShift t) := by
  -- Evaluate the translated curve at each time.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact ContinuousMap.measurable_eval (s + t)

-- Stationarity transfers integrability of the zero-time marginal to each time.
/-- The one-time marginal integrability consequence of stationarity, used in
DOV P:uniq-sheet. -/
theorem integrable_curve_eval_of_stationary (μ : Measure C(ℝ, ℝ)) (t : ℝ)
    (ht : MeasurePreserving (curveTimeShift t) μ μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    Integrable (fun f : C(ℝ, ℝ) => |f t|) μ := by
  -- The zero-time evaluation after shifting is evaluation at time t.
  simpa only [Function.comp_def, curveTimeShift, ContinuousMap.coe_comp,
    ContinuousMap.coe_mk, zero_add] using ht.integrable_comp_of_integrable h0

 /-- Stationarity gives the integrable signed marginal and preserves its mean;
this is the one-time law used in DOV P:uniq-sheet. -/
theorem signed_curve_eval_of_stationary (μ : Measure C(ℝ, ℝ)) (t : ℝ)
    (ht : MeasurePreserving (curveTimeShift t) μ μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    Integrable (fun f : C(ℝ, ℝ) => f t) μ ∧
      (∫ f : C(ℝ, ℝ), f t ∂μ) = ∫ f : C(ℝ, ℝ), f 0 ∂μ := by
  -- Transfer absolute integrability and recover the signed marginal.
  have hi : Integrable (fun f : C(ℝ, ℝ) => f t) μ := by
    apply (integrable_norm_iff (ContinuousMap.measurable_eval t).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using integrable_curve_eval_of_stationary μ t ht h0
  refine ⟨hi, ?_⟩
  -- The preserved pushforward identifies the signed marginal means.
  have hm := integral_map ht.aemeasurable
    (f := fun f : C(ℝ, ℝ) => f 0)
    (by rw [ht.map_eq]; exact (ContinuousMap.measurable_eval 0).aestronglyMeasurable)
  rw [ht.map_eq] at hm
  simpa only [curveTimeShift, ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply,
    zero_add] using hm.symm

 /-- Stationary curves have an integrable joint evaluation on a unit time block,
the Fubini input used in DOV P:uniq-sheet. -/
theorem integrable_curve_eval_unit_prod (μ : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure μ]
    (hstat : ∀ t : ℝ, MeasurePreserving (curveTimeShift t) μ μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    Integrable (fun p : ℝ × C(ℝ, ℝ) => p.2 p.1)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) := by
  -- Joint continuity permits Fubini, and every marginal is integrable.
  have hm : AEStronglyMeasurable (fun p : ℝ × C(ℝ, ℝ) => p.2 p.1)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) :=
    (continuous_eval.comp continuous_swap).measurable.aestronglyMeasurable
  apply (integrable_prod_iff hm).2
  constructor
  · exact Filter.Eventually.of_forall fun t =>
      (signed_curve_eval_of_stationary μ t (hstat t) h0).1
  · -- Stationarity makes the integral of the absolute marginal constant in time.
    have heq (t : ℝ) : (∫ f : C(ℝ, ℝ), ‖f t‖ ∂μ) =
        ∫ f : C(ℝ, ℝ), ‖f 0‖ ∂μ := by
      have hmarg := integral_map (hstat t).aemeasurable
        (f := fun f : C(ℝ, ℝ) => ‖f 0‖)
        (by rw [(hstat t).map_eq];
            exact (ContinuousMap.measurable_eval 0).norm.aestronglyMeasurable)
      rw [(hstat t).map_eq] at hmarg
      simpa only [curveTimeShift, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
        Function.comp_apply, zero_add] using hmarg.symm
    simp_rw [heq]
    exact integrable_const _

 /-- The forward unit-block observable is integrable and has the time-zero mean;
this is the Fubini step in DOV P:uniq-sheet. -/
theorem forward_curve_block_integrable_mean (μ : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure μ]
    (hstat : ∀ t : ℝ, MeasurePreserving (curveTimeShift t) μ μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    Integrable (fun f : C(ℝ, ℝ) => ∫ t in (0 : ℝ)..1, f t) μ ∧
      (∫ f : C(ℝ, ℝ), (∫ t in (0 : ℝ)..1, f t) ∂μ) =
        ∫ f : C(ℝ, ℝ), f 0 ∂μ := by
  -- Product integrability supplies the integrable block observable.
  have hp := integrable_curve_eval_unit_prod μ hstat h0
  have hblock : (fun f : C(ℝ, ℝ) => ∫ t in (0 : ℝ)..1, f t) =
      fun f => ∫ t in Set.Icc (0 : ℝ) 1, f t := by
    funext f
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  rw [hblock]
  refine ⟨hp.integral_prod_right, ?_⟩
  -- Swap the two integrals and use the preserved one-time law.
  rw [← integral_integral_swap hp]
  simp_rw [(signed_curve_eval_of_stationary μ _ (hstat _) h0).2]
  simp

 /-- The backward unit-block observable is integrable and has the time-zero mean;
this is the backward Fubini step in DOV P:uniq-sheet. -/
theorem backward_curve_block_integrable_mean (μ : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure μ]
    (hstat : ∀ t : ℝ, MeasurePreserving (curveTimeShift t) μ μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    Integrable (fun f : C(ℝ, ℝ) => ∫ t in (-1 : ℝ)..0, f t) μ ∧
      (∫ f : C(ℝ, ℝ), (∫ t in (-1 : ℝ)..0, f t) ∂μ) =
        ∫ f : C(ℝ, ℝ), f 0 ∂μ := by
  -- Translate the forward block by one unit backwards.
  let F : C(ℝ, ℝ) → ℝ := fun f => ∫ t in (0 : ℝ)..1, f t
  have hF := forward_curve_block_integrable_mean μ hstat h0
  have heq : (fun f : C(ℝ, ℝ) => ∫ t in (-1 : ℝ)..0, f t) =
      F ∘ curveTimeShift (-1) := by
    funext f
    simp only [Function.comp_apply, F, curveTimeShift, ContinuousMap.coe_comp,
      ContinuousMap.coe_mk]
    simpa only [Function.comp_apply, zero_add, add_neg_cancel] using
      (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (f := f) (-1)).symm
  rw [heq]
  refine ⟨(hstat (-1)).integrable_comp_of_integrable hF.1, ?_⟩
  -- Preservation of the curve law also preserves the block mean.
  have hm := integral_map (hstat (-1)).aemeasurable
    (f := F) (by rw [(hstat (-1)).map_eq]; exact hF.1.aestronglyMeasurable)
  rw [(hstat (-1)).map_eq] at hm
  exact hm.symm.trans hF.2

 /-- Under ergodicity the accepted pointwise Cesàro theorem converges to the
integral; this is the ergodic step used in DOV P:uniq-sheet. -/
theorem tendsto_cesaro_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (hT : Ergodic T μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), f (T^[k] ω)) Filter.atTop
      (nhds (∫ x, f x ∂μ)) := by
  -- The invariant conditional expectation is almost surely constant.
  have hm : Measurable[MeasurableSpace.invariants T] (μ[f | MeasurableSpace.invariants T]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (fun s hs => (MeasurableSpace.invariants_le T) _ (hm hs))
    (MeasurableSpace.comp_eq_of_measurable_invariants hm)
  have hcmean : c = ∫ x, f x ∂μ := by
    calc
      c = ∫ _ : Ω, c ∂μ := by simp
      _ = ∫ x, (μ[f | MeasurableSpace.invariants T]) x ∂μ :=
        (integral_congr_ae hc).symm
      _ = ∫ x, f x ∂μ := integral_condExp (MeasurableSpace.invariants_le T)
  -- Substitute that constant into the accepted pointwise theorem.
  filter_upwards [tendsto_cesaro_of_measurePreserving μ T hT.toMeasurePreserving f hf, hc] with ω hω
    hcω
  simpa only [hcω, Function.const_apply, hcmean] using hω

 private theorem curveTimeShift_iterate (t : ℝ) (k : ℕ) (f : C(ℝ, ℝ)) (s : ℝ) :
    (curveTimeShift t)^[k] f s = f (s + (k : ℝ) * t) := by
  -- Iteration adds one time shift at each step.
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [curveTimeShift, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
      Function.comp_apply, Nat.cast_succ]
    rw [ih]
    congr 1
    ring

private theorem curve_block_sums (f : C(ℝ, ℝ)) (N : ℕ) :
    (∑ k ∈ Finset.range N, (∫ t in (0 : ℝ)..1, ((curveTimeShift 1)^[k] f) t)) =
      ∫ t in (0 : ℝ)..(N : ℝ), f t := by
  -- Translate each forward block and telescope adjacent intervals.
  calc
    _ = ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), f t := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [curveTimeShift_iterate, mul_one]
      simpa only [zero_add, add_zero, add_comm] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (f := f) (k : ℝ))
    _ = ∫ t in (0 : ℝ)..(N : ℝ), f t := by
      simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.sum_integral_adjacent_intervals (f := f)
          (a := fun k : ℕ => (k : ℝ)) (n := N)
          (fun _ _ => f.continuous.intervalIntegrable _ _))

 private theorem curve_backward_block_sums (f : C(ℝ, ℝ)) (N : ℕ) :
    (∑ k ∈ Finset.range N, (∫ t in (-1 : ℝ)..0, ((curveTimeShift (-1))^[k] f) t)) =
      ∫ t in (-(N : ℝ))..0, f t := by
  -- Reflect the curve to turn backward blocks into forward blocks.
  let g : C(ℝ, ℝ) := f.comp ⟨fun t => -t, continuous_neg⟩
  have hblocks : (∑ k ∈ Finset.range N,
      (∫ t in (-1 : ℝ)..0, ((curveTimeShift (-1))^[k] f) t)) =
      ∑ k ∈ Finset.range N, (∫ t in (0 : ℝ)..1, ((curveTimeShift 1)^[k] g) t) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [curveTimeShift_iterate, mul_neg, mul_one]
    have hreflect := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => f (t - (k : ℝ))) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hreflect
    simp only [← sub_eq_add_neg]
    rw [← hreflect]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [g, ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply]
    congr 1
    ring
  rw [hblocks, curve_block_sums]
  simpa only [g, ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply, neg_zero] using
    (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := (N : ℝ)))

 /-- The symmetric time average of a stationary continuous curve converges
almost surely to its time-zero mean when both unit shifts are ergodic. This
is the ergodic-average step in DOV P:uniq-sheet; in the intended application
μ is the stationary law of the detrended Airy top row, whose ergodicity remains
a separate hypothesis. -/
theorem stationary_curve_symmetric_average
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hstat : ∀ t : ℝ, MeasurePreserving (curveTimeShift t) μ μ)
    (hfwd : Ergodic (curveTimeShift 1) μ)
    (hbwd : Ergodic (curveTimeShift (-1)) μ)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) μ) :
    (∀ t : ℝ, Integrable (fun f : C(ℝ, ℝ) => f t) μ) ∧
    (∀ (f : C(ℝ, ℝ)) (a b : ℝ), IntervalIntegrable f volume a b) ∧
    (∀ᵐ f ∂μ, Filter.Tendsto
      (fun n : ℕ => (2 * (((n + 1 : ℕ) : ℝ)))⁻¹ *
        ∫ t in -(((n + 1 : ℕ) : ℝ))..(((n + 1 : ℕ) : ℝ)), f t)
      Filter.atTop (nhds (∫ f : C(ℝ, ℝ), f 0 ∂μ))) := by
  -- Marginal integrability follows from stationarity.
  refine ⟨fun t => (signed_curve_eval_of_stationary μ t (hstat t) h0).1,
    fun f a b => f.continuous.intervalIntegrable a b, ?_⟩
  have hF := forward_curve_block_integrable_mean μ hstat h0
  have hB := backward_curve_block_integrable_mean μ hstat h0
  have hflim := tendsto_cesaro_of_ergodic μ (curveTimeShift 1) hfwd _ hF.1
  have hblim := tendsto_cesaro_of_ergodic μ (curveTimeShift (-1)) hbwd _ hB.1
  -- Combine both Birkhoff limits, whose means agree by Fubini.
  filter_upwards [hflim, hblim] with f hf hb
  rw [hF.2] at hf
  rw [hB.2] at hb
  have hlim := (hf.add hb).const_mul (1 / 2 : ℝ)
  have hident (n : ℕ) :
      (2 * (((n + 1 : ℕ) : ℝ)))⁻¹ *
        (∫ t in -(((n + 1 : ℕ) : ℝ))..(((n + 1 : ℕ) : ℝ)), f t) =
      (1 / 2 : ℝ) * (((((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), (∫ t in (0 : ℝ)..1, ((curveTimeShift 1)^[k] f) t)) +
        ((((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), (∫ t in (-1 : ℝ)..0, ((curveTimeShift (-1))^[k] f) t))) := by
    -- Telescope each direction and join the adjacent intervals at zero.
    rw [curve_block_sums, curve_backward_block_sums]
    have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f.continuous.intervalIntegrable (-(((n + 1 : ℕ) : ℝ))) 0)
      (f.continuous.intervalIntegrable 0 (((n + 1 : ℕ) : ℝ)))
    rw [← hi]
    rw [mul_inv_rev]
    ring
  convert hlim.congr (fun n => (hident n).symm) using 1
  ring_nf

end ErgodicTheory
