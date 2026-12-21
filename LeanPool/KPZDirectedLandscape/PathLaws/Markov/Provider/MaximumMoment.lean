/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.Provider.Reflection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Brownian maximum moment preliminaries

Routine ingredients for `lem:BBest (maximum-moment input)`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

/-- The terminal absolute moment in `lem:BBest (maximum-moment input)` is integrable
at every positive real order, by the scalar Gaussian marginal. -/
theorem brownian_terminal_abs_rpow_integrable
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (p : ℝ) (hp : 0 < p) :
    Integrable (fun w : C(ℝ≥0, ℝ) => |w T| ^ p) (W : Measure C(ℝ≥0, ℝ)) := by
  -- The one-time Brownian law is the centered scalar Gaussian law.
  have hmoment : Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 T) := by
    simpa only [Real.norm_eq_abs, id_eq, ENNReal.toReal_ofReal hp.le] using
      (memLp_id_gaussianReal' (μ := 0) (v := T) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  exact (hW.toIsPreBrownianReal.hasLaw_eval T).integrable_comp hmoment

/-- For the compact maximum in `lem:BBest (maximum-moment input)`, exceeding a
level means that one of the two signs reaches that level. -/
theorem continuousPath_abs_max_ge_iff (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) (a : ℝ) :
    a ≤ ‖w.restrict (Icc 0 T)‖ ↔
      (∃ u ≤ T, a ≤ w u) ∨ (∃ u ≤ T, a ≤ -w u) := by
  -- Compactness supplies a point attaining the absolute maximum.
  have hne : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, le_rfl, bot_le⟩
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (w.continuous.abs.continuousOn)
  have hnorm : ‖w.restrict (Icc 0 T)‖ = |w u| := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (abs_nonneg _)).2
        (fun v => by
          change |w v| ≤ |w u|
          exact hmax v.property)
    · exact ContinuousMap.norm_coe_le_norm (w.restrict (Icc 0 T)) ⟨u, hu⟩
  rw [hnorm]
  constructor
  · intro ha
    rcases (le_abs.mp ha) with hpos | hneg
    · exact Or.inl ⟨u, hu.2, hpos⟩
    · exact Or.inr ⟨u, hu.2, hneg⟩
  · rintro (⟨v, hv, ha⟩ | ⟨v, hv, ha⟩)
    · exact ha.trans ((le_abs_self _).trans (hmax ⟨bot_le, hv⟩))
    · exact ha.trans ((neg_le_abs _).trans (hmax ⟨bot_le, hv⟩))

/-- The layer-cake step of `lem:BBest (maximum-moment input)`: a factor-two
comparison of positive tails gives the same comparison of integrable moments. -/
theorem integrable_rpow_le_of_tail_le_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (p : ℝ) (hp : 0 < p)
    (htail : ∀ a : ℝ, 0 < a → μ {x | a ≤ f x} ≤ 2 * μ {x | a ≤ g x})
    (hint : Integrable (fun x => g x ^ p) μ) :
    Integrable (fun x => f x ^ p) μ ∧
      (∫ x, f x ^ p ∂μ) ≤ 2 * ∫ x, g x ^ p ∂μ := by
  -- Apply layer cake to the powered nonnegative functions.
  have hfm : Measurable (fun x => f x ^ p) := hf.pow_const p
  have hgm : Measurable (fun x => g x ^ p) := hg.pow_const p
  have hfn : ∀ x, 0 ≤ f x ^ p := fun x => Real.rpow_nonneg (hf0 x) p
  have hgn : ∀ x, 0 ≤ g x ^ p := fun x => Real.rpow_nonneg (hg0 x) p
  have hlin : (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ≤
      2 * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
    rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hfn) hfm.aemeasurable,
      lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hgn) hgm.aemeasurable,
      ← lintegral_const_mul' 2 _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have hthreshold (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x) :
        {x | a ≤ h x ^ p} = {x | a ^ p⁻¹ ≤ h x} := by
      ext x
      exact (Real.rpow_inv_le_iff_of_pos ha.le (hh x) hp).symm
    rw [hthreshold f hf0, hthreshold g hg0]
    exact htail _ (Real.rpow_pos_of_pos ha _)
  -- The finite terminal moment makes the maximum moment finite as well.
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) < ∞ :=
    lt_of_le_of_lt hlin (ENNReal.mul_lt_top (by norm_num)
      ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hgn)).1 hint.2))
  have hfi : Integrable (fun x => f x ^ p) μ :=
    ⟨hfm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hfn)).2 hfinite⟩
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hfn),
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hgn),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg hgn))).1 hlin

/-- `lem:BBest (maximum-moment input)`. The integrable absolute maximum moment is at most twice the integrable terminal moment. -/
theorem brownian_sup_moment_le_two_mul_terminal_moment_provider :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ T : ℝ≥0, 0 < T → ∀ p : ℝ, 0 < p →
        Integrable (fun w : C(ℝ≥0, ℝ) => |w T| ^ p) (W : Measure C(ℝ≥0, ℝ)) ∧
        Integrable (fun w : C(ℝ≥0, ℝ) => ‖w.restrict (Set.Icc 0 T)‖ ^ p)
          (W : Measure C(ℝ≥0, ℝ)) ∧
        (∫ w : C(ℝ≥0, ℝ), ‖w.restrict (Set.Icc 0 T)‖ ^ p ∂(W : Measure C(ℝ≥0, ℝ))) ≤
          2 * ∫ w : C(ℝ≥0, ℝ), |w T| ^ p ∂(W : Measure C(ℝ≥0, ℝ)) := by
  intro W hW T hT p hp
  have hmeval : Measurable (fun w : C(ℝ≥0, ℝ) => w T) :=
    ContinuousMap.measurable_eval T
  have hmneg : Measurable (fun w : C(ℝ≥0, ℝ) => -w) := by fun_prop
  let Wneg : ProbabilityMeasure C(ℝ≥0, ℝ) := W.map (fun w => -w)
  -- Negation preserves the Brownian finite-dimensional laws and path continuity.
  have hWneg : IsBrownianReal (fun u w => w u) (Wneg : Measure C(ℝ≥0, ℝ)) := by
    refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall (fun w => w.continuous)⟩
    have hmI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun u => w u)) :=
      Measurable.of_eval (fun i => ContinuousMap.measurable_eval (i : ℝ≥0))
    refine ⟨hmI.aemeasurable, ?_⟩
    change ((W : Measure C(ℝ≥0, ℝ)).map (fun w => -w)).map
      (fun w => I.restrict (fun u => w u)) = _
    rw [Measure.map_map hmI hmneg]
    exact (hW.neg.toIsPreBrownianReal.hasLaw I).map_eq
  have hnegmap (A : Set C(ℝ≥0, ℝ)) :
      (Wneg : Measure C(ℝ≥0, ℝ)) A = (W : Measure C(ℝ≥0, ℝ))
        ((fun w : C(ℝ≥0, ℝ) => -w) ⁻¹' A) :=
    (Homeomorph.neg C(ℝ≥0, ℝ)).measurableEmbedding.map_apply _ A
  -- Reflection for the two signs bounds the maximum tail by two terminal tails.
  have htail (a : ℝ) (ha : 0 < a) :
      (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ ‖w.restrict (Icc 0 T)‖} ≤
        2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ |w T|} := by
    have hevent : {w : C(ℝ≥0, ℝ) | a ≤ ‖w.restrict (Icc 0 T)‖} =
        {w | ∃ u ≤ T, a ≤ w u} ∪ {w | ∃ u ≤ T, a ≤ -w u} := by
      ext w
      exact continuousPath_abs_max_ge_iff w T a
    have hneg := PathLaws.brownian_reflection_principle_provider Wneg hWneg T hT a ha
    simp only [hnegmap, Set.preimage_ofPred_eq, ContinuousMap.neg_apply] at hneg
    have hdis : Disjoint {w : C(ℝ≥0, ℝ) | a ≤ w T} {w | a ≤ -w T} := by
      rw [Set.disjoint_left]
      intro w hw hw'
      change a ≤ w T at hw
      change a ≤ -w T at hw'
      linarith only [hw, hw', ha]
    have hterminal : {w : C(ℝ≥0, ℝ) | a ≤ |w T|} =
        {w | a ≤ w T} ∪ {w | a ≤ -w T} := by
      ext w
      change a ≤ |w T| ↔ a ≤ w T ∨ a ≤ -w T
      exact le_abs
    rw [hevent, hterminal, measure_union hdis (measurableSet_le measurable_const hmeval.neg)]
    calc
      _ ≤ (W : Measure C(ℝ≥0, ℝ)) {w | ∃ u ≤ T, a ≤ w u} +
          (W : Measure C(ℝ≥0, ℝ)) {w | ∃ u ≤ T, a ≤ -w u} := measure_union_le _ _
      _ = 2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ w T} +
          2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ -w T} := by
        rw [PathLaws.brownian_reflection_principle_provider W hW T hT a ha, hneg]
      _ = _ := (mul_add _ _ _).symm
  -- The powered layer-cake comparison includes finiteness of the maximum moment.
  have hint := brownian_terminal_abs_rpow_integrable W hW T p hp
  refine ⟨hint, ?_⟩
  exact integrable_rpow_le_of_tail_le_two (W : Measure C(ℝ≥0, ℝ))
    (fun w => ‖w.restrict (Icc 0 T)‖) (fun w => |w T|)
    (ContinuousMap.continuous_restrict (Icc 0 T)).norm.measurable
    (by simpa only [Real.norm_eq_abs] using hmeval.norm)
    (fun _ => norm_nonneg _) (fun _ => abs_nonneg _) p hp htail hint

end PathLaws
