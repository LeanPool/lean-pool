/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.Provider.StrongMarkov
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Probability.Independence.Basic

/-!
# Sign symmetry of the stopped Brownian future

The reflection foundation for `lem:BBest`, using the strong Markov identity for the stopped future.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

/-- The centered Gaussian marginal gives Brownian sign symmetry at each time,
as used in the reflection foundation for `lem:BBest`. -/
private theorem measure_brownian_eval_nonneg_eq_nonpos
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (u : ℝ≥0) :
    W.toMeasure {w | 0 ≤ w u} = W.toMeasure {w | w u ≤ 0} := by
  have hplus := hW.hasLaw_eval u
  have hminus := gaussianReal_neg hplus
  calc
    W.toMeasure {w | 0 ≤ w u} = (gaussianReal 0 u) {x | 0 ≤ x} :=
      hplus.measure_eq measurableSet_Ici
    _ = W.toMeasure {w | w u ≤ 0} := by
      simpa only [neg_zero, Pi.neg_apply, neg_nonneg] using
        (hminus.measure_eq (p := fun x : ℝ => 0 ≤ x) measurableSet_Ici).symm

/-- lem:BBest, reflection foundation: the stopped future evaluated at the remaining time has sign
symmetry. -/
theorem measure_stopped_future_nonneg_eq_nonpos : ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ), IsBrownianReal
  (fun u w => w u) W.toMeasure →
    ∀ (τ : C(ℝ≥0, ℝ) → ℝ≥0) (hτ : IsStoppingTime brownianNaturalFiltration (fun w : C(ℝ≥0,
      ℝ) => (τ w : WithTop ℝ≥0))) (E : Set C(ℝ≥0, ℝ)),
      MeasurableSet[hτ.measurableSpace] E → ∀ T : ℝ≥0,
        W.toMeasure (E ∩ {w | 0 ≤ (brownianIncrementPath (τ w) w) (T - τ w)}) =
          W.toMeasure (E ∩ {w | (brownianIncrementPath (τ w) w) (T - τ w) ≤ 0}) := by
  classical
  intro W hW τ hτ E hE T
  let D := fun w => brownianIncrementPath (τ w) w
  let X := fun w => (τ w, E.indicator (1 : C(ℝ≥0, ℝ) → ℝ) w)
  -- Keep both the stopping time and the event indicator on the stopped side.
  have hτmeas : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hXstop : Measurable[hτ.measurableSpace] X := by
    let : MeasurableSpace C(ℝ≥0, ℝ) := hτ.measurableSpace
    exact hτmeas.prodMk (measurable_one.indicator hE)
  have hX : Measurable X := hXstop.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hD, hIndep⟩ := PathLaws.brownian_strong_markov_provider W hW τ hτ
  -- Independence identifies the joint law with the product of its marginals.
  have hXD : IndepFun X D W.toMeasure :=
    (IndepFun_iff_Indep X D W.toMeasure).2
      (indep_of_indep_of_le_left hIndep hXstop.comap_le)
  have hjoint : W.toMeasure.map (fun w => (X w, D w)) =
      (W.toMeasure.map X).prod W.toMeasure := by
    rw [hXD.map_prod_eq_prod_map_map hX.aemeasurable hD.aemeasurable, hD.map_eq]
  -- Joint evaluation is measurable even though the remaining time is random.
  let Splus : Set ((ℝ≥0 × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | q.1.2 = 1 ∧ 0 ≤ q.2 (T - q.1.1)}
  let Sminus : Set ((ℝ≥0 × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | q.1.2 = 1 ∧ q.2 (T - q.1.1) ≤ 0}
  have heval : Continuous (fun q : (ℝ≥0 × ℝ) × C(ℝ≥0, ℝ) =>
      q.2 (T - q.1.1)) :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst.fst))
  have hp : MeasurableSet Splus :=
    (measurable_fst.snd (measurableSet_singleton (1 : ℝ))).inter
      (measurableSet_le measurable_const heval.measurable)
  have hm : MeasurableSet Sminus :=
    (measurable_fst.snd (measurableSet_singleton (1 : ℝ))).inter
      (measurableSet_le heval.measurable measurable_const)
  -- In each product slice the remaining time is fixed, so Gaussian symmetry applies.
  have hprod : ((W.toMeasure.map X).prod W.toMeasure) Splus =
      ((W.toMeasure.map X).prod W.toMeasure) Sminus := by
    rw [Measure.prod_apply hp, Measure.prod_apply hm]
    apply lintegral_congr
    intro q
    change W.toMeasure {w | q.2 = 1 ∧ 0 ≤ w (T - q.1)} =
      W.toMeasure {w | q.2 = 1 ∧ w (T - q.1) ≤ 0}
    by_cases hq : q.2 = 1
    · simp only [hq, true_and]
      exact measure_brownian_eval_nonneg_eq_nonpos W hW (T - q.1)
    · simp only [hq, false_and, ofPred_false, measure_empty]
  -- Pull the two joint events back to the original stopped-future events.
  have hpullplus : (fun w => (X w, D w)) ⁻¹' Splus =
      E ∩ {w | 0 ≤ (brownianIncrementPath (τ w) w) (T - τ w)} := by
    ext w
    simp only [mem_preimage, Splus, X, D, mem_ofPred_eq, mem_inter_iff,
      indicator_eq_one_iff_mem ℝ]
  have hpullminus : (fun w => (X w, D w)) ⁻¹' Sminus =
      E ∩ {w | (brownianIncrementPath (τ w) w) (T - τ w) ≤ 0} := by
    ext w
    simp only [mem_preimage, Sminus, X, D, mem_ofPred_eq, mem_inter_iff,
      indicator_eq_one_iff_mem ℝ]
  rw [← hpullplus, ← hpullminus,
    ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hD.aemeasurable) hp,
    ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hD.aemeasurable) hm,
    hjoint]
  exact hprod

end PathLaws
