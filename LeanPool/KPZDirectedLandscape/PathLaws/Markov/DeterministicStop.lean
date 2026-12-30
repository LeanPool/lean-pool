/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.Uniqueness

/-! # Deterministic stop -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Fixed-time future increments have the original path law, as used for the
reflection input to `lem:BBest`. -/
theorem map_brownianIncrementPath (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (r : ℝ≥0) :
    W.toMeasure.map (brownianIncrementPath r) = W.toMeasure := by
  have hm : Measurable (brownianIncrementPath r) :=
    ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval (r + u)).sub (ContinuousMap.measurable_eval r)
  -- Shift the Brownian finite-dimensional laws to the pushed-forward path measure.
  have hshift := hW.shift r
  have hB : IsBrownianReal (fun u w => w u)
      (W.map (brownianIncrementPath r)).toMeasure := by
    constructor
    · constructor
      intro I
      have hfin : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun u => w u)) :=
        Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
      refine ⟨hfin.aemeasurable, ?_⟩
      change (W.toMeasure.map (brownianIncrementPath r)).map
        (fun w => I.restrict (fun u => w u)) = _
      rw [Measure.map_map hfin hm]
      exact (hshift.hasLaw I).map_eq
    · exact Filter.Eventually.of_forall fun w => w.continuous
  -- The accepted uniqueness theorem identifies the whole continuous-path law.
  exact congrArg ProbabilityMeasure.toMeasure
    (Provider.brownian_coordinate_law_eq (W.map (brownianIncrementPath r)) W hB hW)

/-- Restricting to a fixed-past event only scales the future increment law.
This is the deterministic-time Markov input to the reflection proof of `lem:BBest`. -/
theorem map_brownianIncrementPath_restrict
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (r : ℝ≥0) (E : Set C(ℝ≥0, ℝ))
    (hE : MeasurableSet[brownianNaturalFiltration r] E) :
    (W.toMeasure.restrict E).map (brownianIncrementPath r) =
      (W.toMeasure E) • W.toMeasure := by
  have hm : Measurable (brownianIncrementPath r) :=
    ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval (r + u)).sub (ContinuousMap.measurable_eval r)
  -- Express both past events and future path events through their coordinates.
  have hEc : MeasurableSet[MeasurableSpace.comap
      (fun w : C(ℝ≥0, ℝ) => fun u : Iic r => w u) inferInstance] E := by
    change MeasurableSet[Filtration.natural (fun u (w : C(ℝ≥0, ℝ)) => w u)
      (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable) r] E at hE
    rw [Filtration.natural_eq_comap] at hE
    exact hE
  have hcomap : (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap
      (fun w : C(ℝ≥0, ℝ) => fun u => w u) =
      (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) := by
    simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def] using
      (ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := ℝ≥0) (Y := ℝ)).symm
  have hind := hW.toIsPreBrownianReal.indepFun_shift r
  -- Independence evaluates the restricted pushforward on each measurable event.
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap
      (fun w : C(ℝ≥0, ℝ) => fun u => w u)] A := hcomap.symm ▸ hA
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  have hf : MeasurableSet[MeasurableSpace.comap
      (fun w : C(ℝ≥0, ℝ) => fun u => w (r + u) - w r)
      (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ))]
      ((brownianIncrementPath r) ⁻¹' ((fun w : C(ℝ≥0, ℝ) => fun u => w u) ⁻¹' A')) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A', hA', rfl⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), smul_apply,
    smul_eq_mul]
  rw [hind.meas_inter hf hEc, mul_comm]
  congr 1
  exact (Measure.map_apply hm hA).symm.trans
    (congrArg (fun μ : Measure C(ℝ≥0, ℝ) => μ _) (map_brownianIncrementPath W hW r))

end PathLaws
