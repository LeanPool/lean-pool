/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryLiftedFlow
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Continuous based Brownian law and its full-path shift -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C201.AppendixB

/-- The space of continuous real paths on nonnegative time that start at zero. -/
abbrev ScalarBrownianPath :=
  HalfLinePath ℝ

/-- Sends a continuous based real path to its family of time evaluations. -/
def scalarBrownianPathEvaluations (w : ScalarBrownianPath) : ℝ≥0 → ℝ := fun t => w.1 t

theorem measurable_scalarBrownianPathEvaluations : Measurable scalarBrownianPathEvaluations :=
  .of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_subtype_coe

private theorem measurableSpace_eq_evalComap :
    MeasurableSpace.comap scalarBrownianPathEvaluations inferInstance =
      (inferInstance : MeasurableSpace ScalarBrownianPath) := by
  change
    MeasurableSpace.comap (fun (w : ScalarBrownianPath) (t : ℝ≥0) => w.1 t) inferInstance = _
  rw [MeasurableSpace.comap_process_pi]
  change
    (⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : ScalarBrownianPath => w.1 t) inferInstance) =
      MeasurableSpace.comap Subtype.val
        (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ))
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

theorem map_scalarBrownianPathEvaluations_injective :
    Function.Injective (Measure.map scalarBrownianPathEvaluations) := by
  intro μ ν h
  apply Measure.ext
  intro A hA
  have hAc :
    @MeasurableSet ScalarBrownianPath
      (MeasurableSpace.comap scalarBrownianPathEvaluations inferInstance) A :=
    measurableSpace_eq_evalComap.symm ▸ hA
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  simpa only [Measure.map_apply measurable_scalarBrownianPathEvaluations hU] using
    congrArg (fun κ : Measure (ℝ≥0 → ℝ) => κ U) h

/-- Equality of every finite-time projection determines the law on the whole based path. -/
theorem scalarBrownianPathLaw_ext {μ ν : Measure ScalarBrownianPath}
    [IsFiniteMeasure ν]
    (h :
      ∀ I : Finset ℝ≥0,
        μ.map (fun w : ScalarBrownianPath => I.restrict (w.1 ·)) =
          ν.map (fun w : ScalarBrownianPath => I.restrict (w.1 ·))) :
    μ = ν := by
  apply map_scalarBrownianPathEvaluations_injective
  have hμ :=
    isProjectiveLimit_map (P := μ) (X := fun t (w : ScalarBrownianPath) => w.1 t)
      measurable_scalarBrownianPathEvaluations.aemeasurable
  have hν :=
    isProjectiveLimit_map (P := ν) (X := fun t (w : ScalarBrownianPath) => w.1 t)
      measurable_scalarBrownianPathEvaluations.aemeasurable
  simp_rw [h] at hμ
  exact hμ.unique hν

/-- Package a measurable-coordinate Brownian process into its genuine law on
origin-based continuous trajectories. A measurable conull event provides one
whole continuous path, and its values are unchanged almost surely at every time. -/
theorem exists_basedBrownianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ W : Measure ScalarBrownianPath,
      ∃ F : Ω → ScalarBrownianPath,
        Measurable F ∧
          P.map F = W ∧
            (∀ᵐ ω ∂P, ∀ t, (F ω).1 t = B t ω) ∧
              IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) W := by
  classical
  have hGood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 := hB.cont.and hB.eval_zero_ae_eq_zero
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
  have good {ω : Ω} (hw : ω ∉ N) : Continuous (B · ω) ∧ B 0 ω = 0 := by
    by_contra hbad
    exact hw (hN hbad)
  let F (ω : Ω) : ScalarBrownianPath :=
    if hw : ω ∉ N then ⟨⟨fun t => B t ω, (good hw).1⟩, (good hw).2⟩ else ⟨0, rfl⟩
  have hF : Measurable F := by
    change Measurable fun ω => (⟨(F ω).1, (F ω).2⟩ : ScalarBrownianPath)
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have h : (fun ω => (F ω).1 t) = N.piecewise (fun _ => 0) (B t) := by
      funext ω
      by_cases hw : ω ∈ N <;> simp [F, hw]
    rw [h]
    exact Measurable.piecewise hNm measurable_const (hm t)
  have hFB : ∀ᵐ ω ∂P, ∀ t, (F ω).1 t = B t ω := by
    have hNae : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hN0)
    filter_upwards [hNae] with ω hω
    intro t
    simp [F, hω]
  refine ⟨P.map F, F, hF, rfl, hFB, ⟨fun I => ?_⟩⟩
  let ev (w : ScalarBrownianPath) : I → ℝ := fun t => w.1 t
  have hev : Measurable ev :=
    .of_eval fun t => (ContinuousMap.measurable_eval (t : ℝ≥0)).comp measurable_subtype_coe
  refine ⟨hev.aemeasurable, ?_⟩
  change (P.map F).map ev = BrownianReal.projectiveFamily I
  rw [Measure.map_map hev hF]
  refine (Measure.map_congr ?_).trans (hB.hasLaw I).map_eq
  filter_upwards [hFB] with ω hω
  funext t
  exact hω t

/-- Full compact-open path-law invariance follows from the literal finite-dimensional
Brownian shift law. -/
theorem measurePreserving_basedBrownianShift {W : Measure ScalarBrownianPath}
    (hW : IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) W) (s : ℝ≥0) :
    MeasurePreserving (halfLineIncrementShift s) W W := by
  let _ : IsProbabilityMeasure W := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hshift : Measurable (halfLineIncrementShift (E := ℝ) s) :=
    (continuous_halfLineIncrementShift_fixed s).measurable
  refine ⟨hshift, map_scalarBrownianPathEvaluations_injective ?_⟩
  rw [Measure.map_map measurable_scalarBrownianPathEvaluations hshift]
  have hsame :
    W.map (fun w t => (halfLineIncrementShift s w).1 t) =
      W.map scalarBrownianPathEvaluations := by
    apply
      (map_eq_iff_forall_finset_map_restrict_eq
          (measurable_scalarBrownianPathEvaluations.comp hshift).aemeasurable
          measurable_scalarBrownianPathEvaluations.aemeasurable).mpr
    intro I
    exact ((hW.shift s).hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm
  exact hsame

end C201.AppendixB
