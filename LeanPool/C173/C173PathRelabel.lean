/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PhysicalObservation
public import LeanPool.C173.C173WordRelabel
public import LeanPool.C173.C173PathUniqueness

/-! Constructive relabeling of the literal Gibbs-started C173 diffusion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173.GibbsQuarticPath

open ObservedWords

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

omit [Fintype ι] [Fintype κ] in
/-- Pullback of finite-coordinate states along an equivalence is continuous. -/
theorem continuous_pullback (e : κ ≃ ι) :
    Continuous (fun x : ι → ℝ ↦ x ∘ e) :=
  continuous_pi fun j ↦ continuous_apply (e j)

/-- Pull a literal physical realization back along the coordinate equivalence. The
probability space and the filtration are the original ones. -/
noncomputable def reindex (P : GibbsQuarticPath μ K g h T) (e : κ ≃ ι) :
    GibbsQuarticPath μ (fun i j ↦ K (e i) (e j)) (g ∘ e) (h ∘ e) T where
  noise i := P.noise (e i)
  shifted w t := P.shifted w t ∘ e
  brownian i := P.brownian (e i)
  independentCoordinates := P.independentCoordinates.precomp e.injective
  initial := by
    have hinit := (Relabel.gibbsMeasure_preserving e g h K T).fun_comp_hasLaw P.initial
    simpa only [Relabel.coordinates_apply] using hinit
  past := P.past
  past_mono := P.past_mono
  past_le := P.past_le
  adapted t ht := by
    exact (continuous_pullback e).measurable.comp (P.adapted t ht)
  future_independent t ht s hs := by
    apply indep_of_indep_of_le_right (P.future_independent t ht s hs)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ ↦ x ∘ e)
      (continuous_pullback e).measurable rfl
  noise_joint H hH := (continuous_pullback e).comp_aestronglyMeasurable (P.noise_joint H hH)
  state_joint H hH := (continuous_pullback e).comp_aestronglyMeasurable (P.state_joint H hH)
  pathwise H hH := by
    filter_upwards [P.pathwise H hH] with w hw
    refine ⟨(continuous_pullback e).comp_continuousOn hw.1, ?_⟩
    intro s hs i
    change HasDerivAt (fun v ↦ P.shifted w v (e i))
      (Pathwise.drift (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e)
        ((P.shifted w s + additiveNoise P.noise T w s) ∘ e) i) s
    rw [Pathwise.drift_reindex]
    exact hw.2 s hs (e i)

/-- On the same sample point and time, the actual relabeled state is the relabeling
of the old state. This equality includes the Brownian coordinates. -/
theorem state_reindex (P : GibbsQuarticPath μ K g h T) (e : κ ≃ ι) (t : ℝ) (w : Ω) :
    (P.reindex e).state t w = P.state t w ∘ e :=
  rfl

/-- The physical readout agrees pointwise, since it is the unweighted sum. -/
theorem scalarReadout_reindex (P : GibbsQuarticPath μ K g h T) (e : κ ≃ ι) (t : ℝ) (w : Ω) :
    scalarReadout ((P.reindex e).state t w) = scalarReadout (P.state t w) := by
  rw [state_reindex]
  exact e.sum_comp (P.state t w)

/-- Every finite-dimensional scalar observation law on the legal times is the same
for a realization and its exact relabeling. -/
theorem sameFiniteLawsOn_reindex (P : GibbsQuarticPath μ K g h T) (e : κ ≃ ι) :
    SameFiniteLawsOn μ μ (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout ((P.reindex e).state t w)) (Ici 0) := by
  intro n ts ht
  let f (w : Ω) (i : Fin n) := scalarReadout (P.state (ts i) w)
  have hread : Continuous (scalarReadout (ι := ι)) := by
    unfold scalarReadout
    exact continuous_finsetSum _ (fun i _ ↦ continuous_apply i)
  have hm : Measurable f := measurable_pi_iff.mpr fun i ↦
    hread.measurable.comp (P.state_measurable (ts i) (ht i))
  have hLaw : HasLaw f (Measure.map f μ) μ := ⟨hm.aemeasurable, rfl⟩
  refine ⟨Measure.map f μ, hLaw, ?_⟩
  have hf : (fun w i ↦ scalarReadout ((P.reindex e).state (ts i) w)) = f := by
    funext w i
    exact P.scalarReadout_reindex e (ts i) w
  rw [hf]
  exact hLaw

end C173.GibbsQuarticPath
