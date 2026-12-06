/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173BrownianInputLaw
public import LeanPool.C173.C173PhysicalObservation
public import LeanPool.C173.C173SolutionGraph
import Mathlib.Tactic.FunProp

/-! The physical quartic paths lie almost surely in the checked solution graph. -/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace C173.Pathwise

noncomputable section

variable {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The law transfer still applies to a.e. measurable continuous shifted paths. -/
theorem solutionReadout_law_eq_aeMeasurable {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {μ : Measure Ω} {ν : Measure Ω'}
    {input : Ω → (ι → ℝ) × StatePath ι H} {input' : Ω' → (ι → ℝ) × StatePath ι H}
    {y : Ω → StatePath ι H} {y' : Ω' → StatePath ι H}
    {inputLaw : Measure ((ι → ℝ) × StatePath ι H)}
    (hi : HasLaw input inputLaw μ) (hi' : HasLaw input' inputLaw ν)
    (hym : AEMeasurable y μ) (hym' : AEMeasurable y' ν)
    (hy : ∀ᵐ w ∂μ, (input w, y w) ∈ shiftedSolutionGraph hH K g h)
    (hy' : ∀ᵐ w ∂ν, (input' w, y' w) ∈ shiftedSolutionGraph hH K g h) :
    ∃ law : Measure C(Horizon H, ℝ),
      HasLaw (fun w ↦ solutionReadout (input w, y w)) law μ ∧
      HasLaw (fun w ↦ solutionReadout (input' w, y' w)) law ν := by
  have hm : ∀ᵐ w ∂μ, (input w, hym.mk y w) ∈ shiftedSolutionGraph hH K g h := by
    filter_upwards [hy, hym.ae_eq_mk] with w hwy hw
    exact hw ▸ hwy
  have hm' : ∀ᵐ w ∂ν, (input' w, hym'.mk y' w) ∈ shiftedSolutionGraph hH K g h := by
    filter_upwards [hy', hym'.ae_eq_mk] with w hwy hw
    exact hw ▸ hwy
  obtain ⟨law, h₁, h₂⟩ := solutionReadout_law_eq hH K g h hg hi hi'
    (fun t ↦ (ContinuousMap.measurable_eval t).comp hym.measurable_mk)
    (fun t ↦ (ContinuousMap.measurable_eval t).comp hym'.measurable_mk) hm hm'
  refine ⟨law, h₁.congr ?_, h₂.congr ?_⟩
  · filter_upwards [hym.ae_eq_mk] with w hw
    exact congrArg (fun p ↦ solutionReadout (input w, p)) hw
  · filter_upwards [hym'.ae_eq_mk] with w hw
    exact congrArg (fun p ↦ solutionReadout (input' w, p)) hw

end

end C173.Pathwise

namespace C173.GibbsQuarticPath

open Pathwise (Horizon StatePath extendPath solutionReadout shiftedSolutionGraph)

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- Restrict a coordinate path to the selected real-time horizon. -/
def segment (H : ℝ) (F : Ω → ℝ → ι → ℝ) (w : Ω) : StatePath ι H := by
  classical
  exact if hc : Continuous (fun t : Horizon H ↦ F w t) then ⟨_, hc⟩ else 0

omit [Fintype ι] in
private theorem segment_ae_eval {H : ℝ} {F : Ω → ℝ → ι → ℝ}
    (hF : ∀ᵐ w ∂μ, ContinuousOn (F w) (Icc 0 H)) :
    ∀ᵐ w ∂μ, ∀ t : Horizon H, segment H F w t = F w t := by
  classical
  filter_upwards [hF] with w hw t
  have hc : Continuous (fun t : Horizon H ↦ F w t) :=
    continuousOn_iff_continuous_domRestrict.mp hw
  simp [segment, hc]

omit [Fintype ι] in
private theorem aemeasurable_statePath [Finite ι] {H : ℝ} (hH : 0 ≤ H) {F : Ω → StatePath ι H}
    (hF : ∀ t, AEMeasurable (fun w ↦ F w t) μ) : AEMeasurable F μ := by
  let : Nonempty (Horizon H) := ⟨⟨0, le_rfl, hH⟩⟩
  let f (w : Ω) (i : ι) : C(Horizon H, ℝ) :=
    (⟨fun x : ι → ℝ ↦ x i, continuous_apply i⟩ : C(ι → ℝ, ℝ)).comp (F w)
  have hf (i : ι) : AEMeasurable (fun w ↦ f w i) μ := by
    apply aemeasurable_continuousPath
    intro t
    exact (measurable_pi_apply i).comp_aemeasurable (hF t)
  have hp : Measurable (ContinuousMap.pi : (ι → C(Horizon H, ℝ)) → StatePath ι H) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hEq : (fun w ↦ ContinuousMap.pi (f w)) = F := by
    funext w
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← hEq]
  exact hp.comp_aemeasurable (AEMeasurable.of_eval hf)

/-- Continuous segment of the physical shifted path on the prescribed horizon. -/
def shiftedSegment (P : GibbsQuarticPath μ K g h T) (H : ℝ) : Ω → StatePath ι H :=
  segment H P.shifted

/-- Continuous segment of the scaled additive Brownian forcing. -/
def forcingSegment (P : GibbsQuarticPath μ K g h T) (H : ℝ) : Ω → StatePath ι H :=
  segment H (additiveNoise P.noise T)

/-- The actual initial-state and additive-forcing input to the solution graph. -/
def horizonInput (P : GibbsQuarticPath μ K g h T) (H : ℝ) (w : Ω) :
    (ι → ℝ) × StatePath ι H := (P.shifted w 0, P.forcingSegment H w)

private theorem shifted_continuousOn (P : GibbsQuarticPath μ K g h T) {H : ℝ}
    (hH : 0 < H) : ∀ᵐ w ∂μ, ContinuousOn (P.shifted w) (Icc 0 H) := by
  filter_upwards [P.pathwise H hH] with w hw
  exact continuousOn_pi.2
    (fun i t ht ↦ (hw.2 t ht i).continuousAt.continuousWithinAt)

/-- The bundled shifted segment agrees simultaneously at every time almost surely. -/
theorem shiftedSegment_ae_eval (P : GibbsQuarticPath μ K g h T) {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂μ, ∀ t : Horizon H, P.shiftedSegment H w t = P.shifted w t :=
  segment_ae_eval (P.shifted_continuousOn hH)

/-- The bundled forcing segment agrees simultaneously at every time almost surely. -/
theorem forcingSegment_ae_eval (P : GibbsQuarticPath μ K g h T) {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂μ, ∀ t : Horizon H, P.forcingSegment H w t = additiveNoise P.noise T w t :=
  segment_ae_eval ((P.pathwise H hH).mono fun _ hw ↦ hw.1)

private theorem forcing_aemeasurable (P : GibbsQuarticPath μ K g h T) (t : ℝ) :
    AEMeasurable (fun w ↦ additiveNoise P.noise T w t) μ := by
  apply AEMeasurable.of_eval
  intro i
  exact aemeasurable_const.mul ((P.brownian i).aemeasurable t.toNNReal)

/-- The packaged forcing is measurable up to a null set as a continuous path. -/
theorem forcingSegment_aemeasurable (P : GibbsQuarticPath μ K g h T) {H : ℝ} (hH : 0 < H) :
    AEMeasurable (P.forcingSegment H) μ := by
  apply aemeasurable_statePath hH.le
  intro t
  apply (P.forcing_aemeasurable t).congr
  filter_upwards [P.forcingSegment_ae_eval hH] with w hw
  exact (hw t).symm

/-- The packaged shifted path is measurable up to a null set as a continuous path. -/
theorem shiftedSegment_aemeasurable (P : GibbsQuarticPath μ K g h T) {H : ℝ} (hH : 0 < H) :
    AEMeasurable (P.shiftedSegment H) μ := by
  apply aemeasurable_statePath hH.le
  intro t
  have hm : AEMeasurable (fun w ↦ P.shifted w t) μ := by
    have hs := (P.state_measurable t t.property.1).aemeasurable.sub (P.forcing_aemeasurable t)
    have he : (P.state t - fun w ↦ additiveNoise P.noise T w t) =
        fun w ↦ P.shifted w t := by
      funext w
      change P.state t w - additiveNoise P.noise T w t = P.shifted w t
      rw [state, add_sub_cancel_right]
    rwa [he] at hs
  apply hm.congr
  filter_upwards [P.shiftedSegment_ae_eval hH] with w hw
  exact (hw t).symm

/-- The real-time model's a.e. differential identity supplies the exact shifted
integral equation in the solution graph, including the initial value. -/
theorem horizonInput_shiftedSegment_mem_graph (P : GibbsQuarticPath μ K g h T)
    {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂μ, (P.horizonInput H w, P.shiftedSegment H w) ∈ shiftedSolutionGraph hH.le K g h := by
  filter_upwards [P.pathwise H hH, P.shiftedSegment_ae_eval hH, P.forcingSegment_ae_eval hH]
    with w hpath hshift hforce
  intro t i
  let Y := P.shiftedSegment H w
  let Z := P.forcingSegment H w
  let f (u : ℝ) := Pathwise.drift K g h (extendPath hH.le Y u + extendPath hH.le Z u) i
  change Y t i = P.shifted w 0 i + ∫ u in 0..(t : ℝ), f u
  have hd : Continuous (fun x : ι → ℝ ↦ Pathwise.drift K g h x i) := by
    unfold Pathwise.drift
    fun_prop
  have hf : Continuous f :=
    hd.comp ((Y.continuous.comp continuous_projIcc).add (Z.continuous.comp continuous_projIcc))
  have hderiv (u : ℝ) (hu : u ∈ uIcc 0 (t : ℝ)) :
      HasDerivAt (fun s ↦ P.shifted w s i) (f u) u := by
    rw [uIcc_of_le t.property.1] at hu
    have huH : u ∈ Icc 0 H := ⟨hu.1, hu.2.trans t.property.2⟩
    dsimp only [f, extendPath, Y, Z]
    rw [projIcc_of_mem hH.le huH, hshift ⟨u, huH⟩, hforce ⟨u, huH⟩]
    exact hpath.2 u huH i
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.intervalIntegrable _ _)
  rw [hshift t, hint, add_comm, sub_add_cancel]

/-- The graph readout equals the unweighted observation simultaneously at all times. -/
theorem horizonReadout_ae_eval (P : GibbsQuarticPath μ K g h T) {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂μ, ∀ t : Horizon H,
      solutionReadout (P.horizonInput H w, P.shiftedSegment H w) t =
        ObservedWords.scalarReadout (P.state t w) := by
  filter_upwards [P.shiftedSegment_ae_eval hH, P.forcingSegment_ae_eval hH] with w hY hZ t
  change (∑ i, (P.shiftedSegment H w t i + P.forcingSegment H w t i)) =
    ∑ i, (P.shifted w t i + additiveNoise P.noise T w t i)
  rw [hY t, hZ t]

end

end C173.GibbsQuarticPath
