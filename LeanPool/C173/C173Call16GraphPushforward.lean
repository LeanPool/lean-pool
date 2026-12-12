/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PhysicalSolutionGraph
public import LeanPool.C173.C173ObservedDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Full hidden-state law, then pushforward through the unweighted readout
The graph supports the actual state minus its own forcing on each realization.
The two paths are not identified on the sample spaces. -/

@[expose] public section
open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace C173.Call16
open C173.Pathwise

noncomputable section

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]

/-- The continuous map recovering the full state, not merely the sum. -/
def graphState {H : ℝ} (q : SolutionTriple ι H) : StatePath ι H := q.2 + q.1.2

/-- If the two joint input maps have one law and the exact integral
equation holds a.e. on both spaces, their *full states* have one law. -/
theorem stateLaw_eq_of_graph {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {μ : Measure Ω} {ν : Measure Ω'}
    {input : Ω → (ι → ℝ) × StatePath ι H}
    {input' : Ω' → (ι → ℝ) × StatePath ι H}
    {y : Ω → StatePath ι H} {y' : Ω' → StatePath ι H}
    {inputLaw : Measure ((ι → ℝ) × StatePath ι H)}
    (hi : HasLaw input inputLaw μ) (hi' : HasLaw input' inputLaw ν)
    (hymeas : AEMeasurable y μ) (hymeas' : AEMeasurable y' ν)
    (hy : ∀ᵐ w ∂μ, (input w, y w) ∈ shiftedSolutionGraph hH K g h)
    (hy' : ∀ᵐ w ∂ν, (input' w, y' w) ∈ shiftedSolutionGraph hH K g h) :
    μ.map (fun w ↦ y w + (input w).2) =
      ν.map (fun w ↦ y' w + (input' w).2) := by
  let q : Ω → SolutionTriple ι H := fun w ↦ (input w, y w)
  let q' : Ω' → SolutionTriple ι H := fun w ↦ (input' w, y' w)
  have hm : AEMeasurable q μ := hi.aemeasurable.prodMk hymeas
  have hm' : AEMeasurable q' ν := hi'.aemeasurable.prodMk hymeas'
  have hs := (shiftedSolutionGraph_closed hH K g h).measurableSet
  have hmapped : (μ.map q).map Prod.fst = (ν.map q').map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.aemeasurable : AEMeasurable _ (μ.map q)) hm,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_fst.aemeasurable : AEMeasurable _ (ν.map q')) hm']
    exact hi.map_eq.trans hi'.map_eq.symm
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have heq : μ.map q = ν.map q' :=
    measure_eq_of_supported_injective_projection hs continuous_fst
      (shiftedSolutionGraph_injOn hH K g h hg)
      ((ae_map_iff hm hs).2 hy) ((ae_map_iff hm' hs).2 hy') hmapped
  have hout : Measurable (graphState : SolutionTriple ι H → StatePath ι H) :=
    (continuous_snd.add (continuous_snd.comp continuous_fst)).measurable
  change μ.map (graphState ∘ q) = ν.map (graphState ∘ q')
  rw [← AEMeasurable.map_map_of_aemeasurable hout.aemeasurable hm,
    ← AEMeasurable.map_map_of_aemeasurable hout.aemeasurable hm', heq]

/-- Pulling a density back along the physical state realization and then
taking the state law is the same as weighting the state law itself. -/
theorem map_density_of_state {P : Type*} [MeasurableSpace P] {μ : Measure Ω}
    {X : Ω → P} (hX : AEMeasurable X μ) {r : P → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity (r ∘ X)).map X = (μ.map X).withDensity r := by
  ext s hs
  have hs' : NullMeasurableSet (X ⁻¹' s) μ := hX.nullMeasurableSet_preimage hs
  rw [Measure.map_apply_of_aemeasurable
      (hX.mono_ac (withDensity_absolutelyContinuous μ (r ∘ X))) hs,
    withDensity_apply₀ _ hs', withDensity_apply _ hs,
    ← lintegral_indicator₀ hs', ← lintegral_indicator hs,
    lintegral_map' (hr.indicator hs).aemeasurable hX]
  apply lintegral_congr
  intro w
  by_cases hw : X w ∈ s <;> simp [Set.indicator, hw]

/-- Observed consequence of the full-path identity with this particular
unweighted readout; the conditional kernel is that of the reference. -/
theorem observed_of_full_likelihood {H : ℝ}
    {Qfull Pfull : Measure (StatePath ι H)} [IsFiniteMeasure Qfull]
    {r : StatePath ι H → ℝ≥0∞} (hr : Measurable r)
    (hfull : Pfull = Qfull.withDensity r) :
    let obs : StatePath ι H → C(Horizon H, ℝ) :=
      fun x ↦ unweightedReadout.comp x
    Pfull.map obs =
      (Qfull.map obs).withDensity (fun v ↦ ∫⁻ x, r x ∂condDistrib id obs Qfull v) := by
  dsimp only
  rw [hfull]
  have hobs : Measurable (fun x : StatePath ι H ↦ unweightedReadout.comp x) :=
    (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  exact C173.RootDensity.observed_withDensity Qfull hobs hr

end
end C173.Call16
