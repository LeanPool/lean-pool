/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux

/-! # Measure transport -/

@[expose] public section

/-!
# Transport of Brownian laws and independence

The G9 plan, helper H4, transports continuous-path Brownian laws along equality
in distribution and measure-preserving maps. Completion preserves all event
probabilities, hence also Brownian laws and finite or indexed independence.
-/

open MeasureTheory ProbabilityTheory

namespace PathLaws

attribute [local instance_reducible] NullMeasurableSpace

/-- G9 H4: equality of continuous-path laws preserves standard two-sided Brownian motion. -/
theorem IsTwoSidedBrownianReal.of_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {B : Ω → C(ℝ, ℝ)} {B' : Ω' → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P)
    (hBB' : IdentDistrib B B' P P') :
    IsTwoSidedBrownianReal B' P' := by
  -- Transfer the variance-one, zero-drift law and undo the adapter.
  have hd := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P B).mp hB
  exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider P' B').mpr
    (brownian_drift_of_identDistrib hd hBB')

/-- G9 H4: a measure-preserving pullback preserves standard two-sided Brownian motion. -/
theorem IsTwoSidedBrownianReal.comp_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {B : Ω → C(ℝ, ℝ)} {π : Ω' → Ω}
    (hB : IsTwoSidedBrownianReal B P)
    (hπ : MeasurePreserving π P' P) :
    IsTwoSidedBrownianReal (fun ω => B (π ω)) P' := by
  -- The pullback and original path have the same pushforward law.
  have hm := hB.aemeasurable_and_zero_provider.1
  have hi : IdentDistrib B (fun ω => B (π ω)) P P' := by
    refine ⟨hm, hm.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving, ?_⟩
    rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable
      (hπ.map_eq.symm ▸ hm) hπ.measurable.aemeasurable, hπ.map_eq]
  exact hB.of_identDistrib hi

/-- G9 H4: completing the sample-space measure preserves its Brownian path law. -/
theorem IsTwoSidedBrownianReal.completion
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P) :
    letI : MeasurableSpace Ω :=
      @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
    IsTwoSidedBrownianReal B P.completion := by
  -- A measurable representative stays measurable on the completion.
  have hm := hB.aemeasurable_and_zero_provider.1
  have hmc : @AEMeasurable Ω C(ℝ, ℝ) _
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
      B P.completion := by
    refine ⟨hm.mk B, ?_, hm.ae_eq_mk⟩
    exact fun _ hs => (hm.measurable_mk hs).nullMeasurableSet
  -- Completion leaves the representative's pushforward law unchanged.
  have hi : @IdentDistrib Ω (NullMeasurableSpace Ω P) C(ℝ, ℝ)
      ‹MeasurableSpace Ω› (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P) _
      B B P P.completion := by
    exact @IdentDistrib.mk Ω (NullMeasurableSpace Ω P) C(ℝ, ℝ)
      ‹MeasurableSpace Ω› (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P) _
      B B P P.completion hm hmc (by
        apply Measure.ext
        intro s hs
        rw [Measure.map_apply_of_aemeasurable hm hs,
          Measure.map_apply_of_aemeasurable hmc hs]
        exact (Measure.completion_apply P _).symm)
  exact @IsTwoSidedBrownianReal.of_identDistrib Ω (NullMeasurableSpace Ω P)
    ‹MeasurableSpace Ω› (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
    P P.completion B B hB hi

/-- G9 H4: completion preserves independence of two arbitrary random variables. -/
theorem indepFun_completion_iff
    {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (Y : Ω → F) :
    (letI : MeasurableSpace Ω :=
       @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
     IndepFun X Y P.completion) ↔ IndepFun X Y P := by
  -- Independence is expressed entirely by unchanged event probabilities.
  simp only [IndepFun, Kernel.indepFun_iff_measure_inter_preimage_eq_mul,
    ae_dirac_eq,
    Filter.eventually_pure, Kernel.const_apply]
  simp only [Measure.completion_apply P]

/-- G9 H4: completion preserves independence of an arbitrary indexed family. -/
theorem iIndepFun_completion_iff
    {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : ι → Ω → E) :
    (letI : MeasurableSpace Ω :=
       @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
     iIndepFun X P.completion) ↔ iIndepFun X P := by
  -- Each finite intersection has the same probability after completion.
  simp only [iIndepFun, Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul,
    ae_dirac_eq,
    Filter.eventually_pure, Kernel.const_apply]
  simp only [Measure.completion_apply P]

end PathLaws
