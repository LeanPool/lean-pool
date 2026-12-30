/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationErgodic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventMeasurability
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.BirkhoffErgodic

/-!
# Sign agreement and coordinate ergodic limits

Countably many directions share a shift-invariant event on which their two Busemann branches
agree. Coordinate ergodic limits hold simultaneously at all sites and are recorded on a separate
event. This supports the proof of Proposition 6.3 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem fixed_direction_axis_limit
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    ∀ i : Fin 2, ∀ᵐ ω ∂weightLaw μ,
      Tendsto
        (fun n : ℕ => P.plus ξ ω 0 (n • finiteEdgeStep i) / (n : ℝ))
        atTop
        (𝓝 (shapeGradient g ξ
          (((finiteEdgeStep i).1 : ℝ), ((finiteEdgeStep i).2 : ℝ)))) := by
  intro i
  let e := finiteEdgeStep i
  let T := shiftEnvironment e
  let f : WeightEnvironment → ℝ := fun ω => P.plus ξ ω 0 e
  have he : e ≠ (0 : Lattice) := by
    intro hEq
    fin_cases i <;> simp [e, finiteEdgeStep] at hEq
  -- Apply the ergodic theorem directly to the integrable edge observable.
  have hErgodic : Ergodic T (weightLaw μ) :=
    ergodic_environment_translation μ e he
  have hMeasurable : Measurable f := by
    simpa only [f, branchField, busemannPlus, ite_true] using
      measurable_branchField_fixed P ξ true 0 e
  have hMean := fixed_direction_pair_integrable_mean P ξ 0 e
  have hBirkhoff := ae_tendsto_birkhoffAverage_integral_of_ergodic
    hErgodic hMeasurable hMean.2.2.1
  have hProcessEvent : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
  -- Iterating the edge shift is translation by the corresponding lattice vector.
  have hIterate (n : ℕ) (ω : WeightEnvironment) :
      T^[n] ω = shiftEnvironment (n • e) ω := by
    funext x
    exact LPPDifferentiability.environment_translate_iterate ω e n x
  filter_upwards [hProcessEvent, hBirkhoff] with ω hω hLimit
  -- Additivity and covariance telescope the cocycle into these exact edge sums.
  have hTelescoping (n : ℕ) :
      P.plus ξ ω 0 (n • e) = birkhoffSum T f n ω := by
    have hAdd := (P.cocycles_on_event ω hω ξ).2.2.1
    induction n with
    | zero =>
        have hZero := hAdd 0 0 0
        simp only [zero_nsmul, birkhoffSum_zero_apply]
        linarith only [hZero]
    | succ n ih =>
        rw [birkhoffSum_succ_apply, ← ih, hIterate]
        have hCov := (P.covariance_on_event ω hω ξ 0 e (n • e)).2
        have hAddStep := hAdd 0 (n • e) (n • e + e)
        simp only [zero_add, add_comm e (n • e)] at hCov
        change P.plus ξ ω 0 (n • e) + P.plus ξ ω (n • e) (n • e + e) =
          P.plus ξ ω 0 (n • e + e) at hAddStep
        simpa only [succ_nsmul, hCov, f] using hAddStep.symm
  have hAverage (n : ℕ) :
      P.plus ξ ω 0 (n • e) / (n : ℝ) = birkhoffAverage ℝ T f n ω := by
    rw [birkhoffAverage, ← hTelescoping]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  -- Substitute the prescribed mean from `eq:mean` after telescoping.
  have hMeanValue : (∫ ω, f ω ∂weightLaw μ) =
      shapeGradient g ξ ((e.1 : ℝ), (e.2 : ℝ)) := by
    simpa only [f, Prod.fst_zero, Prod.snd_zero, sub_zero] using hMean.2.2.2
  simpa only [← hAverage, hMeanValue] using hLimit

private theorem fixed_direction_edge_birkhoff_limit
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction)
    (e : Lattice) (he : e = e₁ ∨ e = e₂) :
    ∀ᵐ ω ∂weightLaw μ,
      Tendsto
        (fun n : ℕ => P.plus ξ ω 0 ((n : ℤ) • e) / (n : ℝ))
        atTop (𝓝 (shapeGradient g ξ ((e.1 : ℝ), (e.2 : ℝ)))) := by
  rcases he with he | he
  · subst e
    simpa [finiteEdgeStep, latticeEast] using fixed_direction_axis_limit P ξ 0
  · subst e
    simpa [finiteEdgeStep, latticeNorth] using fixed_direction_axis_limit P ξ 1

private theorem measurable_fixed_direction_edge_limit
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction)
    (z e : Lattice) :
    MeasurableSet {ω : WeightEnvironment |
      Tendsto
        (fun n : ℕ => P.plus ξ (shiftEnvironment z ω) 0 ((n : ℤ) • e) / (n : ℝ))
        atTop (𝓝 (shapeGradient g ξ ((e.1 : ℝ), (e.2 : ℝ))))} := by
  apply measurableSet_tendsto
  intro n
  have hArguments : Measurable
      (fun ω : WeightEnvironment => (ξ, shiftEnvironment z ω, (0 : Lattice),
        (n : ℤ) • e)) :=
    measurable_const.prodMk
      ((environmentTranslationEquiv z).measurable.prodMk
        (measurable_const.prodMk measurable_const))
  have hNumerator : Measurable (fun ω : WeightEnvironment =>
      P.plus ξ (shiftEnvironment z ω) 0 ((n : ℤ) • e)) := by
    simpa only [branchField, busemannPlus, ite_true] using
      measurable_branchField_comp P true _ hArguments
  exact hNumerator.div measurable_const

/-- The sign-equality and directional Birkhoff events in equation `eq:erg`. The sign event is
shift invariant; convergence of the coordinate ergodic averages is kept separate. -/
theorem Proof.ergodic_events
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    MeasurableSet (signEqualityEvent P D) ∧
    weightLaw μ (signEqualityEvent P D) = 1 ∧
    (∀ (z : Lattice) (ω : WeightEnvironment),
      shiftEnvironment z ω ∈ signEqualityEvent P D ↔
        ω ∈ signEqualityEvent P D) ∧
    MeasurableSet (birkhoffEvent P D) ∧
    weightLaw μ (birkhoffEvent P D) = 1 := by
  classical
  have _ := hμ
  have _ := hneg
  have _ := hpos
  have _ := hShape
  have _ := hDdense
  have : Countable {ξ : Direction // ξ ∈ D} := hDcount.to_subtype
  have : Countable {e : Lattice // e = e₁ ∨ e = e₂} := inferInstance
  have hSignEventEq :=
    signEqualityEvent_eq_inter P D
  have hSignMeasurable := measurable_sign_equality_event P D hDcount
  have hProcessEvent : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
  have hEachSign : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ∀ ξ : {ξ : Direction // ξ ∈ D}, ω ∈ fixedDirectionSignEvent P ξ := by
    apply ae_all_iff.mpr
    intro ξ
    exact (mem_ae_iff_prob_eq_one
      (Proof.fixed_direction_sign_agreement P ξ).1).2
        (Proof.fixed_direction_sign_agreement P ξ).2.1
  -- Countable intersection preserves the full measure of the sign event.
  have hSignAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ signEqualityEvent P D := by
    rw [hSignEventEq]
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    filter_upwards [hProcessEvent, hEachSign] with ω hω hξ
    exact ⟨hω, hξ⟩
  have hSignInvariant := sign_equality_event_shift_iff P D
  have hBirkhoffEventEq :
      birkhoffEvent P D = P.event ∩
        ⋂ z : Lattice, ⋂ ξ : {ξ : Direction // ξ ∈ D},
          ⋂ e : {e : Lattice // e = e₁ ∨ e = e₂},
            {ω : WeightEnvironment |
              Tendsto
                (fun n : ℕ => P.plus ξ (shiftEnvironment z ω) 0
                  ((n : ℤ) • e.val) / (n : ℝ))
                atTop
                (𝓝 (shapeGradient g ξ ((e.val.1 : ℝ), (e.val.2 : ℝ))))} := by
    -- Replace the direction and axis implications by countable subtypes.
    ext ω
    simp only [birkhoffEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hLimits⟩
      refine ⟨hω, ?_⟩
      intro z ξ e
      exact hLimits z ξ.val ξ.property e.val e.property
    · rintro ⟨hω, hLimits⟩
      refine ⟨hω, ?_⟩
      intro z ξ hξ e he
      exact hLimits z ⟨ξ, hξ⟩ ⟨e, he⟩
  have hBirkhoffMeasurable : MeasurableSet (birkhoffEvent P D) := by
    rw [hBirkhoffEventEq]
    exact P.measurable_event.inter (MeasurableSet.iInter fun z =>
      MeasurableSet.iInter fun ξ => MeasurableSet.iInter fun e =>
        measurable_fixed_direction_edge_limit P ξ z e.val)
  have hShiftedLimits : ∀ (z : Lattice) (ξ : {ξ : Direction // ξ ∈ D})
      (e : {e : Lattice // e = e₁ ∨ e = e₂}),
      ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
        Tendsto
          (fun n : ℕ => P.plus ξ (shiftEnvironment z ω) 0
            ((n : ℤ) • e.val) / (n : ℝ))
          atTop
          (𝓝 (shapeGradient g ξ ((e.val.1 : ℝ), (e.val.2 : ℝ)))) := by
    -- Each lattice translate preserves the independent, identically distributed environment law.
    intro z ξ e
    exact (measurePreserving_environmentTranslationEquiv μ z).quasiMeasurePreserving.ae
      (fixed_direction_edge_birkhoff_limit P ξ e.val e.property)
  have hAllLimits : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ∀ (z : Lattice) (ξ : {ξ : Direction // ξ ∈ D})
        (e : {e : Lattice // e = e₁ ∨ e = e₂}),
        Tendsto
          (fun n : ℕ => P.plus ξ (shiftEnvironment z ω) 0
            ((n : ℤ) • e.val) / (n : ℝ))
          atTop
          (𝓝 (shapeGradient g ξ ((e.val.1 : ℝ), (e.val.2 : ℝ)))) := by
    -- Intersect over sites, directions and the two coordinate edges.
    apply ae_all_iff.mpr
    intro z
    apply ae_all_iff.mpr
    intro ξ
    apply ae_all_iff.mpr
    intro e
    exact hShiftedLimits z ξ e
  have hBirkhoffAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ birkhoffEvent P D := by
    rw [hBirkhoffEventEq]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    filter_upwards [hProcessEvent, hAllLimits] with ω hω hLimits
    exact ⟨hω, hLimits⟩
  exact ⟨hSignMeasurable,
    (mem_ae_iff_prob_eq_one hSignMeasurable).1 hSignAE,
    hSignInvariant,
    hBirkhoffMeasurable,
    (mem_ae_iff_prob_eq_one hBirkhoffMeasurable).1 hBirkhoffAE⟩

end LPP.NoThreeGeodesics
