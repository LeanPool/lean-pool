/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.BackwardIndependence
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.CommonEvent
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.DirectionalLimits
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.FixedFieldData
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.JointMeasurability
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField

/-!
# Canonical directional process laws

A single pair of strong fields, evaluated on the environment coordinate, satisfies the
stationary directional process assumptions. One invariant event carries its algebraic laws, edge
orders and directional limits from Theorem A.1(e)-(g) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry.Canonical

/-- The cocycle, mean, order and limit laws for directional fields built from one
canonical pair. These properties are stated in Theorem A.1(c)-(g) of
arXiv:1908.09040v3 and support Theorem A.4(e). -/
abbrev HasCanonicalDirectionalLaws
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (Bm Bp : StrongField μ)
    (ι : InteriorDirection → Bool → CoalescingTilt μ) : Prop := by
  let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
  let P : Measure ProcessSample := (environmentLaw μ).map lift
  let BL := fun ξ sign x y q =>
    directionalBusemannField Bm Bp ι ξ sign x y (processEnvironment q)
  exact HasNegativePartMomentAbove μ 1 ∧ HasPositivePartMomentAbove μ 2 ∧
    ∃ C : Set ProcessSample,
      P.map processEnvironment = environmentLaw μ ∧
      (∀ z : Lattice, P.map (processShift z) = P) ∧
      Measurable
        (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
          BL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
      (∀ I : Set Lattice,
        IndepFun (directionalFutureVariables I BL) (pastVariables I) P) ∧
      (∀ (ξ : InteriorDirection) (sign : Bool) (x y : Lattice),
        Integrable (BL ξ sign x y) P) ∧
      (∀ (ξ : InteriorDirection) (sign : Bool) (x : Lattice) (i : Fin 2),
        (∫ q, BL ξ sign x (x + finiteEdgeStep i) q ∂P) =
          -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val i) ∧
      (∀ (ξ ζ : InteriorDirection) (sign : Bool),
        oneSidedSupportTilt μ g hShape ξ sign =
          oneSidedSupportTilt μ g hShape ζ sign →
        ∀ (x y : Lattice) (q : ProcessSample), BL ξ sign x y q = BL ζ sign x y q) ∧
      MeasurableSet C ∧ P C = 1 ∧
      (∀ (z : Lattice) (q : ProcessSample), q ∈ C → processShift z q ∈ C) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (sign : Bool) (x y z : Lattice),
        BL ξ sign (x + z) (y + z) q = BL ξ sign x y (processShift z q)) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (sign : Bool) (x y z : Lattice),
        BL ξ sign x y q + BL ξ sign y z q = BL ξ sign x z q) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (sign : Bool),
        recoversEnvironment (processEnvironment q) (fun x y => BL ξ sign x y q)) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
        BL ξ true x (x + (1, 0)) q ≤ BL ξ false x (x + (1, 0)) q ∧
        BL ξ false x (x + (0, 1)) q ≤ BL ξ true x (x + (0, 1)) q) ∧
      (∀ q ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 → ∀ x : Lattice,
        BL ζ false x (x + (1, 0)) q ≤ BL ξ true x (x + (1, 0)) q ∧
        BL ξ true x (x + (0, 1)) q ≤ BL ζ false x (x + (0, 1)) q) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (sign : Bool) (x y : Lattice),
        Tendsto (fun ζ => BL ζ sign x y q)
          (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1})
          (𝓝 (BL ξ false x y q))) ∧
      (∀ q ∈ C, ∀ (ξ : InteriorDirection) (sign : Bool) (x y : Lattice),
        Tendsto (fun ζ => BL ζ sign x y q)
          (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1})
          (𝓝 (BL ξ true x y q)))

/-- A canonical realization of the process properties in Theorem A.1 of arXiv:1908.09040v3.
One jointly measurable, forward-measurable pair satisfies the directional process
assumptions on its zero-array lift.
The fields retain strong existence and uniqueness, use exactly the prescribed
directional tilt index, and share one measurable full invariant event carrying
all algebraic laws, edge orders, and directional limits. -/
theorem exists_canonical_directional_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) :
    ∃ Bm Bp : StrongField μ,
      BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
      WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧ OneSidedLimits μ Bm Bp ∧
      SkorokhodRealization μ Bm Bp ∧
      (∀ Bm' Bp' : StrongField μ,
        (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
          MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
          StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
        ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
          Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) ∧
      let ι := directionalTiltIndex μ hμ hmoment g hShape
      HasCanonicalDirectionalLaws μ g hShape Bm Bp ι := by
  classical
  -- Choose one canonical pair with both branches forward measurable.
  obtain ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits,
    hRealization, hUnique, hJoint, hForward⟩ :=
    exists_unique_jointly_measurable_forward_strong_busemann_process μ hμ hmoment
  have hProcess : IsTiltIndexedBusemannProcess μ Bm Bp :=
    ⟨hAgreement, hClass, hMean, hWithin, hCross, hLimits⟩
  refine ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits,
    hRealization, hUnique, ?_⟩
  let ι := directionalTiltIndex μ hμ hmoment g hShape
  let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
  let P : Measure ProcessSample := (environmentLaw μ).map lift
  let B := directionalBusemannField Bm Bp ι
  let BL := fun ξ sign x y q => B ξ sign x y (processEnvironment q)
  have hIndex (ξ : InteriorDirection) (sign : Bool) :
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val := rfl
  have hLift : Measurable lift := measurable_id.prodMk measurable_const
  have hEnvironment : Measurable processEnvironment := measurable_fst
  have hWeightLaw : P.map processEnvironment = environmentLaw μ :=
    canonical_process_lift_has_weight_law μ
  have hProjection : MeasurePreserving processEnvironment P (environmentLaw μ) :=
    ⟨hEnvironment, hWeightLaw⟩
  -- The lift commutes with every shift, giving stationarity of its law.
  have hStationary (z : Lattice) : P.map (processShift z) = P := by
    have hCommute : processShift z ∘ lift = lift ∘ environmentTranslationEquiv z := rfl
    change ((environmentLaw μ).map lift).map (processShift z) = (environmentLaw μ).map lift
    rw [Measure.map_map (measurable_processShift z) hLift, hCommute,
      ← Measure.map_map hLift (environmentTranslationEquiv z).measurable,
      (measurePreserving_environmentTranslationEquiv μ z).map_eq]
  -- Compose joint tilt measurability with the prescribed measurable direction index.
  have hDirectionalMeas (sign : Bool) (x y : Lattice) :
      Measurable (fun p : InteriorDirection × ProcessSample => BL p.1 sign x y p.2) := by
    have hMap : Measurable
        (fun p : InteriorDirection × ProcessSample => (ι p.1 sign, processEnvironment p.2)) :=
      ((measurable_directionalTiltIndex μ hμ hmoment g hShape sign).comp measurable_fst)
        |>.prodMk (hEnvironment.comp measurable_snd)
    cases sign
    · exact (hJoint x y).1.comp hMap
    · exact (hJoint x y).2.comp hMap
  have hCountableMeas : Measurable
      (fun p : (Bool × (Lattice × Lattice)) × (InteriorDirection × ProcessSample) =>
        BL p.2.1 p.1.1 p.1.2.1 p.1.2.2 p.2.2) := by
    apply measurable_from_prod_countable_right
    intro a
    exact hDirectionalMeas a.1 a.2.1 a.2.2
  have hReindex : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        ((q.2.1, (q.2.2.1, q.2.2.2.1)), (q.1, q.2.2.2.2))) := by fun_prop
  have hBLMeas := hCountableMeas.comp hReindex
  -- Reuse backward independence and fixed-field data for this same pair.
  have hBackward := directional_backward_independence_of_environment_marginal
    μ P hWeightLaw Bm Bp ι hForward
  have hFixed := canonical_directional_fixed_field_data
    μ Bm Bp ι hProcess g hShape hIndex
  have hIntegrable (ξ : InteriorDirection) (sign : Bool) (x y : Lattice) :
      Integrable (BL ξ sign x y) P :=
    hProjection.integrable_comp_of_integrable ((hFixed ξ sign).1.2.2 x y)
  have hTranslatedMean (ξ : InteriorDirection) (sign : Bool) (x : Lattice) (i : Fin 2) :
      (∫ q, BL ξ sign x (x + finiteEdgeStep i) q ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val i := by
    have hMeas := ((hFixed ξ sign).1.2.2 x (x + finiteEdgeStep i)).aestronglyMeasurable
    rw [← hWeightLaw] at hMeas
    change (∫ q, B ξ sign x (x + finiteEdgeStep i) (processEnvironment q) ∂P) = _
    rw [← integral_map hEnvironment.aemeasurable hMeas, hWeightLaw]
    exact (hFixed ξ sign).2 x i
  have hEqualGradients (ξ ζ : InteriorDirection) (sign : Bool)
      (hTilt : oneSidedSupportTilt μ g hShape ξ sign =
        oneSidedSupportTilt μ g hShape ζ sign) (x y : Lattice) (q : ProcessSample) :
      BL ξ sign x y q = BL ζ sign x y q :=
    directionalBusemannField_eq_of_equal_support_tilts μ Bm Bp ι g hShape
      hIndex ξ ζ sign hTilt x y (processEnvironment q)
  -- Identify the limits theorem's index with the one fixed above.
  obtain ⟨ι', hIndex', K, hKMeas, hKFull, hLeft, hRight⟩ :=
    exists_canonical_directional_limits_event μ hμ hmoment g hShape Bm Bp
      hAgreement hLimits
  have hIndexEq : ι' = ι := by
    funext ξ sign
    apply Subtype.ext
    exact hIndex' ξ sign
  rw [hIndexEq] at hLeft hRight
  obtain ⟨A, hAMeas, hAFull, _hAInv, hCov, hAdd, hRecovery, hSign, hDirection⟩ :=
    exists_directional_common_event μ hμ hmoment g hShape Bm Bp hProcess ι hIndex
  -- Intersect the two full events before taking a measurable invariant core.
  have hAAE : ∀ᵐ ω ∂environmentLaw μ, ω ∈ A :=
    (mem_ae_iff_prob_eq_one hAMeas).2 hAFull
  have hKAE : ∀ᵐ ω ∂environmentLaw μ, ω ∈ K :=
    (mem_ae_iff_prob_eq_one hKMeas).2 hKFull
  obtain ⟨D, hDMeas, hDFull, hDInv, hDSub⟩ :=
    exists_invariant_full_subset μ (A ∩ K) (hAAE.and hKAE)
  let C : Set ProcessSample := processEnvironment ⁻¹' D
  have hCMeas : MeasurableSet C := hDMeas.preimage hEnvironment
  have hCFull : P C = 1 := by
    rw [show P C = environmentLaw μ D from Measure.map_apply hLift hCMeas]
    exact hDFull
  have hCInv (z : Lattice) (q : ProcessSample) (hq : q ∈ C) : processShift z q ∈ C :=
    hDInv z (processEnvironment q) hq
  obtain ⟨hneg, hpos⟩ := absolute_moment_above_two_split_moments μ hmoment
  refine ⟨hneg, hpos, C, hWeightLaw, hStationary, hBLMeas, hBackward,
    hIntegrable, hTranslatedMean, hEqualGradients, hCMeas, hCFull, hCInv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq ξ sign x y z
    exact hCov (processEnvironment q) (hDSub hq).1 ξ sign x y z
  · intro q hq ξ sign x y z
    exact hAdd (processEnvironment q) (hDSub hq).1 ξ sign x y z
  · intro q hq ξ sign
    exact hRecovery (processEnvironment q) (hDSub hq).1 ξ sign
  · intro q hq ξ x
    exact hSign (processEnvironment q) (hDSub hq).1 ξ x
  · intro q hq ξ ζ hξζ x
    exact hDirection (processEnvironment q) (hDSub hq).1 ξ ζ hξζ x
  · intro q hq ξ sign x y
    exact hLeft (processEnvironment q) (hDSub hq).2 ξ sign x y
  · intro q hq ξ sign x y
    exact hRight (processEnvironment q) (hDSub hq).2 ξ sign x y

end LPP.GeodesicGeometry.Canonical
