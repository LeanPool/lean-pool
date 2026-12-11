/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.DirectionalProcessLaws
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedDirectionFace
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.WeakCalibratedRayGeometry
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Probability.CommonSignedDirectednessEvent

/-!
# Events for selected and calibrated geodesics

The canonical pair gives a common invariant environment event for selected geodesics in every
direction and sign. Fixed-direction events also control every calibrated ray, as required by
Theorem A.4(a), Theorem A.4(e) and Remark A.5 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry.Canonical

/-- Directedness for Theorem A.4(a), supporting Theorem A.4(e), with the stationary
extension in Remark A.5 of arXiv:1908.09040v3.

The given canonical pair has one measurable invariant event of full measure
for selected paths in all directions and signs. For each fixed direction,
a full invariant subset also controls every calibrated ray from every root.
The hypotheses give the cocycle, order and limit laws for the directional
fields evaluated on the environment coordinate. -/
theorem selected_geodesic_events_of_canonical_laws
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (Bm Bp : StrongField μ)
    (hBridge : HasCanonicalDirectionalLaws μ g hShape Bm Bp
      (directionalTiltIndex μ hμ hmoment g hShape)) :
    let ι := directionalTiltIndex μ hμ hmoment g hShape
    (∀ (ξ : InteriorDirection) (right : Bool),
      (ι ξ right).val = (oneSidedSupportTilt μ g hShape ξ right).val) ∧
    ∃ E₀ : Set Environment,
      MeasurableSet E₀ ∧ environmentLaw μ E₀ = 1 ∧
      (∀ (z : Lattice) (ω : Environment),
        ω ∈ E₀ → environmentTranslationEquiv z ω ∈ E₀) ∧
      (∀ ω ∈ E₀, ∀ (x : Lattice) (ξ : InteriorDirection) (right : Bool),
        IsSemiInfiniteGeodesic ω x
          (selectedGeodesic Bm Bp ι ω ξ right x) ∧
        IsDirectedInto (selectedGeodesic Bm Bp ι ω ξ right x)
          (signedDirectionFace μ g hShape ξ right)) ∧
      (∀ ω ∈ E₀, ∀ (x : Lattice) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
          |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))|
            ≤ ε * ((z.1 + z.2 : ℕ) : ℝ)) ∧
      (∀ ξ : InteriorDirection, ∃ E : Set Environment,
        MeasurableSet E ∧ E ⊆ E₀ ∧ environmentLaw μ E = 1 ∧
        (∀ (z : Lattice) (ω : Environment),
          ω ∈ E → environmentTranslationEquiv z ω ∈ E) ∧
        ∀ ω ∈ E, ∀ (right : Bool) (x : Lattice) (π : ℕ → Lattice),
          π 0 = x → IsUpRightRay π →
          (∀ n : ℕ,
            directionalBusemannField Bm Bp ι ξ right (π n) (π (n + 1)) ω =
              ω (π n)) →
          IsSemiInfiniteGeodesic ω x π ∧
            IsDirectedInto π (signedDirectionFace μ g hShape ξ right) ∧
            Tendsto (fun n => (π n).1) atTop atTop ∧
            Tendsto (fun n => (π n).2) atTop atTop) := by
  classical
  let ι := directionalTiltIndex μ hμ hmoment g hShape
  let lift : Environment → ProcessSample := fun ω => (ω, fun _ _ _ => 0)
  let P : Measure ProcessSample := (environmentLaw μ).map lift
  let B := directionalBusemannField Bm Bp ι
  let BL := fun ξ right x y q => B ξ right x y (processEnvironment q)
  let : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  have hLift : Measurable lift := measurable_id.prodMk measurable_const
  rcases hBridge with ⟨hneg, hpos, C, hWeightLaw, hStationary,
    hBMeasurable, hBackward, hIntegrable, hMean, hEqualGradients,
    hCMeasurable, hCFull, hCInvariant, hCovariance, hCocycle, hRecovery,
    hSignOrder, hDirectionOrder, hLeftLimits, hRightLimits⟩
  -- The common-event result supplies all directions and both signs at once.
  obtain ⟨E₀P, hE₀PMeasurable, hE₀PFull, hE₀PInvariant,
    hSelectedP, hShapeP⟩ :=
    exists_common_signed_directedness_event μ hμ hneg hpos g hShape P BL C
      hWeightLaw hStationary hBMeasurable hBackward hIntegrable hMean
      hEqualGradients hCMeasurable hCFull hCInvariant hCovariance hCocycle
      hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  -- Pull that event back through the zero-array lift.
  let E₀ : Set Environment := lift ⁻¹' E₀P
  have hE₀Measurable : MeasurableSet E₀ := hE₀PMeasurable.preimage hLift
  have hE₀Full : environmentLaw μ E₀ = 1 := by
    rw [← Measure.map_apply hLift hE₀PMeasurable]
    exact hE₀PFull
  have hE₀Invariant : ∀ (z : Lattice) (ω : Environment),
      ω ∈ E₀ → environmentTranslationEquiv z ω ∈ E₀ := by
    intro z ω hω
    have hShift := hE₀PInvariant z (lift ω) hω
    change lift (environmentTranslationEquiv z ω) ∈ E₀P
    exact hShift
  have hSelected : ∀ ω ∈ E₀, ∀ (x : Lattice) (ξ : InteriorDirection)
      (right : Bool),
      IsSemiInfiniteGeodesic ω x (selectedGeodesic Bm Bp ι ω ξ right x) ∧
      IsDirectedInto (selectedGeodesic Bm Bp ι ω ξ right x)
        (signedDirectionFace μ g hShape ξ right) := by
    intro ω hω x ξ right
    have h := hSelectedP (lift ω) hω x ξ right
    simpa only [selectedGeodesic, signedDirectionFace, BL, B, processEnvironment,
      lift] using h
  have hShapeEvent : ∀ ω ∈ E₀, ∀ (x : Lattice) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))|
          ≤ ε * ((z.1 + z.2 : ℕ) : ℝ) := by
    intro ω hω x ε hε
    simpa only [processEnvironment, lift] using hShapeP (lift ω) hω x ε hε
  -- The fixed-direction result controls every calibrated ray, not only selected paths.
  have hFixed := exists_fixed_direction_calibrated_ray_event μ hμ hneg hpos
    g hShape P BL C hWeightLaw hStationary hBMeasurable hBackward hIntegrable
    hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance hCocycle
    hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  refine ⟨?_, ?_⟩
  · intro ξ right
    rfl
  · refine ⟨E₀, hE₀Measurable, hE₀Full, hE₀Invariant, hSelected,
      hShapeEvent, ?_⟩
    intro ξ
    obtain ⟨EfixedP, hFixedPMeasurable, _hFixedPSubC, hFixedPFull,
      hFixedPInvariant, hCalibratedP, _hSelectedFixedP⟩ := hFixed ξ
    let EinterP : Set ProcessSample := EfixedP ∩ E₀P
    let Eξ : Set Environment := lift ⁻¹' EinterP
    have hEinterPMeasurable : MeasurableSet EinterP :=
      hFixedPMeasurable.inter hE₀PMeasurable
    have hEξMeasurable : MeasurableSet Eξ :=
      hEinterPMeasurable.preimage hLift
    have hEinterPFull : P EinterP = 1 := by
      have hEξAE : ∀ᵐ q ∂P, q ∈ EinterP := by
        filter_upwards
          [(mem_ae_iff_prob_eq_one hFixedPMeasurable).2 hFixedPFull,
            (mem_ae_iff_prob_eq_one hE₀PMeasurable).2 hE₀PFull]
          with q hq hq₀
        exact ⟨hq, hq₀⟩
      exact (mem_ae_iff_prob_eq_one hEinterPMeasurable).1 hEξAE
    have hEξFull : environmentLaw μ Eξ = 1 := by
      rw [← Measure.map_apply hLift hEinterPMeasurable]
      exact hEinterPFull
    refine ⟨Eξ, hEξMeasurable, ?_, hEξFull, ?_, ?_⟩
    · intro ω hω
      exact hω.2
    · intro z ω hω
      have hShift := hFixedPInvariant z (lift ω) hω.1
      have hShift₀ := hE₀PInvariant z (lift ω) hω.2
      change lift (environmentTranslationEquiv z ω) ∈ EinterP
      exact ⟨hShift, hShift₀⟩
    · intro ω hω right x π hStart hRay hCalibration
      have hCalibrationP : ∀ n : ℕ,
          BL ξ right (π n) (π (n + 1)) (lift ω) =
            processEnvironment (lift ω) (π n) := by
        intro n
        simpa only [BL, processEnvironment, lift] using hCalibration n
      have h := hCalibratedP (lift ω) hω.1 right x π hStart hRay hCalibrationP
      simpa only [signedDirectionFace, processEnvironment, lift] using h

/-- Directedness for Theorem A.4(a), supporting Theorem A.4(e), with the stationary
extension in Remark A.5 of arXiv:1908.09040v3.

There is a canonical pair whose selected rays satisfy the geodesic conclusions
on one invariant environment event of full measure. For each fixed direction,
a full invariant subset also controls every calibrated ray. -/
theorem exists_canonical_selected_geodesic_events
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) :
    ∃ Bm Bp : StrongField μ,
      BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
      WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧
      OneSidedLimits μ Bm Bp ∧ SkorokhodRealization μ Bm Bp ∧
      (∀ Bm' Bp' : StrongField μ,
        (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
          MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
          StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
        ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
          Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) ∧
      let ι := directionalTiltIndex μ hμ hmoment g hShape
      (∀ (ξ : InteriorDirection) (right : Bool),
        (ι ξ right).val = (oneSidedSupportTilt μ g hShape ξ right).val) ∧
      ∃ E₀ : Set Environment,
        MeasurableSet E₀ ∧ environmentLaw μ E₀ = 1 ∧
        (∀ (z : Lattice) (ω : Environment),
          ω ∈ E₀ → environmentTranslationEquiv z ω ∈ E₀) ∧
        (∀ ω ∈ E₀, ∀ (x : Lattice) (ξ : InteriorDirection) (right : Bool),
          IsSemiInfiniteGeodesic ω x
            (selectedGeodesic Bm Bp ι ω ξ right x) ∧
          IsDirectedInto (selectedGeodesic Bm Bp ι ω ξ right x)
            (signedDirectionFace μ g hShape ξ right)) ∧
        (∀ ω ∈ E₀, ∀ (x : Lattice) (ε : ℝ), 0 < ε →
          ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
            |lastPassage ω x z - g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))|
              ≤ ε * ((z.1 + z.2 : ℕ) : ℝ)) ∧
        (∀ ξ : InteriorDirection, ∃ E : Set Environment,
          MeasurableSet E ∧ E ⊆ E₀ ∧ environmentLaw μ E = 1 ∧
          (∀ (z : Lattice) (ω : Environment),
            ω ∈ E → environmentTranslationEquiv z ω ∈ E) ∧
          ∀ ω ∈ E, ∀ (right : Bool) (x : Lattice) (π : ℕ → Lattice),
            π 0 = x → IsUpRightRay π →
            (∀ n : ℕ,
              directionalBusemannField Bm Bp ι ξ right (π n) (π (n + 1)) ω =
                ω (π n)) →
            IsSemiInfiniteGeodesic ω x π ∧
              IsDirectedInto π (signedDirectionFace μ g hShape ξ right) ∧
              Tendsto (fun n => (π n).1) atTop atTop ∧
              Tendsto (fun n => (π n).2) atTop atTop) := by
  classical
  -- Choose one canonical pair for both event conclusions.
  obtain ⟨Bm, Bp, hAgreement, hClass, hMeanTilt, hWithin, hStrict, hLimits,
    hSkorokhod, hUnique, hBridge⟩ :=
    exists_canonical_directional_process μ hμ hmoment g hShape
  exact ⟨Bm, Bp, hAgreement, hClass, hMeanTilt, hWithin, hStrict, hLimits,
    hSkorokhod, hUnique,
    selected_geodesic_events_of_canonical_laws μ hμ hmoment g hShape Bm Bp hBridge⟩

end LPP.GeodesicGeometry.Canonical
