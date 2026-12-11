/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.Busemann.Probability.CocycleLatticeMean
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability

/-!
# Means and sign agreement in a fixed direction

Both Busemann branches are integrable and have the prescribed gradient means. For each fixed
direction they agree on a measurable invariant event of full probability. This supports Theorems
3.4 and 3.5 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- Both fixed-direction fields have the integrability and gradient means in equation `eq:mean`. -/
theorem fixed_direction_pair_integrable_mean
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) (x y : Lattice) :
    Integrable (fun ω : WeightEnvironment => P.minus ξ ω x y) (weightLaw μ) ∧
      (∫ ω : WeightEnvironment, P.minus ξ ω x y ∂weightLaw μ) =
        shapeGradient g ξ
          (((y.1 - x.1 : ℤ) : ℝ), ((y.2 - x.2 : ℤ) : ℝ)) ∧
    Integrable (fun ω : WeightEnvironment => P.plus ξ ω x y) (weightLaw μ) ∧
      (∫ ω : WeightEnvironment, P.plus ξ ω x y ∂weightLaw μ) =
        shapeGradient g ξ
          (((y.1 - x.1 : ℤ) : ℝ), ((y.2 - x.2 : ℤ) : ℝ)) := by
  -- Use the canonical fixed-tilt cocycle and its two origin-edge means.
  let h := P.tilt ξ
  have hGeneralized : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω)
      (P.minusTiltField h) := (P.canonical.1.2.1 h).2.1
  have hOrigin : hasIntegrableOriginEdges (environmentLaw μ) (P.minusTiltField h) :=
    ⟨hGeneralized.2.2 0 (1, 0), hGeneralized.2.2 0 (0, 1)⟩
  have hCanonicalPair := cocycle_lattice_pair_integrable_mean μ
    (P.minusTiltField h) hGeneralized.1 hOrigin x y
  have hMeanTilt := P.canonical.1.2.2.1 h
  have hEastMean :
      (∫ ω : WeightEnvironment, P.minusTiltField h 0 (1, 0) ω ∂weightLaw μ) =
        shapeGradient g ξ (1, 0) := by
    calc
      (∫ ω : WeightEnvironment, P.minusTiltField h 0 (1, 0) ω ∂weightLaw μ) =
          -h.val.1 := hMeanTilt.1
      _ = shapeGradient g ξ (1, 0) := by
        rw [P.tilt_eq ξ]
        simp [directionTilt]
  have hNorthMean :
      (∫ ω : WeightEnvironment, P.minusTiltField h 0 (0, 1) ω ∂weightLaw μ) =
        shapeGradient g ξ (0, 1) := by
    calc
      (∫ ω : WeightEnvironment, P.minusTiltField h 0 (0, 1) ω ∂weightLaw μ) =
          -h.val.2 := hMeanTilt.2
      _ = shapeGradient g ξ (0, 1) := by
        rw [P.tilt_eq ξ]
        simp [directionTilt]
  let dx : ℝ := ((y.1 - x.1 : ℤ) : ℝ)
  let dy : ℝ := ((y.2 - x.2 : ℤ) : ℝ)
  have hCoordinates : (dx, dy) = dx • (1, 0) + dy • (0, 1) := by
    ext <;> simp [dx, dy]
  have hLinear :
      dx * shapeGradient g ξ (1, 0) + dy * shapeGradient g ξ (0, 1) =
        shapeGradient g ξ (dx, dy) := by
    calc
      dx * shapeGradient g ξ (1, 0) + dy * shapeGradient g ξ (0, 1) =
          shapeGradient g ξ (dx • (1, 0)) + shapeGradient g ξ (dy • (0, 1)) := by
            simp only [map_smul, smul_eq_mul]
      _ = shapeGradient g ξ (dx • (1, 0) + dy • (0, 1)) := by
            rw [← map_add]
      _ = shapeGradient g ξ (dx, dy) := by rw [← hCoordinates]
  have hCanonicalMean :
      (∫ ω : WeightEnvironment, P.minusTiltField h x y ω ∂weightLaw μ) =
        shapeGradient g ξ (dx, dy) := by
    calc
      (∫ ω : WeightEnvironment, P.minusTiltField h x y ω ∂weightLaw μ) =
          dx * (∫ ω : WeightEnvironment, P.minusTiltField h 0 (1, 0) ω ∂weightLaw μ) +
            dy * (∫ ω : WeightEnvironment, P.minusTiltField h 0 (0, 1) ω ∂weightLaw μ) := by
              simpa only [dx, dy] using hCanonicalPair.2
      _ = dx * shapeGradient g ξ (1, 0) + dy * shapeGradient g ξ (0, 1) := by
            rw [hEastMean, hNorthMean]
      _ = shapeGradient g ξ (dx, dy) := hLinear
  -- Convert canonical fields to the direction-indexed fields on the common event.
  have hEventAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
  have hMinusEq :
      (fun ω : WeightEnvironment => P.minus ξ ω x y) =ᵐ[weightLaw μ]
        (fun ω => P.minusTiltField h x y ω) := by
    filter_upwards [hEventAE] with ω hω
    exact (P.canonical_on_event ω hω ξ x y).1
  have hPlusEq :
      (fun ω : WeightEnvironment => P.plus ξ ω x y) =ᵐ[weightLaw μ]
        (fun ω => P.minusTiltField h x y ω) := by
    have hAgreement := P.canonical.1.1 h
    filter_upwards [hEventAE, hAgreement] with ω hω hωAgreement
    calc
      P.plus ξ ω x y = P.plusTiltField h x y ω :=
        (P.canonical_on_event ω hω ξ x y).2
      _ = P.minusTiltField h x y ω := (hωAgreement x y).symm
  have hMinusIntegrable :
      Integrable (fun ω : WeightEnvironment => P.minus ξ ω x y) (weightLaw μ) :=
    hCanonicalPair.1.congr hMinusEq.symm
  have hPlusIntegrable :
      Integrable (fun ω : WeightEnvironment => P.plus ξ ω x y) (weightLaw μ) :=
    hCanonicalPair.1.congr hPlusEq.symm
  refine ⟨hMinusIntegrable, ?_, hPlusIntegrable, ?_⟩
  · calc
      (∫ ω : WeightEnvironment, P.minus ξ ω x y ∂weightLaw μ) =
          ∫ ω : WeightEnvironment, P.minusTiltField h x y ω ∂weightLaw μ :=
            integral_congr_ae hMinusEq
      _ = shapeGradient g ξ
          (((y.1 - x.1 : ℤ) : ℝ), ((y.2 - x.2 : ℤ) : ℝ)) := by
            simpa only [dx, dy] using hCanonicalMean
  · calc
      (∫ ω : WeightEnvironment, P.plus ξ ω x y ∂weightLaw μ) =
          ∫ ω : WeightEnvironment, P.minusTiltField h x y ω ∂weightLaw μ :=
            integral_congr_ae hPlusEq
      _ = shapeGradient g ξ
          (((y.1 - x.1 : ℤ) : ℝ), ((y.2 - x.2 : ℤ) : ℝ)) := by
            simpa only [dx, dy] using hCanonicalMean

private theorem measurable_fixed_direction_sign_equality
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    MeasurableSet {ω : WeightEnvironment | P.minus ξ ω = P.plus ξ ω} := by
  have hMinus (x y : Lattice) :
      Measurable (fun ω : WeightEnvironment => P.minus ξ ω x y) := by
    simpa [branchField, busemannMinus] using
      measurable_branchField_fixed P ξ false x y
  have hPlus (x y : Lattice) :
      Measurable (fun ω : WeightEnvironment => P.plus ξ ω x y) := by
    simpa [branchField, busemannPlus] using
      measurable_branchField_fixed P ξ true x y
  have hPoint (x y : Lattice) :
      MeasurableSet {ω : WeightEnvironment | P.minus ξ ω x y = P.plus ξ ω x y} :=
    measurableSet_eq_fun (hMinus x y) (hPlus x y)
  have hInter :
      {ω : WeightEnvironment | P.minus ξ ω = P.plus ξ ω} =
        ⋂ x : Lattice, ⋂ y : Lattice,
          {ω : WeightEnvironment | P.minus ξ ω x y = P.plus ξ ω x y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x y
      exact congrFun (congrFun h x) y
    · intro h
      funext x
      funext y
      exact h x y
  rw [hInter]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => hPoint x y

/-- The fixed-direction sign agreement of Theorem 3.5 holds on a measurable invariant full
event. -/
theorem Proof.fixed_direction_sign_agreement
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    MeasurableSet (fixedDirectionSignEvent P ξ) ∧
      weightLaw μ (fixedDirectionSignEvent P ξ) = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment),
        shiftEnvironment z ω ∈ fixedDirectionSignEvent P ξ ↔
          ω ∈ fixedDirectionSignEvent P ξ) ∧
      (∀ ω ∈ fixedDirectionSignEvent P ξ,
        B⁻[P, ξ] ω = B⁺[P, ξ] ω) := by
  -- Make the equality of the two fields a countable measurable intersection.
  have hEqualityMeasurable := measurable_fixed_direction_sign_equality P ξ
  have hEventMeasurable : MeasurableSet (fixedDirectionSignEvent P ξ) := by
    change MeasurableSet (P.event ∩ {ω : WeightEnvironment | P.minus ξ ω = P.plus ξ ω})
    exact P.measurable_event.inter hEqualityMeasurable
  -- At a fixed tilt the two canonical branches agree almost surely.
  have hEventAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ P.event :=
    (mem_ae_iff_prob_eq_one P.measurable_event).2 P.full_event
  have hCanonicalAgreement := P.canonical.1.1 (P.tilt ξ)
  have hSignAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      B⁻[P, ξ] ω = B⁺[P, ξ] ω := by
    filter_upwards [hEventAE, hCanonicalAgreement] with ω hω hAgreement
    ext x y
    calc
      P.minus ξ ω x y = P.minusTiltField (P.tilt ξ) x y ω :=
        (P.canonical_on_event ω hω ξ x y).1
      _ = P.plusTiltField (P.tilt ξ) x y ω := hAgreement x y
      _ = P.plus ξ ω x y := (P.canonical_on_event ω hω ξ x y).2.symm
  have hEventAE' : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ fixedDirectionSignEvent P ξ := by
    filter_upwards [hEventAE, hSignAE] with ω hω hSign
    exact ⟨hω, hSign⟩
  -- Covariance transfers sign agreement through every spatial shift.
  have hInvariant : ∀ (z : Lattice) (ω : WeightEnvironment),
      shiftEnvironment z ω ∈ fixedDirectionSignEvent P ξ ↔
        ω ∈ fixedDirectionSignEvent P ξ := by
    intro z ω
    change (shiftEnvironment z ω ∈ P.event ∧
        P.minus ξ (shiftEnvironment z ω) = P.plus ξ (shiftEnvironment z ω)) ↔
      (ω ∈ P.event ∧ P.minus ξ ω = P.plus ξ ω)
    constructor
    · rintro ⟨hShift, hShiftEqual⟩
      have hω : ω ∈ P.event := (P.invariant_event z ω).mp hShift
      refine ⟨hω, ?_⟩
      ext x y
      have hCov := P.covariance_on_event ω hω ξ (x - z) (y - z) z
      calc
        P.minus ξ ω x y = P.minus ξ (shiftEnvironment z ω) (x - z) (y - z) := by
          simpa only [sub_add_cancel] using hCov.1
        _ = P.plus ξ (shiftEnvironment z ω) (x - z) (y - z) :=
          congrFun (congrFun hShiftEqual (x - z)) (y - z)
        _ = P.plus ξ ω x y := by
          simpa only [sub_add_cancel] using hCov.2.symm
    · rintro ⟨hω, hEqual⟩
      have hShift : shiftEnvironment z ω ∈ P.event := (P.invariant_event z ω).mpr hω
      refine ⟨hShift, ?_⟩
      ext x y
      have hCov := P.covariance_on_event ω hω ξ x y z
      calc
        P.minus ξ (shiftEnvironment z ω) x y = P.minus ξ ω (x + z) (y + z) :=
          hCov.1.symm
        _ = P.plus ξ ω (x + z) (y + z) :=
          congrFun (congrFun hEqual (x + z)) (y + z)
        _ = P.plus ξ (shiftEnvironment z ω) x y := hCov.2
  refine ⟨hEventMeasurable,
    (mem_ae_iff_prob_eq_one hEventMeasurable).mp hEventAE', hInvariant, ?_⟩
  intro ω hω
  exact hω.2

end LPP.NoThreeGeodesics
