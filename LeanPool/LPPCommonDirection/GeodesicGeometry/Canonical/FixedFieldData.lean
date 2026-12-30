/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.DifferentiableFields
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Process
public import LeanPool.LPPCommonDirection.Busemann.Process.TiltIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.Busemann.Probability.CocycleLatticeMean
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment

/-!
# Fixed-direction laws of canonical fields

Equal supporting tilts identify directional indices and fields, and differentiability identifies
the two signs almost surely. The canonical fields also have the cocycle laws and means required
in Theorem A.1(c)-(e) and (k) of arXiv:1908.09040v3, supporting Theorem A.4(e).
-/

@[expose] public section

open Filter MeasureTheory
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.GeodesicGeometry

/-- Equal one-sided support gradients give equal values of any given
canonical tilt index. This is the index equality underlying the field identification in
Theorem A.1(d) of arXiv:1908.09040v3. -/
theorem directionalTiltIndex_eq_of_equal_support_tilts
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val)
    (ξ ζ : InteriorDirection) (sign sign' : Bool)
    (hTilt : oneSidedSupportTilt μ g hShape ξ sign =
      oneSidedSupportTilt μ g hShape ζ sign') :
    ι ξ sign = ι ζ sign' := by
  apply Subtype.ext
  rw [hIndex ξ sign, hIndex ζ sign', hTilt]

/-- At a differentiable direction the two prescribed gradient indices agree,
by the differentiability criterion in Section 2.1 of arXiv:1908.09040v3.
This supports the sign agreement in Theorem A.1(k). -/
theorem directionalTiltIndex_eq_at_differentiable
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val)
    (ξ : InteriorDirection)
    (hDiff : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val)) :
    ι ξ false = ι ξ true := by
  apply directionalTiltIndex_eq_of_equal_support_tilts μ g hShape ι hIndex ξ ξ false true
  exact oneSidedSupportTilt_eq_of_differentiable μ g hShape ξ hDiff

/-- Equal same-sign support tilts identify the corresponding canonical
directional fields pointwise, as in Theorem A.1(d) of arXiv:1908.09040v3. -/
theorem directionalBusemannField_eq_of_equal_support_tilts
    (μ : Measure ℝ)
    (Bm Bp : StrongField μ) (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val)
    (ξ ζ : InteriorDirection) (sign : Bool)
    (hTilt : oneSidedSupportTilt μ g hShape ξ sign =
      oneSidedSupportTilt μ g hShape ζ sign)
    (x y : Lattice) (ω : Environment) :
    directionalBusemannField Bm Bp ι ξ sign x y ω =
      directionalBusemannField Bm Bp ι ζ sign x y ω := by
  have hIndexEq := directionalTiltIndex_eq_of_equal_support_tilts
    μ g hShape ι hIndex ξ ζ sign sign hTilt
  cases sign
  · simp only [directionalBusemannField, Bool.false_eq_true, ↓reduceIte, hIndexEq]
  · simp only [directionalBusemannField, hIndexEq]

/-- Differentiability at a contact point identifies the canonical fields there
with the fields at the original direction, using Section 2.1 and Theorem A.1(d) of
arXiv:1908.09040v3. This supports Theorem A.4(e). -/
theorem directionalBusemannField_eq_at_differentiable_contact
    (μ : Measure ℝ)
    (Bm Bp : StrongField μ) (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val)
    (ξ η : InteriorDirection)
    (hDiffξ : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val))
    (hDiffη : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion η.val))
    (hContact : η ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ false) ∨
      η ∈ supportFace g (oneSidedSupportTilt μ g hShape ξ true)) :
    ∀ sign x y ω,
      directionalBusemannField Bm Bp ι ξ sign x y ω =
        directionalBusemannField Bm Bp ι η sign x y ω := by
  let B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ :=
    fun ξ sign x y q =>
      directionalBusemannField Bm Bp ι ξ sign x y (processEnvironment q)
  have hEqualGradients : ∀ (ξ ζ : InteriorDirection) (sign : Bool),
      oneSidedSupportTilt μ g hShape ξ sign = oneSidedSupportTilt μ g hShape ζ sign →
      ∀ (x y : Lattice) (q : ProcessSample), B ξ sign x y q = B ζ sign x y q := by
    intro ξ ζ sign hTilt x y q
    exact directionalBusemannField_eq_of_equal_support_tilts μ Bm Bp ι g hShape
      hIndex ξ ζ sign hTilt x y (processEnvironment q)
  have hContactUnion : η ∈ supportFacesUnion g
      (oneSidedSupportTilt μ g hShape ξ false)
      (oneSidedSupportTilt μ g hShape ξ true) := by
    simpa [supportFacesUnion] using hContact
  have hEndpointEquality := same_sign_fields_eq_at_differentiable_face_endpoints
    μ g hShape B hEqualGradients ξ η η hDiffξ hDiffη hDiffη
    hContactUnion hContactUnion
  intro sign x y ω
  have hEq := hEndpointEquality.1 sign x y (ω, 0)
  simpa [B, processEnvironment] using hEq

/-- Differentiability identifies the two signs of the canonical directional
field almost surely, as in Theorem A.1(k) of arXiv:1908.09040v3. -/
theorem ae_directionalBusemannField_eq_at_differentiable
    (μ : Measure ℝ)
    (Bm Bp : StrongField μ) (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hProcess : IsTiltIndexedBusemannProcess μ Bm Bp)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val)
    (ξ : InteriorDirection)
    (hDiff : DifferentiableAt ℝ (quadrantExtension g) (quadrantInclusion ξ.val)) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ x y,
      directionalBusemannField Bm Bp ι ξ true x y ω =
        directionalBusemannField Bm Bp ι ξ false x y ω := by
  have hIndexEq := (directionalTiltIndex_eq_of_equal_support_tilts
    μ g hShape ι hIndex ξ ξ false true
      (oneSidedSupportTilt_eq_of_differentiable μ g hShape ξ hDiff)).symm
  filter_upwards [hProcess.1 (ι ξ true)] with ω hAgree
  intro x y
  change Bp (ι ξ true) x y ω = Bm (ι ξ false) x y ω
  rw [← hIndexEq]
  exact (hAgree x y).symm

/-- For the strong process, both signs of the directional
field are generalized Busemann cocycles and have the translated means in
Theorem A.1(c) and (e) of arXiv:1908.09040v3. -/
theorem canonical_directional_fixed_field_data
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Bm Bp : StrongField μ) (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hProcess : IsTiltIndexedBusemannProcess μ Bm Bp)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (hIndex : ∀ ξ sign,
      (ι ξ sign).val = (oneSidedSupportTilt μ g hShape ξ sign).val) :
    ∀ ξ sign,
      IsGeneralizedBusemann (environmentLaw μ)
        (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω)
        (directionalBusemannField Bm Bp ι ξ sign) ∧
      ∀ x i,
        (∫ ω, directionalBusemannField Bm Bp ι ξ sign x
          (x + finiteEdgeStep i) ω ∂environmentLaw μ) =
          -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val i := by
  intro ξ sign
  let h := ι ξ sign
  have hGeneralized : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω)
      (directionalBusemannField Bm Bp ι ξ sign) := by
    cases sign with
    | false =>
        change IsGeneralizedBusemann (environmentLaw μ)
          (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) (Bm (ι ξ false))
        exact (hProcess.2.1 (ι ξ false)).2.1
    | true =>
        change IsGeneralizedBusemann (environmentLaw μ)
          (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) (Bp h)
        have hGenMinus : IsGeneralizedBusemann (environmentLaw μ)
            (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) (Bm h) :=
          (hProcess.2.1 h).2.1
        have hAgreement := hProcess.1 h
        -- Transfer covariance using branch agreement both before and after a shift.
        have hCov (x y z : Lattice) : ∀ᵐ ω ∂environmentLaw μ,
            Bp h (x + z) (y + z) ω =
              Bp h x y (environmentTranslationEquiv z ω) := by
          have hShifted :=
            (measurePreserving_environmentTranslationEquiv μ z).quasiMeasurePreserving.ae
              hAgreement
          filter_upwards [hAgreement, hShifted, hGenMinus.1.2.1 x y z]
            with ω hHere hThere hCovMinus
          calc
            Bp h (x + z) (y + z) ω = Bm h (x + z) (y + z) ω :=
              (hHere (x + z) (y + z)).symm
            _ = Bm h x y (environmentTranslationEquiv z ω) := hCovMinus
            _ = Bp h x y (environmentTranslationEquiv z ω) := hThere x y
        -- Transfer additivity and recovery on the same branch-agreement event.
        have hAdd : ∀ᵐ ω ∂environmentLaw μ, isAdditive (fun x y => Bp h x y ω) := by
          filter_upwards [hAgreement, hGenMinus.1.2.2] with ω hEqual hAddMinus
          intro x y z
          calc
            Bp h x y ω + Bp h y z ω = Bm h x y ω + Bm h y z ω := by
              rw [← hEqual x y, ← hEqual y z]
            _ = Bm h x z ω := hAddMinus x y z
            _ = Bp h x z ω := hEqual x z
        have hRecovery : recoversWeightMapAE (environmentLaw μ)
            (fun ω => ω) (Bp h) := by
          filter_upwards [hAgreement, hGenMinus.2.1] with ω hEqual hRecoverMinus
          intro x
          change min (Bp h x (x + (1, 0)) ω) (Bp h x (x + (0, 1)) ω) = ω x
          rw [← hEqual x (x + (1, 0)), ← hEqual x (x + (0, 1))]
          exact hRecoverMinus x
        have hIntegrable (x y : Lattice) : Integrable (Bp h x y) (environmentLaw μ) :=
          (hGenMinus.2.2 x y).congr
            (hAgreement.mono (fun ω hω => hω x y))
        exact ⟨⟨(hProcess.2.1 h).1, hCov, hAdd⟩, hRecovery, hIntegrable⟩
  have hMeanMinus : ∀ i : Fin 2,
      (∫ ω, Bm h 0 (finiteEdgeStep i) ω ∂environmentLaw μ) =
        -finiteTiltCoordinate h.val i := by
    intro i
    fin_cases i
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using
        (hProcess.2.2.1 h).1
    · simpa [finiteEdgeStep, finiteTiltCoordinate] using
        (hProcess.2.2.1 h).2
  have hMeanField : ∀ i : Fin 2,
      (∫ ω, directionalBusemannField Bm Bp ι ξ sign 0
        (finiteEdgeStep i) ω ∂environmentLaw μ) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val i := by
    intro i
    cases sign with
    | false =>
        simpa only [directionalBusemannField, Bool.false_eq_true, ↓reduceIte, h,
          hIndex ξ false] using hMeanMinus i
    | true =>
        have hAgreement := hProcess.1 h
        have hEqual : Bm h 0 (finiteEdgeStep i) =ᵐ[environmentLaw μ]
            Bp h 0 (finiteEdgeStep i) :=
          hAgreement.mono (fun ω hω => hω 0 (finiteEdgeStep i))
        have hSameMean :
            (∫ ω, Bp h 0 (finiteEdgeStep i) ω ∂environmentLaw μ) =
              ∫ ω, Bm h 0 (finiteEdgeStep i) ω ∂environmentLaw μ := by
          symm
          exact integral_congr_ae hEqual
        calc
          (∫ ω, directionalBusemannField Bm Bp ι ξ true 0
              (finiteEdgeStep i) ω ∂environmentLaw μ) =
              ∫ ω, Bp h 0 (finiteEdgeStep i) ω ∂environmentLaw μ := rfl
          _ = ∫ ω, Bm h 0 (finiteEdgeStep i) ω ∂environmentLaw μ := hSameMean
          _ = -finiteTiltCoordinate h.val i := hMeanMinus i
          _ = -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ true).val i := by
            rw [hIndex ξ true]
  have hOriginEdges : hasIntegrableOriginEdges (environmentLaw μ)
      (directionalBusemannField Bm Bp ι ξ sign) := by
    constructor
    · exact hGeneralized.2.2 0 (1, 0)
    · exact hGeneralized.2.2 0 (0, 1)
  refine ⟨hGeneralized, ?_⟩
  intro x i
  have hPair := cocycle_lattice_pair_integrable_mean μ
    (directionalBusemannField Bm Bp ι ξ sign) hGeneralized.1 hOriginEdges
    x (x + finiteEdgeStep i)
  fin_cases i
  · calc
      (∫ ω, directionalBusemannField Bm Bp ι ξ sign x
          (x + finiteEdgeStep 0) ω ∂environmentLaw μ) =
        ∫ ω, directionalBusemannField Bm Bp ι ξ sign 0 (1, 0) ω
          ∂environmentLaw μ := by
            simpa [finiteEdgeStep] using hPair.2
      _ = -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val 0 :=
        hMeanField 0
  · calc
      (∫ ω, directionalBusemannField Bm Bp ι ξ sign x
          (x + finiteEdgeStep 1) ω ∂environmentLaw μ) =
        ∫ ω, directionalBusemannField Bm Bp ι ξ sign 0 (0, 1) ω
          ∂environmentLaw μ := by
            simpa [finiteEdgeStep] using hPair.2
      _ = -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ sign).val 1 :=
        hMeanField 1

end LPP.GeodesicGeometry
