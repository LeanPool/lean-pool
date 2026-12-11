/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointSequenceBounds
public import LeanPool.LPPCommonDirection.Busemann.Process.WeakSupportFaceConfinement
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OrdinaryRayFaceDirectedness
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Process.FixedDirectionCocycles
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Probability.InvariantFullEvents
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Independence.Basic

/-!
# A common event for calibrated rays in a fixed direction

Confinement of calibrated prefixes puts every calibrated ray into its support face and forces
both coordinates to escape. One measurable invariant event carries these facts for both signs
and every root, as in Theorem A.4(a) and Remark A.5 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry



/-- For each fixed direction, one measurable invariant event works for both
signed fields, every root, and every calibrated up-right ray. Its proof first
confines every calibrated prefix family to the support-face interval, then
uses the face interval and interior endpoints to obtain coordinate escape.
This adapts the proof of Theorem 4.3 of arXiv:1510.00860v1, using the
stationary extension in Remark A.5 of arXiv:1908.09040v3, to support Theorem A.4(a). It also
records the resulting geometry for its selected signed paths. -/
theorem exists_fixed_direction_calibrated_ray_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 1)
    (hpos : HasPositivePartMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (B : InteriorDirection → Bool → Lattice → Lattice → ProcessSample → ℝ)
    (C : Set ProcessSample)
    (hWeightLaw : P.map processEnvironment = environmentLaw μ)
    (hStationary : ∀ z : Lattice, P.map (processShift z) = P)
    (hBMeasurable : Measurable
      (fun q : InteriorDirection × (Bool × (Lattice × (Lattice × ProcessSample))) =>
        B q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hBackward : ∀ I : Set Lattice,
      IndepFun (directionalFutureVariables I B) (pastVariables I) P)
    (hIntegrable : ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Integrable (B ξ right x y) P)
    (hMean : ∀ (ξ : InteriorDirection) (right : Bool) (x : Lattice) (i : Fin 2),
      (∫ s, B ξ right x (x + finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).1 i)
    (hEqualGradients : ∀ (ξ ζ : InteriorDirection) (right : Bool),
      oneSidedSupportTilt μ g hShape ξ right =
        oneSidedSupportTilt μ g hShape ζ right →
      ∀ (x y : Lattice) (s : ProcessSample), B ξ right x y s = B ζ right x y s)
    (hCMeasurable : MeasurableSet C) (hCFull : P C = 1)
    (hCInvariant : ∀ (z : Lattice) (s : ProcessSample), s ∈ C → processShift z s ∈ C)
    (hCovariance : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right (x + z) (y + z) s = B ξ right x y (processShift z s))
    (hCocycle : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
      B ξ right x y s + B ξ right y z s = B ξ right x z s)
    (hRecovery : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
      recoversEnvironment (processEnvironment s) (fun x y => B ξ right x y s))
    (hSignOrder : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
      B ξ true x (x + (1, 0)) s ≤ B ξ false x (x + (1, 0)) s ∧
      B ξ false x (x + (0, 1)) s ≤ B ξ true x (x + (0, 1)) s)
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.1.1 < ζ.1.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.1.1 < ξ.1.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.1.1 < ζ.1.1}) (𝓝 (B ξ true x y s))) :
    ∀ ξ : InteriorDirection,
      ∃ E : Set ProcessSample,
        MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
        (∀ (z : Lattice) (s : ProcessSample),
          s ∈ E → processShift z s ∈ E) ∧
        (∀ s ∈ E, ∀ (sign : Bool) (x : Lattice)
            (π : ℕ → Lattice),
          π 0 = x →
          IsUpRightRay π →
          (∀ n : ℕ,
            B ξ sign (π n) (π (n + 1)) s =
              processEnvironment s (π n)) →
          IsSemiInfiniteGeodesic (processEnvironment s) x π ∧
          IsDirectedInto π
            (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign)) ∧
          Tendsto (fun n => (π n).1) atTop atTop ∧
          Tendsto (fun n => (π n).2) atTop atTop) ∧
        (∀ s ∈ E, ∀ (sign : Bool) (x : Lattice),
          IsSemiInfiniteGeodesic (processEnvironment s) x
            (signedCocyclePath (fun a b => B ξ sign a b s) sign x) ∧
          IsDirectedInto
            (signedCocyclePath (fun a b => B ξ sign a b s) sign x)
            (Subtype.val '' supportFace g
              (oneSidedSupportTilt μ g hShape ξ sign)) ∧
          Tendsto (fun n => (signedCocyclePath
            (fun a b => B ξ sign a b s) sign x n).1) atTop atTop ∧
          Tendsto (fun n => (signedCocyclePath
            (fun a b => B ξ sign a b s) sign x n).2) atTop atTop) := by
  classical
  intro ξ
  let tilt := oneSidedSupportTilt μ g hShape
  -- Fixed-field extraction supplies the stationary cocycle and recovery inputs.
  have hShift := measurePreserving_processShift_of_stationary
    μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  have hTilt := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
  have hFaces : ∀ sign : Bool,
      ∃ left right : InteriorDirection,
        left ∈ supportFace g (tilt ξ sign) ∧
        right ∈ supportFace g (tilt ξ sign) ∧
        (∀ η ∈ supportFace g (tilt ξ sign),
          (left.1.1 : ℝ) ≤ (η.1.1 : ℝ)) ∧
        (∀ η ∈ supportFace g (tilt ξ sign),
          (η.1.1 : ℝ) ≤ (right.1.1 : ℝ)) ∧
        ∀ᵐ s ∂P, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
          (∀ n, (d n).1 + (d n).2 = n) →
          ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
            (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
              B ξ sign ((p n).vertex k.castSucc)
                  ((p n).vertex k.succ) s =
                processEnvironment s ((p n).vertex k.castSucc)) →
            approachesFaceInterval d left right := by
    intro sign
    have hSupport : SupportsAt g ξ (tilt ξ sign).1 := by
      cases sign with
      | false => exact hTilt.1
      | true => exact hTilt.2.1
    have hExtreme :
        (∀ k : SupportTilt g, SupportsAt g ξ k.1 →
          (tilt ξ sign).1.1 ≤ k.1.1) ∨
        (∀ k : SupportTilt g, SupportsAt g ξ k.1 →
          k.1.1 ≤ (tilt ξ sign).1.1) := by
      cases sign with
      | false =>
          left
          intro k hk
          exact (hTilt.2.2 k hk).1
      | true =>
          right
          intro k hk
          exact (hTilt.2.2 k hk).2
    have hFixed := fixed_direction_cocycle_data
      μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
      hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
      hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits ξ sign
    exact ae_calibrated_endpoints_approach_support_face_of_weak_moments
      μ hμ hneg hpos P hWeightLaw hShift (fun x y s => B ξ sign x y s)
      hFixed.2.1 (fun x y => hIntegrable ξ sign x y) hFixed.2.2.1
      g hShape ξ (tilt ξ sign) hSupport
      hExtreme (fun i => by simpa using hMean ξ sign 0 i)
  choose left right hLeft hRight hLeftMin hRightMax hFaceAE using hFaces
  -- Both signs' all-root confinement statements hold on one full set.
  let Good : ProcessSample → Prop := fun s =>
    ∀ sign : Bool, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
          B ξ sign ((p n).vertex k.castSucc)
              ((p n).vertex k.succ) s =
            processEnvironment s ((p n).vertex k.castSucc)) →
        approachesFaceInterval d (left sign) (right sign)
  have hGoodAE : ∀ᵐ s ∂P, Good s := by
    filter_upwards [hFaceAE false, hFaceAE true] with s hFalse hTrue
    intro sign x d hLen p hCal
    cases sign with
    | false => exact hFalse x d hLen p hCal
    | true => exact hTrue x d hLen p hCal
  let G : Set ProcessSample := {s | Good s}
  -- Remove a measurable null cover of the exceptional set before taking cores.
  have hBadNull : P Gᶜ = 0 := (mem_ae_iff).1 hGoodAE
  obtain ⟨N, hBadSub, hNMeasurable, hNNull⟩ :=
    exists_measurable_superset_of_null hBadNull
  let A : Set ProcessSample := C ∩ Nᶜ
  have hAMeasurable : MeasurableSet A := hCMeasurable.inter hNMeasurable.compl
  have hASubC : A ⊆ C := Set.inter_subset_left
  have hASubG : A ⊆ G := by
    intro s hs
    by_contra hNotGood
    exact hs.2 (hBadSub hNotGood)
  have hCAE : ∀ᵐ s ∂P, s ∈ C :=
    (mem_ae_iff_prob_eq_one hCMeasurable).2 hCFull
  have hNComplAE : Nᶜ ∈ ae P := by
    rw [mem_ae_iff]
    simpa using hNNull
  have hAAE : ∀ᵐ s ∂P, s ∈ A := by
    filter_upwards [hCAE, hNComplAE] with s hsC hsN
    exact ⟨hsC, hsN⟩
  have hAFull : P A = 1 :=
    (mem_ae_iff_prob_eq_one hAMeasurable).1 hAAE
  -- The countable shift core preserves the path property and stays in C.
  let E : Set ProcessSample := processShiftInvariantCore A
  have hEMeasurable : MeasurableSet E :=
    measurableSet_processShiftInvariantCore A hAMeasurable
  have hEFull : P E = 1 :=
    measure_processShiftInvariantCore_eq_one P A hAMeasurable hAFull hShift
  have hESubA : E ⊆ A := processShiftInvariantCore_subset A
  have hRayResult : ∀ s ∈ E, ∀ (sign : Bool) (x : Lattice)
      (π : ℕ → Lattice), π 0 = x → IsUpRightRay π →
      (∀ n : ℕ, B ξ sign (π n) (π (n + 1)) s = processEnvironment s (π n)) →
      IsSemiInfiniteGeodesic (processEnvironment s) x π ∧
        IsDirectedInto π
          (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign)) ∧
        Tendsto (fun n => (π n).1) atTop atTop ∧
        Tendsto (fun n => (π n).2) atTop atTop := by
    intro s hs sign x π hStart hRay hCal
    have hC : s ∈ C := (hESubA hs).1
    have hGood : Good s := hASubG (hESubA hs)
    let F : Lattice → Lattice → ℝ := fun a b => B ξ sign a b s
    have hAdd : isAdditive F := by
      intro a b c
      exact hCocycle s hC ξ sign a b c
    have hRec : recoversEnvironment (processEnvironment s) F := by
      exact hRecovery s hC ξ sign
    -- Encode the calibrated ray's finite prefixes and transfer confinement.
    obtain ⟨d, hLen, hEndpoint, p, hTrace, hPrefixCal⟩ :=
      exists_calibrated_upRightRay_prefixes (processEnvironment s) F x π
        hStart hRay hCal
    have hApproaches : approachesFaceInterval d (left sign) (right sign) :=
      hGood sign x d hLen p hPrefixCal
    -- Calibration plus recovery maximizes every segment of the ray.
    have hGeodesic := calibrated_upRightRay_isSemiInfiniteGeodesic
      (processEnvironment s) F hAdd hRec x π hStart hRay hCal
    have hConc : ∀ (u v : Quadrant) (a b : ℝ≥0), a + b = 1 →
        (a : ℝ) * g u + (b : ℝ) * g v ≤ g (a • u + b • v) :=
      fun u v a b hab => hShape.2.2.1 u v a b hab
    have hHom : ∀ (c : ℝ≥0) (z : Quadrant),
        g (c • z) = (c : ℝ) * g z := hShape.2.1
    -- Endpoint confinement puts every normalized cluster point in the support face.
    have hDirected := isDirectedInto_supportFace_of_approachesFaceInterval
      g hConc hHom (tilt ξ sign) (left sign) (right sign)
      (hLeft sign) (hRight sign) π x hRay d hLen hEndpoint hApproaches
    -- Interior face endpoints force both coordinates of every ray to escape.
    have hDCoordinates := approachesFaceInterval_tendsto_coordinates
      d (left sign) (right sign) hApproaches
    have hFirstEndpoint (n : ℕ) :
        (π n).1 = x.1 + ((d n).1 : ℤ) := by
      have h := congrArg Prod.fst (hEndpoint n)
      simpa only [Prod.fst_add] using h
    have hSecondEndpoint (n : ℕ) :
        (π n).2 = x.2 + ((d n).2 : ℤ) := by
      have h := congrArg Prod.snd (hEndpoint n)
      simpa only [Prod.snd_add] using h
    have hFirstNat : Tendsto (fun n : ℕ => (d n).1) atTop atTop :=
      hDCoordinates.1
    have hSecondNat : Tendsto (fun n : ℕ => (d n).2) atTop atTop :=
      hDCoordinates.2
    have hFirstEscape : Tendsto (fun n : ℕ => (π n).1) atTop atTop := by
      have hCast : Tendsto (fun n : ℕ => ((d n).1 : ℤ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hFirstNat
      have hTranslate := tendsto_atTop_add_const_left atTop x.1 hCast
      exact hTranslate.congr' <|
        Filter.Eventually.of_forall fun n => (hFirstEndpoint n).symm
    have hSecondEscape : Tendsto (fun n : ℕ => (π n).2) atTop atTop := by
      have hCast : Tendsto (fun n : ℕ => ((d n).2 : ℤ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hSecondNat
      have hTranslate := tendsto_atTop_add_const_left atTop x.2 hCast
      exact hTranslate.congr' <|
        Filter.Eventually.of_forall fun n => (hSecondEndpoint n).symm
    exact ⟨hGeodesic, hDirected, hFirstEscape, hSecondEscape⟩
  -- Recovery calibrates each selected successor, so its signed path is covered
  -- by the same event and the same arbitrary-ray conclusion.
  have hSelectedResult : ∀ s ∈ E, ∀ (sign : Bool) (x : Lattice),
      IsSemiInfiniteGeodesic (processEnvironment s) x
        (signedCocyclePath (fun a b => B ξ sign a b s) sign x) ∧
      IsDirectedInto
        (signedCocyclePath (fun a b => B ξ sign a b s) sign x)
        (Subtype.val '' supportFace g
          (oneSidedSupportTilt μ g hShape ξ sign)) ∧
      Tendsto (fun n => (signedCocyclePath
        (fun a b => B ξ sign a b s) sign x n).1) atTop atTop ∧
      Tendsto (fun n => (signedCocyclePath
        (fun a b => B ξ sign a b s) sign x n).2) atTop atTop := by
    intro s hs sign x
    have hC : s ∈ C := (hESubA hs).1
    let F : Lattice → Lattice → ℝ := fun a b => B ξ sign a b s
    have hAdd : isAdditive F := by
      intro a b c
      exact hCocycle s hC ξ sign a b c
    have hRec : recoversEnvironment (processEnvironment s) F :=
      hRecovery s hC ξ sign
    have hSelected := isSemiInfiniteGeodesic_signedCocyclePath
      (processEnvironment s) F hAdd hRec sign x
    have hCal := signedCocyclePath_calibrated
      (processEnvironment s) F hRec sign x
    exact hRayResult s hs sign x
      (signedCocyclePath F sign x) hSelected.1 hSelected.2.1 hCal
  refine ⟨E, hEMeasurable, hESubA.trans hASubC, hEFull, ?_, hRayResult,
    hSelectedResult⟩
  intro z s hs
  exact (processShiftInvariantCore_shift_iff A z s).2 hs

end LPP.GeodesicGeometry
