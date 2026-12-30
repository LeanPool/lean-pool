/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseSignedDirectedness
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DirectionalFaceIntervals
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.WeakCalibratedRayGeometry
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Probability.InvariantFullEvents
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.UniformShapeAllStarts

/-!
# A common event for selected signed rays

We intersect fixed-direction events over a countable dense family and the exceptional
support-tilt directions. Horizontal order extends directedness to all interior directions on one
invariant event, as required by Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry



/-- Theorem A.4(a) and Remark A.5 of arXiv:1908.09040v3, and Theorem 4.3 of
arXiv:1510.00860v1: one measurable, full, shift-invariant event carries the uniform shape
estimate and makes every selected signed cocycle ray a semi-infinite geodesic directed into its
own support face. -/
theorem exists_common_signed_directedness_event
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
        -finiteTiltCoordinate (oneSidedSupportTilt μ g hShape ξ right).val i)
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
    (hDirectionOrder : ∀ s ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ x : Lattice, B ζ false x (x + (1, 0)) s ≤ B ξ true x (x + (1, 0)) s ∧
        B ξ true x (x + (0, 1)) s ≤ B ζ false x (x + (0, 1)) s)
    (hLeftLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1}) (𝓝 (B ξ false x y s)))
    (hRightLimits : ∀ s ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
      Tendsto (fun ζ => B ζ right x y s)
        (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1}) (𝓝 (B ξ true x y s))) :
    ∃ E : Set ProcessSample,
      MeasurableSet E ∧ P E = 1 ∧
      (∀ (z : Lattice) (s : ProcessSample), s ∈ E → processShift z s ∈ E) ∧
      (∀ s ∈ E, ∀ (x : Lattice) (ξ : InteriorDirection) (right : Bool),
        IsSemiInfiniteGeodesic (processEnvironment s) x
          (signedCocyclePath (fun a b => B ξ right a b s) right x) ∧
        IsDirectedInto (signedCocyclePath (fun a b => B ξ right a b s) right x)
          (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ right))) ∧
      (∀ s ∈ E, ∀ (x : Lattice), ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
          |lastPassage (processEnvironment s) x z -
            g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤ ε * ((z.1 + z.2 : ℕ) : ℝ)) := by
  classical
  -- Obtain a dense reference sequence and enumerate it together with the exceptional set.
  obtain ⟨D, hDense, _hDiff⟩ := exists_dense_differentiability_directions g
    hShape.2.2.1 hShape.2.1
  let references : Set InteriorDirection :=
    Set.range D ∪ exceptionalExtremeTiltDirections μ g hShape
  have hReferencesCountable : references.Countable :=
    signed_reference_directions_countable μ g hShape D
  obtain ⟨R, hReferencesRange⟩ := hReferencesCountable.exists_eq_range
    ⟨D 0, Or.inl (Set.mem_range_self 0)⟩
  have hDenseR : DenseRange R := by
    apply Dense.mono
      (s₁ := Set.range D) (s₂ := Set.range R)
    · intro ξ hξ
      rw [← hReferencesRange]
      exact Or.inl hξ
    · exact hDense
  -- Each reference index has the fixed-direction event for both signs.
  have hFixed := exists_fixed_direction_calibrated_ray_event
    μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  let fixedEvent : InteriorDirection → Set ProcessSample :=
    fun ξ => Classical.choose (hFixed ξ)
  have hFixedSpec (ξ : InteriorDirection) := Classical.choose_spec (hFixed ξ)
  have hFixedMeas (ξ : InteriorDirection) : MeasurableSet (fixedEvent ξ) :=
    (hFixedSpec ξ).1
  have hFixedFull (ξ : InteriorDirection) : P (fixedEvent ξ) = 1 :=
    (hFixedSpec ξ).2.2.1
  have hFixedSelected (ξ : InteriorDirection) :
      ∀ s ∈ fixedEvent ξ, ∀ (right : Bool) (x : Lattice),
        IsSemiInfiniteGeodesic (processEnvironment s) x
          (signedCocyclePath (fun a b => B ξ right a b s) right x) ∧
        IsDirectedInto (signedCocyclePath (fun a b => B ξ right a b s) right x)
          (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ right)) ∧
        Tendsto (fun n =>
          (signedCocyclePath (fun a b => B ξ right a b s) right x n).1) atTop atTop ∧
        Tendsto (fun n =>
          (signedCocyclePath (fun a b => B ξ right a b s) right x n).2) atTop atTop :=
    (hFixedSpec ξ).2.2.2.2.2
  -- The given support faces have actual endpoint maps for the dense extension.
  obtain ⟨left, right, hEndpoints⟩ := exists_supportFacesUnion_endpoints
    μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
    hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
    hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits
  have hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (oneSidedSupportTilt μ g hShape ξ false)
          (oneSidedSupportTilt μ g hShape ξ true) ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1 := by
    intro ξ η
    exact (hEndpoints ξ).2.2.2.2 η
  -- Transfer the shape theorem to the given process and retain a measurable full subset.
  have hEnvironmentPreserving :
      MeasurePreserving processEnvironment P (environmentLaw μ) :=
    ⟨measurable_fst, hWeightLaw⟩
  have hShapeAllStarts := LPP.ae_uniform_passage_shape_all_starts_of_origin
    μ g hShape.2.2.2
  have hShapeProcess : ∀ᵐ s ∂P, ∀ x : Lattice, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        |lastPassage (processEnvironment s) x z -
          g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤ ε * ((z.1 + z.2 : ℕ) : ℝ) :=
    hEnvironmentPreserving.quasiMeasurePreserving.ae hShapeAllStarts
  let ShapeGood : Set ProcessSample := {s | ∀ x : Lattice, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        |lastPassage (processEnvironment s) x z -
          g ((z.1 : ℝ≥0), (z.2 : ℝ≥0))| ≤ ε * ((z.1 + z.2 : ℕ) : ℝ)}
  have hShapeBadNull : P ShapeGoodᶜ = 0 := (mem_ae_iff).1 hShapeProcess
  obtain ⟨ShapeBadCover, hShapeBadSub, hShapeBadMeas, hShapeBadCoverNull⟩ :=
    exists_measurable_superset_of_null hShapeBadNull
  let ShapeEvent : Set ProcessSample := ShapeBadCoverᶜ
  have hShapeEventMeas : MeasurableSet ShapeEvent := hShapeBadMeas.compl
  have hShapeEventSub : ShapeEvent ⊆ ShapeGood := by
    intro s hs
    by_contra hNotGood
    exact hs (hShapeBadSub hNotGood)
  have hShapeEventAE : ShapeEvent ∈ ae P := by
    rw [mem_ae_iff]
    simpa only [ShapeEvent, compl_compl] using hShapeBadCoverNull
  -- Intersect the original event, shape event, and all countably many fixed events.
  let Good : Set ProcessSample := (C ∩ ShapeEvent) ∩ ⋂ n : ℕ, fixedEvent (R n)
  have hGoodMeas : MeasurableSet Good :=
    (hCMeasurable.inter hShapeEventMeas).inter
      (MeasurableSet.iInter fun n => hFixedMeas (R n))
  have hGoodAE : ∀ᵐ s ∂P, s ∈ Good := by
    have hCAE : ∀ᵐ s ∂P, s ∈ C :=
      (mem_ae_iff_prob_eq_one hCMeasurable).2 hCFull
    have hFixedAE : ∀ᵐ s ∂P, ∀ n : ℕ, s ∈ fixedEvent (R n) := by
      simp only [ae_all_iff]
      intro n
      exact (mem_ae_iff_prob_eq_one (hFixedMeas (R n))).2 (hFixedFull (R n))
    filter_upwards [hCAE, hShapeEventAE, hFixedAE] with s hsC hsShape hsFixed
    exact ⟨⟨hsC, hsShape⟩, Set.mem_iInter.mpr (fun n => hsFixed n)⟩
  have hGoodFull : P Good = 1 := (mem_ae_iff_prob_eq_one hGoodMeas).1 hGoodAE
  -- The shift core makes the countable good event measurable, full, and invariant.
  let E : Set ProcessSample := processShiftInvariantCore Good
  have hEMeas : MeasurableSet E := measurableSet_processShiftInvariantCore Good hGoodMeas
  have hEFull : P E = 1 :=
    measure_processShiftInvariantCore_eq_one P Good hGoodMeas hGoodFull
      (measurePreserving_processShift_of_stationary
        μ hμ hneg hpos g hShape P B C hWeightLaw hStationary hBMeasurable hBackward
        hIntegrable hMean hEqualGradients hCMeasurable hCFull hCInvariant hCovariance
        hCocycle hRecovery hSignOrder hDirectionOrder hLeftLimits hRightLimits)
  refine ⟨E, hEMeas, hEFull, ?_, ?_, ?_⟩
  · intro z s hs
    change processShift z s ∈ processShiftInvariantCore Good
    change s ∈ processShiftInvariantCore Good at hs
    exact (processShiftInvariantCore_shift_iff Good z s).2 hs
  · intro s hs x ξ rightTie
    change s ∈ processShiftInvariantCore Good at hs
    have hsGood : s ∈ Good := processShiftInvariantCore_subset Good hs
    rcases hsGood with ⟨⟨hsC, _hsShape⟩, hsFixedAll⟩
    have hsFixed (n : ℕ) : s ∈ fixedEvent (R n) := by
      exact (Set.mem_iInter.mp hsFixedAll) n
    let Bsample : InteriorDirection → Bool → Lattice → Lattice → ℝ :=
      fun ξ sign a b => B ξ sign a b s
    have hSample : ∀ ξ ∈ Set.range R ∪ exceptionalExtremeTiltDirections μ g hShape,
        ∀ (sign : Bool) (x : Lattice),
          IsDirectedInto (signedCocyclePath (Bsample ξ sign) sign x)
            (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign)) := by
      intro ζ hζ sign y
      have hζRange : ζ ∈ Set.range R := by
        rcases hζ with hζRange | hζExceptional
        · exact hζRange
        · rw [← hReferencesRange]
          exact Or.inr hζExceptional
      obtain ⟨n, rfl⟩ := hζRange
      rcases hFixedSelected (R n) s (hsFixed n) sign y with
        ⟨_hGeodesic, hDirected, _hFirstEscape, _hSecondEscape⟩
      exact hDirected
    have hSigned :
        ∀ (y : Lattice) (ξ : InteriorDirection) (sign : Bool),
          IsDirectedInto (signedCocyclePath (Bsample ξ sign) sign y)
            (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign)) := by
      exact isDirectedInto_signedCocyclePath_of_dense μ g hShape Bsample
        (fun ξ y => hSignOrder s hsC ξ y)
        (fun ξ ζ hξζ y => hDirectionOrder s hsC ξ ζ hξζ y)
        left right hInterval R hDenseR hSample
    have hAdd : isAdditive (Bsample ξ rightTie) := by
      intro a b c
      exact hCocycle s hsC ξ rightTie a b c
    have hRec : recoversEnvironment (processEnvironment s) (Bsample ξ rightTie) := by
      exact hRecovery s hsC ξ rightTie
    have hGeodesic := isSemiInfiniteGeodesic_signedCocyclePath
      (processEnvironment s) (Bsample ξ rightTie) hAdd hRec rightTie x
    exact ⟨hGeodesic, hSigned x ξ rightTie⟩
  · intro s hs x ε hε
    change s ∈ processShiftInvariantCore Good at hs
    have hsGood : s ∈ Good := processShiftInvariantCore_subset Good hs
    exact (hShapeEventSub hsGood.1.2) x ε hε

end LPP.GeodesicGeometry
