/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndex
public import LeanPool.AtiyahSinger.Analysis.OrthogonalPointIndex
public import LeanPool.AtiyahSinger.Topology.OrthogonalFixedPointPushforward
public import LeanPool.AtiyahSinger.Analysis.FrameSpherePolePushforward
public import LeanPool.AtiyahSinger.Analysis.TangentAnalyticIndex

/-!
# Analytic index of the original normal sphere zero section

Public module ID: M0640.

The exact geometric comparison identifies the tangent normal pushforward
with the actual south-pole associated twisted product. The sphere-bundle
multiplicativity theorem and the full orthogonal pole normalization then
recover the base index with the original trivial-line coefficient.

This is the zero-section case in SG III.13 Property 2. It retains the supplied
compatible metrics and adapted lift, and does not invoke an embedding-index
or final index theorem. The general embedding reduction and Euclidean model
transport are separate applications.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Function Manifold MeasureTheory Topology
open scoped ContDiff TensorProduct

variable {n : ℕ} (r : ℕ)
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V (𝓡 n)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere
  verticalTangentTopology

local notation "BModel" => EuclideanSpace ℝ (Fin n)
local notation "RModel" => EuclideanSpace ℝ (Fin r)
local notation "GO" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle GO P (OrthogonalSphere r)


attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  ComplexBundle.t2Space_totalSpace ComplexBundle.locallyCompactSpace_totalSpace
  tangentBundleFullChartedSpace tangentBundle_full_isManifold
  complexifiedNormalPullbackTopology continuousSMul_orthogonalSphereCotangent
  compactSpace_orthogonalGroup

variable [CompactSpace B] [T2Space B]

/-- The south-pole class is the twisted product using the original horizontal lift. -/
def FrameSpherePoleClassEquality
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop :=
  letI := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let eCot := associatedSphereCotangentHomeomorph S H
  let hQ := isPrincipalBundle_pullback (G := GO)
    (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
  letI := associatedBundle_t2Space
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  letI := associatedBundle_locallyCompactSpace
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  letI := eCot.t2Space
  letI := eCot.symm.isOpenEmbedding.locallyCompactSpace
  ∀ a : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)),
    frameSpherePoleCotangentClass (n := n) (r := r) V H false a =
      associatedSphereTwistedProduct S a
        (orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r false 1))

/-- Specializing the exact bilinear product comparison gives the original pole class. -/
theorem frameSpherePoleClass_eq_twistedProduct
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    FrameSpherePoleClassEquality r V H := by
  classical
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let eCot := associatedSphereCotangentHomeomorph S H
  let hQ := isPrincipalBundle_pullback (G := GO)
    (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
  let := associatedBundle_t2Space
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := associatedBundle_locallyCompactSpace
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := eCot.t2Space
  let := eCot.symm.isOpenEmbedding.locallyCompactSpace
  intro a
  let v := orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r false 1)
  have hproduct := associatedSphereTwistedProduct_eq_of_horizontalLift S H
  exact (congrArg (fun product ↦ product a v) hproduct).symm

variable [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

/-- The index of the south-pole class for the actual frame-sphere bundle. -/
def FrameSpherePoleCotangentIndexFormula
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop :=
  letI := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let eCot := associatedSphereCotangentHomeomorph S H
  let hQ := isPrincipalBundle_pullback (G := GO)
    (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
  letI := associatedBundle_t2Space
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  letI := associatedBundle_locallyCompactSpace
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  letI := eCot.t2Space
  letI := eCot.symm.isOpenEmbedding.locallyCompactSpace
  ∀ a : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)),
    associatedSphereAnalyticIndex S (frameSpherePoleCotangentClass (n := n) (r := r) V H false a) =
      analyticIndexOfComponents μ a

/-- Orthogonal pole normalization identifies the analytic index with the base index. -/
theorem frameSpherePoleCotangentIndex_formula
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    FrameSpherePoleCotangentIndexFormula r V μ H := by
  classical
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let eCot := associatedSphereCotangentHomeomorph S H
  let hQ := isPrincipalBundle_pullback (G := GO)
    (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
  let := associatedBundle_t2Space
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := associatedBundle_locallyCompactSpace
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := eCot.t2Space
  let := eCot.symm.isOpenEmbedding.locallyCompactSpace
  intro a
  let v := orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r false 1)
  have hindex := analyticIndex_associatedSphereTwistedProduct S μ a v
  have hClass := frameSpherePoleClass_eq_twistedProduct r V H a
  have hv : orthogonalSphereAnalyticIndex r v = 1 :=
    orthogonalSphereTangentAnalyticIndex_polePushforward r false 1
  have hAssociated := (congrArg (associatedRepresentationKZero S.toIsPrincipalBundle) hv).trans
    (map_one (associatedRepresentationKZero S.toIsPrincipalBundle))
  let f := cotangentProjection (n := n) (M := B)
  have hCoefficient := (congrArg (fun c ↦ complexKZeroCompactSupportAction f c a) hAssociated).trans
    (complexKZeroCompactSupportAction_one f a)
  exact (congrArg (associatedSphereAnalyticIndex S) hClass).trans
    (hindex.trans (congrArg (analyticIndexOfComponents μ) hCoefficient))

variable [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]

/-- The adapted zero-section normal pushforward has the specified base index. -/
def FrameSphereTangentPushforwardIndex
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (g : SmoothTangentMetric (n := n) (M := B))
    (h : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      ContMDiffRiemannianMetric 𝓘(ℝ, BModel × RModel) ∞ (BModel × RModel)
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _)) : Prop :=
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓡 n
    let J := 𝓘(ℝ, BModel × RModel)
    let q := smoothAssociatedSphereProjection S
    let H' : SmoothHorizontalLift q := H
    let h' : ContMDiffRiemannianMetric J ∞ (BModel × RModel) (TangentSpace J : Z → Type _) := h
    let d := (exists_tangentMusical_diffeomorph h').choose
    let eCot := associatedSphereCotangentHomeomorph S H'
    let a := frameSphereStereographic (EB := BModel) r V
    let j : ContMDiffMap I J B Z ∞ :=
      ⟨fun x ↦ a.symm ⟨x, 0⟩,
        (frameSphereStereographic_spec (EB := BModel) r V).2.2.2.2.2.comp
          (contMDiff_zeroSection ℝ V)⟩
    let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := BModel) r V
    letI : T2Space (TangentBundle I B) := (tangentBundle_topology BModel B).1
    letI : LocallyCompactSpace (TangentBundle I B) :=
      ChartedSpace.locallyCompactSpace (BModel × BModel) (TangentBundle I B)
    letI : T2Space (TangentBundle J Z) := (tangentBundle_topology (BModel × RModel) Z).1
    letI : LocallyCompactSpace (TangentBundle J Z) :=
      ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) (TangentBundle J Z)
    let hQ := isPrincipalBundle_pullback (G := GO)
      (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
    letI := associatedBundle_t2Space
      (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
    letI := associatedBundle_locallyCompactSpace
      (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
    letI := eCot.t2Space
    letI := eCot.symm.isOpenEmbedding.locallyCompactSpace
    letI := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
    (∀ (x : Z) (v : TangentSpace I (q x)),
      h'.inner x (H'.lift x v) = (g.inner (q x) v).comp (mfderiv J I q x)) →
    (∀ x : B, H'.lift (j x) = mfderiv I J j x) →
    ∃ K : TangentNormalSplitting j hj,
      ∃ T : TubularNeighborhood (smoothTangentMap j) (isImmersion_smoothTangentMap j hj),
        ∀ (hN : ContinuousHermitianMetric (ComplexifiedNormalPullback j))
          (u : CompactSupportKZero (TangentBundle I B)),
          associatedSphereAnalyticIndex S
            (compactSupportKZeroHomeomorph d.toHomeomorph
              (tangentEmbeddingPushforwardWith j hj K T hN u)) =
            tangentAnalyticIndex μ u

/-- The actual adapted zero-section normal pushforward preserves the analytic index. -/
theorem exists_frameSphere_tangentPushforward_index
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (g : SmoothTangentMetric (n := n) (M := B))
    (h : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      ContMDiffRiemannianMetric 𝓘(ℝ, BModel × RModel) ∞ (BModel × RModel)
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _)) :
    FrameSphereTangentPushforwardIndex r V μ H g h := by
  classical
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let I := 𝓡 n
  let J := 𝓘(ℝ, BModel × RModel)
  let q := smoothAssociatedSphereProjection S
  let d := (exists_tangentMusical_diffeomorph h).choose
  let eCot := associatedSphereCotangentHomeomorph S H
  let a := frameSphereStereographic (EB := BModel) r V
  let j : ContMDiffMap I J B Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := BModel) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := BModel) r V
  let TM := TangentBundle I B
  let TZ := TangentBundle J Z
  let X := CotangentTotalSpace (n := n) (M := B)
  let f := cotangentProjection (n := n) (M := B)
  let : T2Space TM := (tangentBundle_topology BModel B).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (BModel × BModel) TM
  let : T2Space TZ := (tangentBundle_topology (BModel × RModel) Z).1
  let : LocallyCompactSpace TZ :=
    ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) TZ
  let hQ := isPrincipalBundle_pullback (G := GO)
    (projection := orthogonalFrameProjection r V) (cotangentProjection (n := n) (M := B))
  let := associatedBundle_t2Space
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := associatedBundle_locallyCompactSpace
    (Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) hQ
  let := eCot.t2Space
  let := eCot.symm.isOpenEmbedding.locallyCompactSpace
  let := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  dsimp only [FrameSphereTangentPushforwardIndex]
  intro hcompat hH
  obtain ⟨K, T, hcomparison⟩ :=
    exists_frameSpherePole_tangentPushforward_comparison r V H g h hcompat hH
  refine ⟨K, T, ?_⟩
  intro hN u
  have hindex := frameSpherePoleCotangentIndex_formula r V μ H
    (compactSupportKZeroHomeomorph g.flatHomeomorph u)
  have hClassIndex := congrArg (associatedSphereAnalyticIndex S) (hcomparison hN u)
  have hMetricIndex := DFunLike.congr_fun (tangentAnalyticIndex_eq μ g) u
  exact hClassIndex.symm.trans (hindex.trans hMetricIndex.symm)

end AtiyahSinger
