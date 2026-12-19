/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AnalyticIndexDiffeomorph
public import LeanPool.AtiyahSinger.Analysis.OpenExtensionIndex
public import LeanPool.AtiyahSinger.Analysis.PreconnectedExcision
public import LeanPool.AtiyahSinger.Analysis.RelativeEllipticRealization
public import LeanPool.AtiyahSinger.Analysis.RelativeSymbolRepresentative
public import LeanPool.AtiyahSinger.Geometry.RelativeExcisionData
public import LeanPool.AtiyahSinger.Topology.FiniteCotangentComponents
public import LeanPool.AtiyahSinger.Topology.OpenCotangentRestriction
public import LeanPool.AtiyahSinger.Topology.RelativeSymbolExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndex
public import LeanPool.AtiyahSinger.Analysis.OrthogonalPointIndex
public import LeanPool.AtiyahSinger.Topology.OrthogonalFixedPointPushforward
public import LeanPool.AtiyahSinger.Analysis.FrameSphereEmbeddingIndex
public import LeanPool.AtiyahSinger.Analysis.LinearModelTangentIndex
public import LeanPool.AtiyahSinger.Analysis.TangentEmbeddingIndexLocality
public import LeanPool.AtiyahSinger.Analysis.TangentAnalyticIndex
public import LeanPool.AtiyahSinger.Geometry.EmbeddingFrameSphereNeighborhood
public import LeanPool.AtiyahSinger.Geometry.FrameSphereAdaptedHorizontalLift
public import LeanPool.AtiyahSinger.Geometry.FrameSphereStereographic
public import LeanPool.AtiyahSinger.Geometry.HorizontalLiftMetric
public import LeanPool.AtiyahSinger.Geometry.LinearModelMusical
public import LeanPool.AtiyahSinger.Topology.CotangentEmbeddingPushforward
public import LeanPool.AtiyahSinger.Topology.TangentFullModelDiffeomorphPushforward

/-!
# Analytic index and the original compact embedding pushforward

Public module ID: M0456.

P08 is SG III.13 Property 2, printed p.247, proved at the end of the index
argument on p.254. For a smooth embedding between compact manifolds without
boundary, the original tangent Thom-to-tube pushforward preserves the analytic
index. Its already defined musical conjugate gives the same statement on
the actual cotangent K groups, for arbitrary supplied smooth metrics and
independent positive smooth densities.

The full component analytic index is used on every original K class. The
source need not be connected or nonempty, the normal rank may be zero, and
symbol representatives need not have a common global rank. Properness is
retained as the witness already required by the original pushforward API;
for these compact sources it also follows from continuity and a Hausdorff
target. No extra dimension inequality is imposed on an empty source.

The proof follows the source: the actual normal neighborhood, its associated
sphere compactification, the original twisted-product formula, and the full
orthogonal fixed-point index. Equalities of the actual Thom and twisted-product
classes retain their coordinate normalization and positive proper homotopy.
The actual full-model musical square and common-open analytic excision give
the result for the supplied independent densities. The index-preservation
conclusion is not used to define the pushforward.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold MeasureTheory Topology
open scoped Manifold ContDiff


section AdaptedFrameIndex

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
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]

/-- The canonical zero-section pushforward preserves the original base index. -/
def FrameSphereCanonicalIndexFormula
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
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
  let a := frameSphereStereographic (EB := BModel) r V
  let j : ContMDiffMap I J B Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := BModel) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := BModel) r V
  let hpj : IsProperMap j := j.contMDiff.continuous.isProperMap
  let d := (exists_tangentMusical_diffeomorph h).choose
  letI : T2Space (TangentBundle I B) := (tangentBundle_topology BModel B).1
  letI : LocallyCompactSpace (TangentBundle I B) :=
    ChartedSpace.locallyCompactSpace (BModel × BModel) (TangentBundle I B)
  letI : T2Space (TangentBundle J Z) := (tangentBundle_topology (BModel × RModel) Z).1
  letI : LocallyCompactSpace (TangentBundle J Z) :=
    ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) (TangentBundle J Z)
  letI : ParacompactSpace (TangentBundle I B) := (tangentBundle_topology BModel B).2.2
  letI := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  let CZ := TotalSpace ((BModel × RModel) →L[ℝ] ℝ) (fun z : Z ↦ TangentSpace J z →L[ℝ] ℝ)
  ∃ ct2 : T2Space CZ, ∃ clc : LocallyCompactSpace CZ,
    letI := ct2
    letI := clc
    ∀ u : CompactSupportKZero (TangentBundle I B),
      associatedSphereAnalyticIndex S
        (compactSupportKZeroHomeomorph d.toHomeomorph
          (tangentEmbeddingPushforward j hj hpj u)) = tangentAnalyticIndex μ u

/-- An adapted lift and compatible metric together with the original normal pushforward index. -/
def FrameSphereAdaptedIndexData
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (g : SmoothTangentMetric (n := n) (M := B)) : Prop :=
  letI := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let I := 𝓡 n
  let J := 𝓘(ℝ, BModel × RModel)
  let q := smoothAssociatedSphereProjection S
  let a := frameSphereStereographic (EB := BModel) r V
  let j : ContMDiffMap I J B Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := BModel) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  ∃ H : SmoothHorizontalLift q,
    ∃ h : ContMDiffRiemannianMetric J ∞ (BModel × RModel) (TangentSpace J : Z → Type _),
      (∀ (x : Z) (v : TangentSpace I (q x)),
        h.inner x (H.lift x v) = (g.inner (q x) v).comp (mfderiv J I q x)) ∧
        (∀ x : B, H.lift (j x) = mfderiv I J j x) ∧
          FrameSphereCanonicalIndexFormula r V μ h

/-- Choose the adapted lift, compatible metric and original zero-section index witnesses. -/
theorem exists_frameSphereAdaptedIndexData
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (g : SmoothTangentMetric (n := n) (M := B)) :
    FrameSphereAdaptedIndexData r V μ g := by
  classical
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let J := 𝓘(ℝ, BModel × RModel)
  have hcontrol : associatedControl GO P (OrthogonalSphere r) Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quotient.inductionOn with
    | h z => exact ⟨z, ⟨Set.mem_univ z.1, Set.mem_univ z.2⟩, rfl⟩
  let : CompactSpace Z := ⟨by
    rw [← hcontrol]
    exact isCompact_associatedControl S.toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  obtain ⟨H, hH⟩ := exists_frameSphere_adaptedHorizontalLift (EB := BModel) r V
    (associatedSphereHorizontalLift S)
  let h₀ := smoothRiemannianMetric (EB := BModel × RModel) (BModel × RModel)
    (TangentSpace J : Z → Type _)
  have hmetric := @SmoothHorizontalLift.exists_compatibleMetric
    (BModel × RModel) BModel inferInstance inferInstance inferInstance inferInstance inferInstance
    Z B inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (smoothAssociatedSphereProjection S) H g h₀
  obtain ⟨h, _, hcompat⟩ := hmetric
  have hSphereResult := exists_frameSphere_tangentPushforward_index r V μ H g h
  have hSphereCompatible := hSphereResult hcompat
  have hSphereWitness := hSphereCompatible hH
  obtain ⟨K, T, hSphere⟩ := hSphereWitness
  let a := frameSphereStereographic (EB := BModel) r V
  let j : ContMDiffMap (𝓡 n) J B Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := BModel) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := BModel) r V
  have hpj : IsProperMap j := j.contMDiff.continuous.isProperMap
  let TM := TangentBundle (𝓡 n) B
  let TZ := TangentBundle J Z
  let : T2Space TM := (tangentBundle_topology BModel B).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (BModel × BModel) TM
  let : T2Space TZ := (tangentBundle_topology (BModel × RModel) Z).1
  let : LocallyCompactSpace TZ :=
    ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) TZ
  let : ParacompactSpace TM := (tangentBundle_topology BModel B).2.2
  let := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  let hN := (ComplexBundle.nonempty_continuousHermitianMetric (ComplexifiedNormalPullback j)).some
  have hWith : tangentEmbeddingPushforward j hj hpj =
      tangentEmbeddingPushforwardWith j hj K T hN := by
    unfold tangentEmbeddingPushforward
    exact tangentEmbeddingPushforwardWith_eq j hj _ _ _ _ _ _
  let dNative := (exists_tangentMusical_diffeomorph h).choose
  let := dNative.toHomeomorph.t2Space
  let := dNative.toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  refine ⟨H, h, hcompat, hH, inferInstance, inferInstance, ?_⟩
  intro u
  have hchoice := DFunLike.congr_fun hWith u
  exact (congrArg (fun w : CompactSupportKZero TZ ↦ associatedSphereAnalyticIndex S
    (compactSupportKZeroHomeomorph dNative.toHomeomorph w)) hchoice).trans (hSphere hN u)

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology Z] in
/-- The frame-sphere analytic index is independent of the Euclidean coordinate model. -/
theorem frameSphereAnalyticIndex_eq_linearModel {m : ℕ}
    [CompactSpace Z] (l : (BModel × RModel) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    analyticIndexLinearModel l Z = associatedSphereAnalyticIndex S := by
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  exact analyticIndexLinearModel_independent_equiv l Z
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm

end AdaptedFrameIndex

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  tangentBundleFullChartedSpace tangentBundle_full_isManifold
  normalBundleTopology orthogonalFrameTopology continuousSMul_orthogonalSphere
  complexifiedNormalPullbackTopology

variable {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]

private theorem embeddingTangentBundleTopology
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] :
    T2Space (TangentBundle 𝓘(ℝ, E) M) ∧ LocallyCompactSpace (TangentBundle 𝓘(ℝ, E) M) :=
  ⟨(tangentBundle_topology E M).1, ChartedSpace.locallyCompactSpace (E × E)
    (TangentBundle 𝓘(ℝ, E) M)⟩

section LinearModelEmbeddingData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin k))
  (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A positive density and exact tangent-index comparison for a linear model change. -/
def EmbeddingLinearModelIndexData
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : X → Type _)) : Prop :=
  letI : FiniteDimensional ℝ E := .of_injective e.toLinearMap e.injective
  letI := linearModelChartedSpace e X
  letI := isManifold_linearModelChartedSpace e X
  letI := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin k)) X
  let dModel := linearModelDiffeomorph e X
  ∃ heModel : IsSmoothEmbedding 𝓘(ℝ, E) (𝓡 k) ∞ dModel,
    ∃ hpModel : IsProperMap dModel,
      ∃ ρ : Measure X, ∃ hρ : IsSmoothPositiveMeasure (n := k) ρ,
        letI := hρ
        let d := (exists_tangentMusical_diffeomorph h).choose
        letI : T2Space (TangentBundle 𝓘(ℝ, E) X) := (tangentBundle_topology E X).1
        letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, E) X) :=
          ChartedSpace.locallyCompactSpace (E × E) _
        let c := cotangentLinearModelHomeomorph e X
        letI := c.symm.t2Space
        letI := c.isOpenEmbedding.locallyCompactSpace
        ∃ ht2 : T2Space (TangentBundle (𝓡 k) X),
          ∃ hlc : LocallyCompactSpace (TangentBundle (𝓡 k) X),
            letI := ht2
            letI := hlc
            ∃ t : TangentBundle 𝓘(ℝ, E) X ≃ₜ TangentBundle (𝓡 k) X,
              (∀ z, t z = tangentMap 𝓘(ℝ, E) (𝓡 k) dModel z) ∧
                tangentEmbeddingPushforward dModel.toContMDiffMap heModel hpModel =
                  compactSupportKZeroHomeomorph t ∧
                ∀ u : CompactSupportKZero (TangentBundle 𝓘(ℝ, E) X),
                  analyticIndexLinearModel e X (compactSupportKZeroHomeomorph d.toHomeomorph u) =
                    tangentAnalyticIndex ρ (compactSupportKZeroHomeomorph t u)


/-- Choose the native tangent model comparison with a smooth positive density. -/
theorem exists_embeddingLinearModelIndexData
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : X → Type _)) :
    EmbeddingLinearModelIndexData e X h := by
  classical
  let : FiniteDimensional ℝ E := .of_injective e.toLinearMap e.injective
  let := linearModelChartedSpace e X
  let := isManifold_linearModelChartedSpace e X
  let := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin k)) X
  let dModel := linearModelDiffeomorph e X
  have heModel : IsSmoothEmbedding 𝓘(ℝ, E) (𝓡 k) ∞ dModel :=
    isSmoothEmbedding_of_leftInverse dModel.toContMDiffMap dModel.symm.toContMDiffMap
      dModel.symm_apply_apply
  have hpModel : IsProperMap dModel := dModel.toHomeomorph.isProperMap
  obtain ⟨ρ, hρ⟩ := exists_smoothPositiveMeasure (n := k) (M := X)
  let := hρ
  have hTopology := embeddingTangentBundleTopology (EuclideanSpace ℝ (Fin k)) X
  obtain ⟨t, ht, hindex⟩ := exists_linearModelTangentIndex_comparison e X h ρ hρ
  have htMap (z : TangentBundle 𝓘(ℝ, E) X) :
      t z = tangentMap 𝓘(ℝ, E) (𝓡 k) dModel z := by
    rw [ht]
    change (⟨z.proj, e z.snd⟩ : TangentBundle (𝓡 k) X) =
      ⟨z.proj, mfderiv 𝓘(ℝ, E) (𝓡 k) (id : X → X) z.proj z.snd⟩
    rw [(contMDiff_mfderiv_linearModelId e X).2.1]
    rfl
  have hdiffeo := tangentEmbeddingPushforward_eq_of_diffeomorph dModel heModel hpModel t htMap
  exact ⟨heModel, hpModel, ρ, hρ, hTopology.1, hTopology.2, t, htMap, hdiffeo, hindex⟩

end LinearModelEmbeddingData

section ModelPushforwardComposition

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold 𝓘(ℝ, G) ∞ Z]
  [T2Space X] [T2Space Y] [T2Space Z]
  [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z]

private theorem embeddingPushforward_comp_homeomorph
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) X Y ∞)
    (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) Y Z ∞)
    (j : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, G) X Z ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
    (hj : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ j)
    (hpf : IsProperMap f) (hpg : IsProperMap g) (hpj : IsProperMap j)
    (hjv : ∀ x, j x = g (f x))
    (t : TangentBundle 𝓘(ℝ, F) Y ≃ₜ TangentBundle 𝓘(ℝ, G) Z)
    (hdiffeo :
      letI : T2Space (TangentBundle 𝓘(ℝ, F) Y) := (tangentBundle_topology F Y).1
      letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, F) Y) :=
        ChartedSpace.locallyCompactSpace (F × F) _
      letI : T2Space (TangentBundle 𝓘(ℝ, G) Z) := (tangentBundle_topology G Z).1
      letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, G) Z) :=
        ChartedSpace.locallyCompactSpace (G × G) _
      tangentEmbeddingPushforward g hg hpg = compactSupportKZeroHomeomorph t) :
    letI : T2Space (TangentBundle 𝓘(ℝ, F) Y) := (tangentBundle_topology F Y).1
    letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, F) Y) :=
      ChartedSpace.locallyCompactSpace (F × F) _
    letI : T2Space (TangentBundle 𝓘(ℝ, G) Z) := (tangentBundle_topology G Z).1
    letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, G) Z) :=
      ChartedSpace.locallyCompactSpace (G × G) _
    tangentEmbeddingPushforward j hj hpj =
      (compactSupportKZeroHomeomorph t).comp (tangentEmbeddingPushforward f hf hpf) := by
  classical
  let : T2Space (TangentBundle 𝓘(ℝ, F) Y) := (tangentBundle_topology F Y).1
  let : LocallyCompactSpace (TangentBundle 𝓘(ℝ, F) Y) :=
    ChartedSpace.locallyCompactSpace (F × F) _
  let : T2Space (TangentBundle 𝓘(ℝ, G) Z) := (tangentBundle_topology G Z).1
  let : LocallyCompactSpace (TangentBundle 𝓘(ℝ, G) Z) :=
    ChartedSpace.locallyCompactSpace (G × G) _
  have hjEq : j = g.comp f := by
    apply ContMDiffMap.ext
    intro x
    exact hjv x
  subst j
  exact (tangentEmbeddingPushforward_comp f g hf hg hpf hpg).trans
    (congrArg (fun p ↦ p.comp (tangentEmbeddingPushforward f hf hpf)) hdiffeo)

end ModelPushforwardComposition

section FrameSphereCommonOpenIndex

variable (r : ℕ) (V : M → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V (𝓡 n)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin r)) V]

/-- The original embedding and the frame-sphere section have diffeomorphic open neighborhoods. -/
private def FrameSphereCommonOpen (f : ContMDiffMap (𝓡 n) (𝓡 m) M N ∞) : Prop :=
  letI := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let Z := AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r)
  letI := associatedSphereChartedSpace S
  let a := frameSphereStereographic (EB := EuclideanSpace ℝ (Fin n)) r V
  let W : TopologicalSpace.Opens Z := ⟨a.source, a.open_source⟩
  ∃ l : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin r)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m),
    letI := linearModelChartedSpace l Z
    ∃ j : ContMDiffMap (𝓡 n) (𝓡 m) M Z ∞,
      IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ j ∧ IsProperMap j ∧
        (∀ x : M, j x = a.symm ⟨x, 0⟩) ∧
        ∃ (U : TopologicalSpace.Opens N) (s : ContMDiffMap (𝓡 n) (𝓡 m) M U ∞),
          IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ s ∧ IsProperMap s ∧
            (∀ x : M, (s x : N) = f x) ∧
            ∃ d : U ≃ₘ⟮𝓡 m, 𝓡 m⟯ W,
              ∀ x : M, (d (s x) : Z) = j x

private theorem frameSphereIndex_of_commonOpen
    (f : ContMDiffMap (𝓡 n) (𝓡 m) M N ∞)
    (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) (hp : IsProperMap f)
    (gM : SmoothTangentMetric (n := n) (M := M))
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure N) [IsSmoothPositiveMeasure (n := m) ν]
    (hneighborhood : FrameSphereCommonOpen r V f) :
    letI : T2Space (TangentBundle (𝓡 n) M) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin n)) M).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 n) M) :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) _
    letI : T2Space (TangentBundle (𝓡 m) N) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin m)) N).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 m) N) :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) _
    ∀ v : CompactSupportKZero (TangentBundle (𝓡 n) M),
      tangentAnalyticIndex ν (tangentEmbeddingPushforward f hf hp v) =
        tangentAnalyticIndex μ v := by
  classical
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let R := EuclideanSpace ℝ (Fin r)
  let TM := TangentBundle (𝓡 n) M
  let TN := TangentBundle (𝓡 m) N
  let : T2Space TM := (tangentBundle_topology En M).1
  let : T2Space TN := (tangentBundle_topology Em N).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (En × En) TM
  let : LocallyCompactSpace TN := ChartedSpace.locallyCompactSpace (Em × Em) TN
  intro v
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let GO := Matrix.orthogonalGroup (Fin r) ℝ
  let P := OrthogonalFrameBundle r V
  let Z := AssociatedBundle GO P (OrthogonalSphere r)
  let zTopology : TopologicalSpace Z := inferInstance
  let := zTopology
  let := S.toIsPrincipalBundle
  let nativeCharts := associatedSphereChartedSpace S
  let := nativeCharts
  let nativeManifold := associatedSphereIsManifold S
  let := nativeManifold
  let zT2 : T2Space Z := associatedBundle_t2Space S.toIsPrincipalBundle
  let := zT2
  have hcontrol : associatedControl GO P (OrthogonalSphere r) Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quotient.inductionOn with
    | h z => exact ⟨z, ⟨Set.mem_univ z.1, Set.mem_univ z.2⟩, rfl⟩
  let : CompactSpace Z := ⟨by
    rw [← hcontrol]
    exact isCompact_associatedControl S.toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  let zSecondCountable : SecondCountableTopology Z :=
    ChartedSpace.secondCountable_of_sigmaCompact (En × R) Z
  let := zSecondCountable
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have hRechartFamily := fun {k : ℕ} (l : (En × R) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) ↦
    frameSphereAnalyticIndex_eq_linearModel r V l
  let J := 𝓘(ℝ, En × R)
  let a := frameSphereStereographic (EB := En) r V
  let j₀ : ContMDiffMap (𝓡 n) J M Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := En) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  let hj₀ := isSmoothEmbedding_frameSphere_zeroSection (EB := En) r V
  have hpj₀ : IsProperMap j₀ := j₀.contMDiff.continuous.isProperMap
  let TZ := TangentBundle J Z
  let : T2Space TZ := (tangentBundle_topology (En × R) Z).1
  let : LocallyCompactSpace TZ :=
    ChartedSpace.locallyCompactSpace ((En × R) × (En × R)) TZ
  let u₀ := tangentEmbeddingPushforward j₀ hj₀ hpj₀ v
  -- The adapted frame construction retains the original lift, metric and index witnesses.
  obtain ⟨_H, h, _, _, hCotT2, hCotLC, hSphere⟩ := exists_frameSphereAdaptedIndexData r V μ gM
  let := hCotT2
  let := hCotLC
  let : ParacompactSpace TM := (tangentBundle_topology En M).2.2
  let := isFiniteRank_complexifiedNormalPullback j₀ hj₀.isImmersion
  let dNative := (exists_tangentMusical_diffeomorph h).choose
  let uCot := compactSupportKZeroHomeomorph dNative.toHomeomorph u₀
  have hSphereValue := hSphere v
  -- The original normal tube supplies a common open model, with its explicit ambient recharting.
  obtain ⟨l, hl⟩ := hneighborhood
  have hRechartMap := hRechartFamily l
  have hrechart := DFunLike.congr_fun hRechartMap uCot
  have hModelData := @exists_embeddingLinearModelIndexData
    (En × R) inferInstance inferInstance m l Z inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance h
  let modelCharts := linearModelChartedSpace l Z
  let := modelCharts
  let modelManifold := isManifold_linearModelChartedSpace l Z
  let := modelManifold
  obtain ⟨j, hj, hpj, hjv, U, s, hs, hps, hsf, d, hd⟩ := hl
  let W : TopologicalSpace.Opens Z := ⟨a.source, a.open_source⟩
  let dModel := linearModelDiffeomorph l Z
  obtain ⟨heModel, hpModel, ρ, hρ, modelT2, modelLC, t, _, hdiffeo, hindexModel⟩ := hModelData
  let := hρ
  let := modelT2
  let := modelLC
  have hmodelValue := hindexModel u₀
  have hpushGeometry := @embeddingPushforward_comp_homeomorph En (En × R) Em
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance M Z Z
    inferInstance inferInstance inferInstance zTopology nativeCharts nativeManifold
    zTopology modelCharts modelManifold
    inferInstance zT2 zT2 inferInstance zSecondCountable zSecondCountable
  have hpushMaps := hpushGeometry j₀ dModel.toContMDiffMap j hj₀ heModel hj hpj₀ hpModel hpj
  have hpushJ := hpushMaps hjv t hdiffeo
  have hpushValue := DFunLike.congr_fun hpushJ v
  -- The model index comparison uses this same tangent map and the supplied positive density.
  have hpushIndex := congrArg (tangentAnalyticIndex ρ) hpushValue
  have hmodel := hpushIndex.trans (hmodelValue.symm.trans hrechart)
  -- Analytic excision compares the original f and the same sphere section through that tube.
  have hlocal := tangentAnalyticIndex_embedding_eq_of_commonOpen
    (n := n) (m := m) (M := M) (O := U) (N := N) (P := Z)
    f hf hp j hj hpj s hs hps U W (Diffeomorph.refl (𝓡 m) U ∞) d hsf hd ν ρ v
  exact hlocal.trans (hmodel.trans hSphereValue)

end FrameSphereCommonOpenIndex

-- The original normal sphere, its two manifold models and four actual bundle maps coexist here.
-- Human-verified.
-- - Rank at a point and normalization of the analytic pushforward. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- SG Property 2: the actual cotangent embedding pushforward preserves every class's index. -/
theorem analyticIndexOfComponents_cotangentEmbeddingPushforward
    (f : ContMDiffMap (𝓡 n) (𝓡 m) M N ∞)
    (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) (hp : IsProperMap f)
    (gM : SmoothTangentMetric (n := n) (M := M))
    (gN : SmoothTangentMetric (n := m) (M := N))
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure N) [IsSmoothPositiveMeasure (n := m) ν]
    (u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := M))) :
    analyticIndexOfComponents ν (cotangentEmbeddingPushforward f hf hp gM gN u) =
      analyticIndexOfComponents μ u := by
  classical
  let En := EuclideanSpace ℝ (Fin n)
  let Em := EuclideanSpace ℝ (Fin m)
  let TM := TangentBundle (𝓡 n) M
  let TN := TangentBundle (𝓡 m) N
  let : T2Space TM := (tangentBundle_topology En M).1
  let : T2Space TN := (tangentBundle_topology Em N).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (En × En) TM
  let : LocallyCompactSpace TN := ChartedSpace.locallyCompactSpace (Em × Em) TN
  -- The empty source has zero reduced K group; no codimension inequality is used there.
  rcases isEmpty_or_nonempty M with hM | hM
  · let := hM
    let X := CotangentTotalSpace (n := n) (M := M)
    have hzero : u = 0 := by
      apply Subtype.ext
      have hsplit : (algebraMap ℂ C(OnePoint X, ℂ)).comp
          (ContinuousMap.evalAlgHom ℂ ℂ (OnePoint.infty : OnePoint X)).toRingHom =
          RingHom.id C(OnePoint X, ℂ) := by
        ext a z
        change a OnePoint.infty = a z
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z => exact isEmptyElim z.proj
      have hu := u.property
      change kZeroMap (ContinuousMap.evalAlgHom ℂ ℂ
        (OnePoint.infty : OnePoint X)).toRingHom u.val = 0 at hu
      have h := congrArg (kZeroMap (algebraMap ℂ C(OnePoint X, ℂ))) hu
      rw [← AddMonoidHom.comp_apply, ← kZeroMap_comp, hsplit, kZeroMap_id] at h
      simpa using h
    rw [hzero, map_zero, map_zero, map_zero]
  · let := hM
    let v := (tangentCotangentKZeroEquiv gM).symm u
    let r := Module.finrank ℝ Em - Module.finrank ℝ En
    let V := NormalBundle (𝓡 n) (𝓡 m) f
    let := normalBundleFiberBundle f hf.isImmersion
    let := normalBundleVectorBundle f hf.isImmersion
    let := normalBundleContMDiffVectorBundle f hf.isImmersion
    let : ∀ x, TopologicalSpace (V x) := fun _ ↦ inferInstance
    let : ∀ x, AddCommGroup (V x) := fun _ ↦ inferInstance
    let : ∀ x, Module ℝ (V x) := fun _ ↦ inferInstance
    let : ∀ x, IsTopologicalAddGroup (V x) := fun _ ↦ inferInstance
    let : ∀ x, ContinuousConstSMul ℝ (V x) := fun _ ↦ inferInstance
    -- The metric is placed on the actual quotient normal bundle and its original atlas.
    let gV := smoothRiemannianMetric (EB := En) (NormalModel En Em) V
    let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
    let : ∀ x, NormedAddCommGroup (V x) :=
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    let : ∀ x, InnerProductSpace ℝ (V x) := instInnerProductSpaceReal
    let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (NormalModel En Em) V :=
      ⟨gV.inner, gV.contMDiff, fun _ _ _ ↦ rfl⟩
    have hneighborhood : FrameSphereCommonOpen r V f :=
      exists_normal_frameSphere_neighborhood f hf hp
    have hindex := frameSphereIndex_of_commonOpen r V f hf hp gM μ ν hneighborhood v
    have hνMap := DFunLike.congr_fun (tangentAnalyticIndex_eq ν gN)
      (tangentEmbeddingPushforward f hf hp v)
    have hμMap := DFunLike.congr_fun (tangentAnalyticIndex_eq μ gM) v
    have htranslated := hνMap.symm.trans (hindex.trans hμMap)
    simpa only [v, cotangentEmbeddingPushforward, AddMonoidHom.comp_apply,
      AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      AddEquiv.apply_symm_apply] using htranslated

-- Human-verified.
-- - Rank at a point and normalization of the analytic pushforward. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The same compact embedding compatibility on SG's original tangent K groups. -/
theorem tangentAnalyticIndex_tangentEmbeddingPushforward
    (f : ContMDiffMap (𝓡 n) (𝓡 m) M N ∞)
    (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) (hp : IsProperMap f)
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure N) [IsSmoothPositiveMeasure (n := m) ν] :
    letI : T2Space (TangentBundle (𝓡 n) M) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin n)) M).1
    letI : T2Space (TangentBundle (𝓡 m) N) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin m)) N).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 n) M) :=
      ChartedSpace.locallyCompactSpace
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (TangentBundle (𝓡 n) M)
    letI : LocallyCompactSpace (TangentBundle (𝓡 m) N) :=
      ChartedSpace.locallyCompactSpace
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) (TangentBundle (𝓡 m) N)
    ∀ u : CompactSupportKZero (TangentBundle (𝓡 n) M),
      tangentAnalyticIndex ν (tangentEmbeddingPushforward f hf hp u) =
        tangentAnalyticIndex μ u := by
  /- Stage 1: choose existing smooth tangent metrics on the original M and
  N. The supplied-metric formula tangentAnalyticIndex_eq expresses both
  displayed maps using exactly their musical K equivalences and the
  original component indices.
  Stage 2: apply the preceding cotangent compatibility to the forward
  musical image of this same u. In cotangentEmbeddingPushforward the
  source inverse musical map cancels that exact forward equivalence;
  the remaining target musical map is the one in Stage 1. Thus the
  middle homomorphism is the original tangentEmbeddingPushforward of f,
  not a new map defined by requiring index preservation.
  Stage 3: metric independence removes the auxiliary choices. The given
  density on each separate manifold remains unchanged. The same argument
  includes zero normal rank, disconnected and empty compact manifolds. -/
  classical
  intro u
  let gM : SmoothTangentMetric (n := n) (M := M) :=
    Classical.choice SmoothTangentMetric.nonempty
  let gN : SmoothTangentMetric (n := m) (M := N) :=
    Classical.choice SmoothTangentMetric.nonempty
  -- Use the same forward musical image as the input to the cotangent formula.
  have hindex := analyticIndexOfComponents_cotangentEmbeddingPushforward f hf hp gM gN
    μ ν ((tangentCotangentKZeroEquiv gM) u)
  rw [tangentAnalyticIndex_eq ν gN, tangentAnalyticIndex_eq μ gM]
  simpa only [cotangentEmbeddingPushforward, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    AddEquiv.symm_apply_apply] using hindex

end AtiyahSinger
