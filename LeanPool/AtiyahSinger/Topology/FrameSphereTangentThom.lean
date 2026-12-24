/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.FrameSphereTangentTubularNeighborhood
public import LeanPool.AtiyahSinger.Topology.ComplexificationBundleMap
public import LeanPool.AtiyahSinger.Topology.TangentEmbeddingPushforward
public import LeanPool.AtiyahSinger.Topology.ThomNaturality

/-!
# The original frame-sphere normal Thom map in tangent coordinates

Public module ID: M1860.

Scalar extension of the same actual normal equivalence transports the original
normal Thom class to the original complexified vector bundle. The previously
normalized tangent tube then has exactly the original tangent parametrization
in ordered real/imaginary coordinates. No arbitrary real normal equivalence or
new Thom operator is introduced.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology ComplexBundle
open scoped ContDiff TensorProduct

variable (r : ℕ) {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  [IsManifold 𝓘(ℝ, EB) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V 𝓘(ℝ, EB)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere
  normalBundleTopology verticalTangentTopology tangentBundleFullChartedSpace
  tangentBundle_full_isManifold

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

variable [T2Space B] [SecondCountableTopology B]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]

attribute [local instance] tangentBundleFullChartedSpace tangentBundle_full_isManifold
  normalBundleTopology complexifiedNormalPullbackTopology
  ComplexBundle.t2Space_totalSpace ComplexBundle.locallyCompactSpace_totalSpace

private theorem complexificationReIm_baseChange
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (v : ℂ ⊗[ℝ] E) :
    complexificationReIm F ((f.baseChange ℂ) v) =
      (f (complexificationReIm E v).1, f (complexificationReIm E v).2) := by
  induction v using TensorProduct.inductionOn with
  | tmul c v =>
    change complexificationReIm F (c ⊗ₜ[ℝ] f v) =
      (f (complexificationReIm E (c ⊗ₜ[ℝ] v)).1, f (complexificationReIm E (c ⊗ₜ[ℝ] v)).2)
    rw [(complexificationReIm_properties _).1, (complexificationReIm_properties _).1]
    simp only [map_smul]
  | add v w hv hw =>
    simp only [map_add, hv, hw, Prod.fst_add, Prod.snd_add]
    rfl

private def complexificationIsoOfFiberEquiv
    {X ModelSource ModelTarget : Type*} {Source Target : X → Type*}
    [∀ x, AddCommGroup (Source x)] [∀ x, Module ℝ (Source x)]
    [∀ x, AddCommGroup (Target x)] [∀ x, Module ℝ (Target x)]
    [TopologicalSpace (TotalSpace ModelSource Source)]
    [TopologicalSpace (TotalSpace ModelTarget Target)]
    (f : ∀ x, Source x ≃ₗ[ℝ] Target x)
    (hf : Continuous (fun z : TotalSpace ModelSource Source ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace ModelTarget Target)))
    (hi : Continuous (fun z : TotalSpace ModelTarget Target ↦
      (⟨z.proj, (f z.proj).symm z.snd⟩ : TotalSpace ModelSource Source))) :
    letI := complexificationTopology ModelSource Source
    letI := complexificationTopology ModelTarget Target
    Iso (fun x ↦ ℂ ⊗[ℝ] Source x) (fun x ↦ ℂ ⊗[ℝ] Target x) := by
  let := complexificationTopology ModelSource Source
  let := complexificationTopology ModelTarget Target
  refine
    { linearEquiv := fun x ↦ (f x).baseChange ℝ ℂ
      continuous_total := continuous_complexification_map (fun x ↦ (f x).toLinearMap) hf
      continuous_symm := ?_ }
  refine (continuous_complexification_map (fun x ↦ (f x).symm.toLinearMap) hi).congr ?_
  intro z
  apply TotalSpace.ext rfl
  apply heq_of_eq
  exact congrArg (fun g : ℂ ⊗[ℝ] Target z.proj ≃ₗ[ℂ] ℂ ⊗[ℝ] Source z.proj ↦ g z.snd)
    (LinearEquiv.baseChange_symm ℝ ℂ (Source z.proj) (Target z.proj) (f z.proj))

private theorem thom_openPushforward_of_homeomorph {X Y Target Base : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Target] [TopologicalSpace Base]
    [T2Space Y] [LocallyCompactSpace Y]
    [T2Space Target] [LocallyCompactSpace Target]
    (e : X ≃ₜ Y) (g : Y → Target) (hg : IsOpenEmbedding g)
    (f : X → Target) (hf : IsOpenEmbedding f)
    (source : CompactSupportKZero Base →+ CompactSupportKZero X)
    (target : CompactSupportKZero Base →+ CompactSupportKZero Y)
    (hmap : g ∘ e = f) (hThom : (compactSupportKZeroHomeomorph e).comp source = target) :
    (compactSupportKZeroOpenPushforward g hg).comp target =
      (compactSupportKZeroOpenPushforward f hf).comp source := by
  subst f
  rw [← hThom, ← AddMonoidHom.comp_assoc, ← compactSupportKZeroOpenPushforward_homeomorph,
    ← compactSupportKZeroOpenPushforward_comp]

/-- The original tangent comparison through the doubled normal model and stereographic chart. -/
def FrameSphereTangentThomComparison
    (H : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop :=
    letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓘(ℝ, EB)
    let J := 𝓘(ℝ, EB × R)
    let H' : SmoothHorizontalLift (smoothAssociatedSphereProjection S) := H
    let a := frameSphereStereographic (EB := EB) r V
    let j : ContMDiffMap I J B Z ∞ :=
      ⟨fun x ↦ a.symm ⟨x, 0⟩,
        (frameSphereStereographic_spec (EB := EB) r V).2.2.2.2.2.comp
          (contMDiff_zeroSection ℝ V)⟩
    let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := EB) r V
    letI : T2Space (TangentBundle I B) := (tangentBundle_topology EB B).1
    letI : LocallyCompactSpace (TangentBundle I B) :=
      ChartedSpace.locallyCompactSpace (EB × EB) (TangentBundle I B)
    letI : T2Space (TangentBundle J Z) := (tangentBundle_topology (EB × R) Z).1
    letI : LocallyCompactSpace (TangentBundle J Z) :=
      ChartedSpace.locallyCompactSpace ((EB × R) × (EB × R)) (TangentBundle J Z)
    let pr : ContMDiffMap I.tangent I (TangentBundle I B) B ∞ :=
      ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj (TangentSpace I)⟩
    let W := (pr : TangentBundle I B → B) *ᵖ V
    letI : FiberBundle (R × R) (W ×ᵇ W) := inferInstance
    let C := fun z : TangentBundle I B ↦ ℂ ⊗[ℝ] W z
    letI := complexificationTopology R W
    letI : IsFiniteRank C := isFiniteRank_complexification R W
    letI : T2Space (TotalSpace Unit C) := t2Space_totalSpace C
    letI : LocallyCompactSpace (TotalSpace Unit C) := locallyCompactSpace_totalSpace C
    letI := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
    let F := (exists_frameSphere_tangentParametrization (EB := EB) r V H).choose
    let eDouble := complexificationDoubleTotalHomeomorph R W
    let U : TopologicalSpace.Opens (TangentBundle J Z) :=
      ⟨Bundle.TotalSpace.proj ⁻¹' a.source,
        a.open_source.preimage (FiberBundle.continuous_proj (EB × R) (TangentSpace J))⟩
    let jF : C(TotalSpace Unit C, TangentBundle J Z) :=
      ⟨fun z ↦ (F (eDouble z) : TangentBundle J Z),
        continuous_subtype_val.comp (F.contMDiff.continuous.comp eDouble.continuous)⟩
    let hjF := U.isOpen.isOpenEmbedding_subtypeVal.comp
      (F.toHomeomorph.isOpenEmbedding.comp eDouble.isOpenEmbedding)
    (∀ x : B, H'.lift (j x) = mfderiv I J j x) →
    ∃ K : TangentNormalSplitting j hj,
      ∃ T : TubularNeighborhood (smoothTangentMap j) (isImmersion_smoothTangentMap j hj),
        ∀ (hC : ContinuousHermitianMetric C)
          (hN : ContinuousHermitianMetric (ComplexifiedNormalPullback j)),
          tangentEmbeddingPushforwardWith j hj K T hN =
            (compactSupportKZeroOpenPushforward jF hjF).comp hC.supportedThomHom

-- Every bundle map uses the same original normal quotient and native pullback topology.
/-- The actual frame-sphere tangent pushforward is its original vector-bundle Thom map
followed by the same tangent parametrization in real/imaginary coordinates. -/
theorem exists_frameSphere_tangentThom_comparison
    (H : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    FrameSphereTangentThomComparison r V H := by
  unfold FrameSphereTangentThomComparison
  classical
  let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
  let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let I := 𝓘(ℝ, EB)
  let J := 𝓘(ℝ, EB × R)
  let a := frameSphereStereographic (EB := EB) r V
  let j : ContMDiffMap I J B Z ∞ :=
    ⟨fun x ↦ a.symm ⟨x, 0⟩,
      (frameSphereStereographic_spec (EB := EB) r V).2.2.2.2.2.comp
        (contMDiff_zeroSection ℝ V)⟩
  let hj := isSmoothEmbedding_frameSphere_zeroSection (EB := EB) r V
  let := normalBundleFiberBundle j hj.isImmersion
  let := normalBundleVectorBundle j hj.isImmersion
  let := normalBundleContMDiffVectorBundle j hj.isImmersion
  let ν := NormalBundle I J j
  let N := NormalModel EB (EB × R)
  let : T2Space (TangentBundle I B) := (tangentBundle_topology EB B).1
  let : LocallyCompactSpace (TangentBundle I B) :=
    ChartedSpace.locallyCompactSpace (EB × EB) (TangentBundle I B)
  let : T2Space (TangentBundle J Z) := (tangentBundle_topology (EB × R) Z).1
  let : LocallyCompactSpace (TangentBundle J Z) :=
    ChartedSpace.locallyCompactSpace ((EB × R) × (EB × R)) (TangentBundle J Z)
  let pr : ContMDiffMap I.tangent I (TangentBundle I B) B ∞ :=
    ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj (TangentSpace I)⟩
  let W := (pr : TangentBundle I B → B) *ᵖ V
  let : FiberBundle (R × R) (W ×ᵇ W) := inferInstance
  let Y := (pr : TangentBundle I B → B) *ᵖ ν
  let normalAddCommGroup (z : TangentBundle I B) : AddCommGroup (Y z) :=
    inferInstanceAs (AddCommGroup (ν z.proj))
  let normalModule (z : TangentBundle I B) :
      @Module ℝ (Y z) _ (normalAddCommGroup z).toAddCommMonoid :=
    inferInstanceAs (Module ℝ (ν z.proj))
  let C := fun z : TangentBundle I B ↦ ℂ ⊗[ℝ] W z
  let CN := ComplexifiedNormalPullback j
  let : TopologicalSpace (TotalSpace Unit CN) := complexifiedNormalPullbackTopology j
  let := complexificationTopology R W
  let : IsFiniteRank C := isFiniteRank_complexification R W
  let : T2Space (TotalSpace Unit C) := t2Space_totalSpace C
  let : LocallyCompactSpace (TotalSpace Unit C) := locallyCompactSpace_totalSpace C
  let := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  let F := (exists_frameSphere_tangentParametrization (EB := EB) r V H).choose
  let eDouble := complexificationDoubleTotalHomeomorph R W
  let U : TopologicalSpace.Opens (TangentBundle J Z) :=
    ⟨Bundle.TotalSpace.proj ⁻¹' a.source,
      a.open_source.preimage (FiberBundle.continuous_proj (EB × R) (TangentSpace J))⟩
  let jF : C(TotalSpace Unit C, TangentBundle J Z) :=
    ⟨fun z ↦ (F (eDouble z) : TangentBundle J Z),
      continuous_subtype_val.comp (F.contMDiff.continuous.comp eDouble.continuous)⟩
  let hjF := U.isOpen.isOpenEmbedding_subtypeVal.comp
    (F.toHomeomorph.isOpenEmbedding.comp eDouble.isOpenEmbedding)
  dsimp only
  intro hH
  let tubular := exists_frameSphere_tangentTubularNeighborhood (EB := EB) r V H hH
  let K := tubular.choose
  let T := tubular.choose_spec.choose
  have hT := tubular.choose_spec.choose_spec
  let normalComparison := exists_frameSphere_normalEquiv (EB := EB) r V
  let e := normalComparison.choose
  have hef := normalComparison.choose_spec.2.1
  have hei := normalComparison.choose_spec.2.2
  -- Pull back the same actual normal equivalence and its inverse, then extend scalars.
  have hep : Continuous (fun z : TotalSpace R W ↦
      (⟨z.proj, e z.proj.proj z.snd⟩ : TotalSpace N Y)) := by
    rw [(inducing_pullbackTotalSpaceEmbedding N ν (pr : TangentBundle I B → B)).continuous_iff]
    exact (Pullback.continuous_proj R V (pr : TangentBundle I B → B)).prodMk
      (hef.continuous.comp (Pullback.continuous_lift R V (pr : TangentBundle I B → B)))
  have hepi : Continuous (fun z : TotalSpace N Y ↦
      (⟨z.proj, (e z.proj.proj).symm z.snd⟩ : TotalSpace R W)) := by
    rw [(inducing_pullbackTotalSpaceEmbedding R V (pr : TangentBundle I B → B)).continuous_iff]
    exact (Pullback.continuous_proj N ν (pr : TangentBundle I B → B)).prodMk
      (hei.continuous.comp (Pullback.continuous_lift N ν (pr : TangentBundle I B → B)))
  have hcoords (z : TangentBundle I B) (v : C z) :
      complexificationReIm (ν z.proj) (((e z.proj).toLinearMap.baseChange ℂ) v) =
        (e z.proj (complexificationReIm (W z) v).1,
          e z.proj (complexificationReIm (W z) v).2) := by
    exact @complexificationReIm_baseChange (W z) (Y z) _ _ (normalAddCommGroup z)
      (normalModule z) (e z.proj).toLinearMap v
  let : TopologicalSpace (TotalSpace Unit (fun z ↦ ℂ ⊗[ℝ] Y z)) := complexificationTopology N Y
  let : IsFiniteRank (fun z ↦ ℂ ⊗[ℝ] Y z) :=
    isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  let eC :=
    @complexificationIsoOfFiberEquiv (TangentBundle I B) R N W Y
      _ _ normalAddCommGroup normalModule _ _ (fun z ↦ (e z.proj).toLinearEquiv) hep hepi
  -- The same ordered real/imaginary pair enters K inverse and the same actual tube T.
  have hmap : (tangentEmbeddingTubularMap j hj K T).comp
      ⟨eC.totalHomeomorph, eC.totalHomeomorph.continuous⟩ = jF := by
    apply ContinuousMap.ext
    intro z
    change (T.diffeomorph ⟨z.proj, (K.equiv z.proj).symm
      (complexificationReIm (ν z.proj.proj) (((e z.proj.proj).toLinearMap.baseChange ℂ) z.snd))⟩ :
      TangentBundle J Z) = F (eDouble z)
    let tubeValue (v : Y z.proj × Y z.proj) : TangentBundle J Z :=
      T.diffeomorph ⟨z.proj, (K.equiv z.proj).symm v⟩
    have hTubeCoordinates := congrArg tubeValue (hcoords z.proj z.snd)
    have hTubeChart := hT z.proj (complexificationReIm (W z.proj) z.snd).1
      (complexificationReIm (W z.proj) z.snd).2
    exact hTubeCoordinates.trans hTubeChart
  refine ⟨K, T, ?_⟩
  intro hC hN
  -- Naturality of the actual supported Thom operator uses this complex-linear isomorphism.
  have hThom := hC.supportedThomHom_iso hN eC
  let tube := tangentEmbeddingTubularMap j hj K T
  have htube := isOpenEmbedding_tangentEmbeddingTubularMap j hj K T
  have hraw : tube ∘ eC.totalHomeomorph = jF :=
    congrArg (fun f : C(TotalSpace Unit C, TangentBundle J Z) ↦ (f : _ → _)) hmap
  let result := thom_openPushforward_of_homeomorph eC.totalHomeomorph tube htube jF hjF
    hC.supportedThomHom hN.supportedThomHom hraw hThom
  exact result

end AtiyahSinger
