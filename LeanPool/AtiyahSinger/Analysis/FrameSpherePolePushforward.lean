/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.FrameSpherePoleThom
public import LeanPool.AtiyahSinger.Geometry.FrameSphereCotangentPoleComparison
public import LeanPool.AtiyahSinger.Geometry.FrameSpherePositiveCoordinates
public import LeanPool.AtiyahSinger.Topology.FrameSphereTangentThom
public import LeanPool.AtiyahSinger.Topology.TangentComplexificationMusical

/-!
# The original frame-sphere pole class and its tangent embedding pushforward

Public module ID: M0641.

Compare the actual associated south-pole class with the normal Thom-to-tube
map. The metric flat base change retains the original complexified vector;
the cotangent pole has the verified reciprocal scales and positive correction.
Its proper homotopy removes this same correction before normal Thom naturality.
No equality of analytic indices enters this class comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Function Manifold Topology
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

variable [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ)
    (OrthogonalFrameBundle r V) (OrthogonalSphere r))]

-- The full type retains the original associated quotient, two pullbacks and the normal tube.

/-- The original south-pole class and the tangent normal pushforward in compatible metrics. -/
def FrameSpherePoleTangentPushforwardComparison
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
          frameSpherePoleCotangentClass (n := n) (r := r) V H' false
            (compactSupportKZeroHomeomorph g.flatHomeomorph u) =
            compactSupportKZeroHomeomorph d.toHomeomorph
              (tangentEmbeddingPushforwardWith j hj K T hN u)

private theorem framePole_homeomorph_eq_id_of_properHomotopy
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (c : X ≃ₜ X) (HC : ContinuousMap.Homotopy (ContinuousMap.id X) ⟨c, c.continuous⟩)
    (hHC : IsProperMap HC) :
    compactSupportKZeroHomeomorph c = AddMonoidHom.id _ := by
  have h := compactSupportKZeroPullback_eq_of_proper_homotopy isProperMap_id
    c.isProperMap HC hHC
  rw [compactSupportKZeroPullback_id] at h
  change AddMonoidHom.id _ = compactSupportKZeroHomeomorph c.symm at h
  have hc := compactSupportKZeroHomeomorph_symm c
  rw [← h, AddMonoidHom.id_comp] at hc
  exact hc

private theorem framePole_openPushforward_comp_of_homotopy
    {A B Q D E : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace E]
    [T2Space B] [T2Space Q] [T2Space D] [T2Space E]
    [LocallyCompactSpace B] [LocallyCompactSpace Q]
    [LocallyCompactSpace D] [LocallyCompactSpace E]
    (qM : C(A, B)) (hqM : IsOpenEmbedding qM)
    (jP : C(B, E)) (hjP : IsOpenEmbedding jP)
    (eDouble : A ≃ₜ Q) (c : Q ≃ₜ Q) (k : C(Q, D)) (hk : IsOpenEmbedding k)
    (d : D ≃ₜ E)
    (hraw : (jP : B → E) ∘ qM = d ∘ k ∘ c ∘ eDouble)
    (hcK : compactSupportKZeroHomeomorph c = AddMonoidHom.id _) :
    (compactSupportKZeroOpenPushforward jP hjP).comp
      (compactSupportKZeroOpenPushforward qM hqM) =
      (compactSupportKZeroHomeomorph d).comp
        (compactSupportKZeroOpenPushforward (k ∘ eDouble)
          (hk.comp eDouble.isOpenEmbedding)) := by
  calc
    _ = compactSupportKZeroOpenPushforward (jP ∘ qM) (hjP.comp hqM) :=
      (compactSupportKZeroOpenPushforward_comp qM hqM jP hjP).symm
    _ = compactSupportKZeroOpenPushforward (d ∘ k ∘ c ∘ eDouble)
        (d.isOpenEmbedding.comp
          (hk.comp (c.isOpenEmbedding.comp eDouble.isOpenEmbedding))) := by
      simp only [hraw]
    _ = (compactSupportKZeroOpenPushforward d d.isOpenEmbedding).comp
        ((compactSupportKZeroOpenPushforward k hk).comp
          ((compactSupportKZeroOpenPushforward c c.isOpenEmbedding).comp
            (compactSupportKZeroOpenPushforward eDouble eDouble.isOpenEmbedding))) := by
      rw [compactSupportKZeroOpenPushforward_comp (k ∘ c ∘ eDouble)
        (hk.comp (c.isOpenEmbedding.comp eDouble.isOpenEmbedding))
        d d.isOpenEmbedding,
        compactSupportKZeroOpenPushforward_comp (c ∘ eDouble)
          (c.isOpenEmbedding.comp eDouble.isOpenEmbedding) k hk,
        compactSupportKZeroOpenPushforward_comp eDouble eDouble.isOpenEmbedding
          c c.isOpenEmbedding]
    _ = _ := by
      rw [compactSupportKZeroOpenPushforward_homeomorph d,
        compactSupportKZeroOpenPushforward_homeomorph c, hcK, AddMonoidHom.id_comp,
        ← compactSupportKZeroOpenPushforward_comp eDouble eDouble.isOpenEmbedding k hk]

private def frameSphereTangentChartMap
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓡 n
    let J := 𝓘(ℝ, BModel × RModel)
    let TM := TangentBundle I B
    let TZ := TangentBundle J Z
    let pr : ContMDiffMap I.tangent I TM B ∞ :=
      ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
    let WT := (pr : TM → B) *ᵖ V
    letI : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
    let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
    letI := complexificationTopology RModel WT
    C(TotalSpace Unit CT, TZ) :=
  letI := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let I := 𝓡 n
  let TM := TangentBundle I B
  let pr : ContMDiffMap I.tangent I TM B ∞ :=
    ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
  let WT := (pr : TM → B) *ᵖ V
  letI : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
  letI := complexificationTopology RModel WT
  let F := (exists_frameSphere_tangentParametrization r V H).choose
  let eDouble := complexificationDoubleTotalHomeomorph RModel WT
  ⟨fun z ↦ (F (eDouble z) : TangentBundle 𝓘(ℝ, BModel × RModel) Z),
    continuous_subtype_val.comp (F.contMDiff.continuous.comp eDouble.continuous)⟩

omit [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [T2Space (AssociatedBundle GO P (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle GO P (OrthogonalSphere r))] in
private theorem frameSphereTangentChartMap_isOpenEmbedding
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓡 n
    let TM := TangentBundle I B
    let pr : ContMDiffMap I.tangent I TM B ∞ :=
      ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
    let WT := (pr : TM → B) *ᵖ V
    letI : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
    letI := complexificationTopology RModel WT
    IsOpenEmbedding (frameSphereTangentChartMap r V H) := by
  delta frameSphereTangentChartMap
  dsimp only
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let I := 𝓡 n
  let J := 𝓘(ℝ, BModel × RModel)
  let TM := TangentBundle I B
  let TZ := TangentBundle J Z
  let pr : ContMDiffMap I.tangent I TM B ∞ :=
    ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
  let WT := (pr : TM → B) *ᵖ V
  let : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
  let := complexificationTopology RModel WT
  let a := frameSphereStereographic (EB := BModel) r V
  let F := (exists_frameSphere_tangentParametrization r V H).choose
  let eDouble := complexificationDoubleTotalHomeomorph RModel WT
  let U : TopologicalSpace.Opens TZ :=
    ⟨TotalSpace.proj ⁻¹' a.source,
      a.open_source.preimage (FiberBundle.continuous_proj (BModel × RModel) (TangentSpace J))⟩
  exact U.isOpen.isOpenEmbedding_subtypeVal.comp
    (F.toHomeomorph.isOpenEmbedding.comp eDouble.isOpenEmbedding)

private def FrameSpherePoleTangentChartComparison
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
    letI : T2Space (TangentBundle I B) := (tangentBundle_topology BModel B).1
    letI : LocallyCompactSpace (TangentBundle I B) :=
      ChartedSpace.locallyCompactSpace (BModel × BModel) (TangentBundle I B)
    letI : T2Space (TangentBundle J Z) := (tangentBundle_topology (BModel × RModel) Z).1
    letI : LocallyCompactSpace (TangentBundle J Z) :=
      ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) (TangentBundle J Z)
    let TM := TangentBundle I B
    let pr : ContMDiffMap I.tangent I TM B ∞ :=
      ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
    let WT := (pr : TM → B) *ᵖ V
    letI : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
    let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
    letI := complexificationTopology RModel WT
    letI := isFiniteRank_complexification RModel WT
    let jF := frameSphereTangentChartMap r V H'
    let hjF := frameSphereTangentChartMap_isOpenEmbedding r V H'
    (∀ (x : Z) (v : TangentSpace I (q x)),
      h'.inner x (H'.lift x v) = (g.inner (q x) v).comp (mfderiv J I q x)) →
    ∀ (hT : ContinuousHermitianMetric CT) (u : CompactSupportKZero TM),
      frameSpherePoleCotangentClass (n := n) (r := r) V H' false
        (compactSupportKZeroHomeomorph g.flatHomeomorph u) =
          compactSupportKZeroHomeomorph d.toHomeomorph
            (compactSupportKZeroOpenPushforward jF hjF (hT.supportedThomHom u))

private theorem framePole_chartClass_of_compositions
    {BaseT BaseC A B D E : Type*} [TopologicalSpace BaseT] [TopologicalSpace BaseC]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace E]
    [T2Space B] [T2Space D] [T2Space E]
    (base : CompactSupportKZero BaseT →+ CompactSupportKZero BaseC)
    (thomT : CompactSupportKZero BaseT →+ CompactSupportKZero A)
    (thomC : CompactSupportKZero BaseC →+ CompactSupportKZero B)
    (pole : CompactSupportKZero BaseC → CompactSupportKZero E)
    (q : C(A, B)) (hq : IsOpenEmbedding q)
    (jP : C(B, E)) (hjP : IsOpenEmbedding jP)
    (jF : C(A, D)) (hjF : IsOpenEmbedding jF) (d : D ≃ₜ E)
    (hClass : ∀ a, pole a = compactSupportKZeroOpenPushforward jP hjP (thomC a))
    (hThom : (compactSupportKZeroOpenPushforward q hq).comp thomT = thomC.comp base)
    (hPush : (compactSupportKZeroOpenPushforward jP hjP).comp
      (compactSupportKZeroOpenPushforward q hq) =
        (compactSupportKZeroHomeomorph d).comp (compactSupportKZeroOpenPushforward jF hjF))
    (u : CompactSupportKZero BaseT) :
    pole (base u) = compactSupportKZeroHomeomorph d
      (compactSupportKZeroOpenPushforward jF hjF (thomT u)) := by
  have hThomU := DFunLike.congr_fun hThom u
  have hPushU := DFunLike.congr_fun hPush (thomT u)
  exact (hClass _).trans
    ((congrArg (compactSupportKZeroOpenPushforward jP hjP) hThomU.symm).trans hPushU)

omit [CompactSpace B] in
private theorem framePoleBaseTangentTopology :
    T2Space (TangentBundle (𝓡 n) B) ∧ LocallyCompactSpace (TangentBundle (𝓡 n) B) := by
  exact ⟨(tangentBundle_topology BModel B).1,
    ChartedSpace.locallyCompactSpace (BModel × BModel) (TangentBundle (𝓡 n) B)⟩

omit [CompactSpace B] [T2Space B] [SecondCountableTopology B] in
private theorem framePoleSphereTangentTopology :
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let J := 𝓘(ℝ, BModel × RModel)
    T2Space (TangentBundle J Z) ∧ LocallyCompactSpace (TangentBundle J Z) := by
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let J := 𝓘(ℝ, BModel × RModel)
  exact ⟨(tangentBundle_topology (BModel × RModel) Z).1,
    ChartedSpace.locallyCompactSpace ((BModel × RModel) × (BModel × RModel)) (TangentBundle J Z)⟩

private def FramePoleMusicalThomData (g : SmoothTangentMetric (n := n) (M := B)) : Prop :=
  type_of% (exists_tangentComplexification_musical_thomMap RModel V g)

private def framePoleWitnessData {A : Type*} {p : A → Prop} (h : ∃ a, p a) :
    {a : A // p a} := ⟨h.choose, h.choose_spec⟩

private def framePoleThreeWitnessData {A B C : Type*}
    {p : A → Prop} {q : A → B → Prop} {spec : B → C → Prop}
    (h : ∃ a, p a ∧ ∃ b, q a b ∧ ∃ c, spec b c) :
    {t : A × B × C // p t.1 ∧ q t.1 t.2.1 ∧ spec t.2.1 t.2.2} :=
  ⟨(h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2.choose),
    h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2.choose_spec⟩

private def framePoleFrameWitnessData
    (H : letI := continuousSMul_orthogonalFrame r V (𝓡 n)
      let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (h : HasFrameSpherePoleThomOpenMap (n := n) (r := r) V H false) :=
  framePoleThreeWitnessData h

private def FramePoleChartMapSquare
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
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _))
    (positiveProvider : FrameSpherePositiveCoordinatesProperHomotopy r V h)
    (musicalProvider : FramePoleMusicalThomData r V g)
    (frameProvider : HasFrameSpherePoleThomOpenMap (n := n) (r := r) V H false) : Prop :=
    letI := continuousSMul_orthogonalFrame r V (𝓡 n)
    let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let I := 𝓡 n
    let J := 𝓘(ℝ, BModel × RModel)
    let q := smoothAssociatedSphereProjection S
    let TM := TangentBundle I B
    let pr : ContMDiffMap I.tangent I TM B ∞ :=
      ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
    let WT := (pr : TM → B) *ᵖ V
    letI : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
    let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
    letI := complexificationTopology RModel WT
    letI := complexificationTopology RModel V
    let F := (exists_frameSphere_tangentParametrization r V H).choose
    let eDouble := complexificationDoubleTotalHomeomorph RModel WT
    let d := (exists_tangentMusical_diffeomorph h).choose
    let qM := (framePoleWitnessData musicalProvider).val
    let jP := (framePoleFrameWitnessData r V H frameProvider).val.2.2
    let c := (framePoleWitnessData positiveProvider).val
    (∀ (x : Z) (v : TangentSpace I (q x)),
      h.inner x (H.lift x v) = (g.inner (q x) v).comp (mfderiv J I q x)) →
    ∀ z : TotalSpace Unit CT,
      jP (qM z) = d (F (c (eDouble z)) : TangentBundle J Z)

private theorem framePole_frameExists {Base : Type*} (fiber : Base → Type*)
    [∀ b, NormedAddCommGroup (fiber b)] [∀ b, InnerProductSpace ℝ (fiber b)]
    (surjectiveProjection : Function.Surjective (orthogonalFrameProjection r fiber))
    (b : Base) : Nonempty (RModel ≃ₗᵢ[ℝ] fiber b) := by
  obtain ⟨p₀, hp₀⟩ := surjectiveProjection b
  rcases p₀ with ⟨b₀, frame⟩
  change b₀ = b at hp₀
  subst b₀
  exact ⟨frame⟩

omit [T2Space (AssociatedBundle GO P (OrthogonalSphere r))]
  [SecondCountableTopology (AssociatedBundle GO P (OrthogonalSphere r))] in
private theorem framePole_chartMapSquare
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
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _))
    (positiveProvider : FrameSpherePositiveCoordinatesProperHomotopy r V h)
    (musicalProvider : FramePoleMusicalThomData r V g)
    (frameProvider : HasFrameSpherePoleThomOpenMap (n := n) (r := r) V H false) :
    FramePoleChartMapSquare r V H g h positiveProvider musicalProvider frameProvider := by
  delta FramePoleChartMapSquare
  classical
  let := continuousSMul_orthogonalFrame r V (𝓡 n)
  let S := smoothOrthogonalFrameAtlas r V (𝓡 n)
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let I := 𝓡 n
  let J := 𝓘(ℝ, BModel × RModel)
  let TM := TangentBundle I B
  let TZ := TangentBundle J Z
  let X := CotangentTotalSpace (n := n) (M := B)
  let f := cotangentProjection (n := n) (M := B)
  let d := (exists_tangentMusical_diffeomorph h).choose
  let CB := fun b : B ↦ ℂ ⊗[ℝ] V b
  let := complexificationTopology RModel V
  let := isFiniteRank_complexification RModel V
  let p : ContMDiffMap I.tangent I TM B ∞ :=
    ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
  let WT := (p : TM → B) *ᵖ V
  let : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
  let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
  let := complexificationTopology RModel WT
  let F := (exists_frameSphere_tangentParametrization r V H).choose
  let eDouble := complexificationDoubleTotalHomeomorph RModel WT
  let D := TotalSpace (RModel × RModel) (WT ×ᵇ WT)
  dsimp only
  intro hcompat
  let frameData := framePoleFrameWitnessData r V H frameProvider
  let musicalData := framePoleWitnessData musicalProvider
  let positiveData := framePoleWitnessData positiveProvider
  let e := frameData.val.1
  let eF := frameData.val.2.1
  let jP := frameData.val.2.2
  have he := frameData.property.1
  have heF := frameData.property.2.1
  have hjPv := frameData.property.2.2.choose_spec.1
  let qM := musicalData.val
  have hqMv := musicalData.property.choose_spec.1
  let c := positiveData.val
  have hc := positiveData.property.1
  rintro ⟨⟨b, ξ⟩, v⟩
  let frame := Classical.choice (framePole_frameExists r V
    S.toIsPrincipalBundle.projection_properties.2.2 b)
  let p₀ : P := ⟨b, frame⟩
  let uv := complexificationReIm (V b) v
  let z : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2
    (fun i ↦ (frame.symm uv.1 i : ℂ) + Complex.I * (frame.symm uv.2 i : ℂ))
  have hre : frame (WithLp.toLp 2 (fun i ↦ (z i).re)) = uv.1 := by
    have hz : WithLp.toLp 2 (fun i ↦ (z i).re) = frame.symm uv.1 := by
      ext i
      simp [z]
    rw [hz, frame.apply_symm_apply]
  have him : frame (WithLp.toLp 2 (fun i ↦ (z i).im)) = uv.2 := by
    have hz : WithLp.toLp 2 (fun i ↦ (z i).im) = frame.symm uv.2 := by
      ext i
      simp [z]
    rw [hz, frame.apply_symm_apply]
  let Q := PrincipalBundlePullback f (orthogonalFrameProjection r V)
  let pQ : Q := ⟨(⟨b, g.inner b ξ⟩, p₀), rfl⟩
  let zA := associatedBundleMk GO Q (EuclideanSpace ℂ (Fin r)) pQ z
  have hebase : e (associatedBundleMk GO P (EuclideanSpace ℂ (Fin r)) p₀ z) =
      (⟨b, v⟩ : TotalSpace Unit CB) := by
    rw [he]
    change (⟨b, (complexificationReIm (V b)).symm
      (frame (WithLp.toLp 2 (fun i ↦ (z i).re)),
        frame (WithLp.toLp 2 (fun i ↦ (z i).im)))⟩ : TotalSpace Unit CB) = ⟨b, v⟩
    rw [hre, him]
    exact congrArg (fun w ↦ (⟨b, w⟩ : TotalSpace Unit CB))
      ((complexificationReIm (V b)).symm_apply_apply v)
  have hepair : eF zA = qM (⟨⟨b, ξ⟩, v⟩ : TotalSpace Unit CT) := by
    apply (pullbackTotalSpaceEmbedding_isClosedEmbedding CB f).injective
    rw [heF, hqMv]
    exact Prod.ext rfl hebase
  have hpole := hjPv pQ z
  dsimp only at hpole
  change jP (eF zA) = _ at hpole
  apply (congrArg jP hepair).symm.trans
  apply hpole.trans
  have hcoordinate := frameSphere_cotangentPole_eq_musical_tangentParametrization r V H g h
    hcompat p₀ ξ z
  apply hcoordinate.trans
  let target (u w : V b) : D :=
    ⟨⟨b, ξ⟩, (2 : ℝ) • u,
      (1 / 2 : ℝ) • (exists_frameSphere_verticalRieszComparison r V h).choose
        ⟨b, (2 : ℝ) • u⟩ w⟩
  have hframe : target (frame (WithLp.toLp 2 (fun i ↦ (z i).re)))
      (frame (WithLp.toLp 2 (fun i ↦ (z i).im))) = target uv.1 uv.2 :=
    congrArg₂ target hre him
  have hcor : c (eDouble (⟨⟨b, ξ⟩, v⟩ : TotalSpace Unit CT)) = target uv.1 uv.2 :=
    hc (eDouble (⟨⟨b, ξ⟩, v⟩ : TotalSpace Unit CT))
  exact congrArg (fun w : D ↦ d (F w : TZ)) (hframe.trans hcor.symm)

private theorem frameSpherePole_tangentChart_from_coordinates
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
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _))
    (positiveProvider : FrameSpherePositiveCoordinatesProperHomotopy r V h)
    (musicalProvider : FramePoleMusicalThomData r V g)
    (frameProvider : HasFrameSpherePoleThomOpenMap (n := n) (r := r) V H false) :
    FrameSpherePoleTangentChartComparison r V H g h := by
  delta FrameSpherePoleTangentChartComparison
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
  let a := frameSphereStereographic (EB := BModel) r V
  let TM := TangentBundle I B
  let TZ := TangentBundle J Z
  let X := CotangentTotalSpace (n := n) (M := B)
  let f := cotangentProjection (n := n) (M := B)
  let : T2Space TM := (framePoleBaseTangentTopology (n := n) (B := B)).1
  let : LocallyCompactSpace TM := (framePoleBaseTangentTopology (n := n) (B := B)).2
  let : T2Space TZ := (framePoleSphereTangentTopology (n := n) r V).1
  let : LocallyCompactSpace TZ := (framePoleSphereTangentTopology (n := n) r V).2
  let := d.toHomeomorph.t2Space
  let := d.toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  dsimp only
  intro hcompat
  -- The source scalar extension and its cotangent pullback are the original bundles.
  let CB := fun b : B ↦ ℂ ⊗[ℝ] V b
  let := complexificationTopology RModel V
  let := isFiniteRank_complexification RModel V
  let : IsContinuousRiemannianBundle RModel V :=
    frameSphere_continuousRiemannianBundle (n := n) (r := r) V
  let hB := complexificationHermitianMetric (R := RModel) (E := V)
  let p : ContMDiffMap I.tangent I TM B ∞ :=
    ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
  let WT := (p : TM → B) *ᵖ V
  let : FiberBundle (RModel × RModel) (WT ×ᵇ WT) := inferInstance
  let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
  let CX := (f : X → B) *ᵖ CB
  let := isFiniteRank_pullback (E := CB) f
  let := complexificationTopology RModel WT
  let := isFiniteRank_complexification RModel WT
  intro hT u
  let frameData := framePoleFrameWitnessData r V H frameProvider
  let musicalData := framePoleWitnessData musicalProvider
  let positiveData := framePoleWitnessData positiveProvider
  let jP := frameData.val.2.2
  have hjP := frameData.property.2.2.choose
  have hclass := frameData.property.2.2.choose_spec.2
  let qM := musicalData.val
  have hqM := musicalData.property.choose
  have hqMThom := musicalData.property.choose_spec.2
  let c := positiveData.val
  let HC := positiveData.property.2.choose
  have hHC := positiveData.property.2.choose_spec
  let F := (exists_frameSphere_tangentParametrization r V H).choose
  let eDouble := complexificationDoubleTotalHomeomorph RModel WT
  let D := TotalSpace (RModel × RModel) (WT ×ᵇ WT)
  let : T2Space D := eDouble.t2Space
  let : LocallyCompactSpace D := eDouble.symm.isOpenEmbedding.locallyCompactSpace
  let U : TopologicalSpace.Opens TZ :=
    ⟨TotalSpace.proj ⁻¹' a.source,
      a.open_source.preimage (FiberBundle.continuous_proj (BModel × RModel) (TangentSpace J))⟩
  let k : C(TotalSpace (RModel × RModel) (WT ×ᵇ WT), TZ) :=
    ⟨fun z ↦ (F z : TZ), continuous_subtype_val.comp F.toHomeomorph.continuous⟩
  have hk : IsOpenEmbedding k := U.isOpen.isOpenEmbedding_subtypeVal.comp
    F.toHomeomorph.isOpenEmbedding
  let jF : C(TotalSpace Unit CT, TZ) := k.comp ⟨eDouble, eDouble.continuous⟩
  have hjF : IsOpenEmbedding jF := hk.comp eDouble.isOpenEmbedding
  have hmaps := framePole_chartMapSquare r V H g h
    positiveProvider musicalProvider frameProvider hcompat
  -- Proper homotopy removes the same positive correction on the whole doubled bundle.
  have hcK := framePole_homeomorph_eq_id_of_properHomotopy c HC hHC
  have hpush := framePole_openPushforward_comp_of_homotopy qM hqM jP hjP
    eDouble c k hk d.toHomeomorph
    (funext hmaps) hcK
  change (compactSupportKZeroOpenPushforward jP hjP).comp
    (compactSupportKZeroOpenPushforward qM hqM) =
      (compactSupportKZeroHomeomorph d.toHomeomorph).comp
        (compactSupportKZeroOpenPushforward jF hjF) at hpush
  exact framePole_chartClass_of_compositions (compactSupportKZeroHomeomorph g.flatHomeomorph)
    hT.supportedThomHom (hB.pullback f).supportedThomHom
    (frameSpherePoleCotangentClass (n := n) (r := r) V H false)
    qM hqM jP hjP jF hjF d.toHomeomorph hclass (hqMThom hB hT) hpush u

private theorem frameSpherePole_tangentPushforward_of_comparisons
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
        (TangentSpace 𝓘(ℝ, BModel × RModel) : Z → Type _))
    (normalProvider : FrameSphereTangentThomComparison r V H)
    (chartProvider : FrameSpherePoleTangentChartComparison r V H g h) :
    FrameSpherePoleTangentPushforwardComparison r V H g h := by
  delta FrameSpherePoleTangentPushforwardComparison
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
  let := d.toHomeomorph.t2Space
  let := d.toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  let := isFiniteRank_complexifiedNormalPullback j hj.isImmersion
  dsimp only
  intro hcompat hH
  delta FrameSphereTangentThomComparison at normalProvider
  obtain ⟨K, T, hnormal⟩ := normalProvider hH
  let pr : ContMDiffMap I.tangent I TM B ∞ :=
    ⟨TotalSpace.proj, contMDiff_proj (TangentSpace I)⟩
  let WT := (pr : TM → B) *ᵖ V
  let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
  let := complexificationTopology RModel WT
  let := isFiniteRank_complexification RModel WT
  let : ParacompactSpace TM := (tangentBundle_topology BModel B).2.2
  let hT : ContinuousHermitianMetric CT := (nonempty_continuousHermitianMetric CT).some
  delta FrameSpherePoleTangentChartComparison at chartProvider
  have hchart := chartProvider hcompat hT
  refine ⟨K, T, ?_⟩
  intro hN u
  have hnormalu := DFunLike.congr_fun (hnormal hT hN) u
  exact (hchart u).trans (congrArg (compactSupportKZeroHomeomorph d.toHomeomorph) hnormalu.symm)

/-- The same south-pole twisted class is exactly the original tangent normal pushforward
transported by the compatible metric musical map. -/
theorem exists_frameSpherePole_tangentPushforward_comparison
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
    FrameSpherePoleTangentPushforwardComparison r V H g h :=
  frameSpherePole_tangentPushforward_of_comparisons r V H g h
    (exists_frameSphere_tangentThom_comparison (EB := BModel) r V H)
    (frameSpherePole_tangentChart_from_coordinates r V H g h
      (exists_frameSphere_positiveCoordinates_properHomotopy (EB := BModel) r V h)
      (exists_tangentComplexification_musical_thomMap RModel V g)
      (exists_frameSpherePole_thom_openMap (n := n) (r := r) V H false))

end AtiyahSinger
