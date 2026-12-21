/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SphereCotangentPoleClass
public import LeanPool.AtiyahSinger.Topology.AssociatedSphereCotangentKZero
public import LeanPool.AtiyahSinger.Topology.AssociatedTwistedProductOpen
public import LeanPool.AtiyahSinger.Topology.OrthogonalFrameThomCoefficient

/-!
# The actual associated pole class as an open image of the normal Thom class

Public module ID: M0642.

The original frame complexification and its supported coefficient comparison,
followed by equivariant pole extension, give an explicit open map from the
pulled complexified bundle into the actual cotangent space of its frame sphere.
The specified horizontal lift, original quotient representatives and normalized
inverse-dual pole chart all remain visible in the formula.

This is the geometric class comparison preceding SG III.13 Property 2. The
remaining comparison with a normalized tangent tube is separate: the theorem
does not identify an arbitrary horizontal lift with the south section derivative.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Elementwise

private theorem homeomorph_openPushforward_pullback
    {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [LocallyCompactSpace A] [T2Space A]
    [LocallyCompactSpace C] [T2Space C] [LocallyCompactSpace D] [T2Space D]
    (e : A ≃ₜ B) (f : C(A, C)) (hf : Topology.IsOpenEmbedding f) (g : C ≃ₜ D)
    (b : CompactSupportKZero B) :
    compactSupportKZeroHomeomorph g
        (compactSupportKZeroOpenPushforward f hf
          (compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap b)) =
      compactSupportKZeroOpenPushforward (g ∘ f ∘ e.symm)
        (g.isOpenEmbedding.comp (hf.comp e.symm.isOpenEmbedding)) b := by
  change compactSupportKZeroHomeomorph g
    (compactSupportKZeroOpenPushforward f hf (compactSupportKZeroHomeomorph e.symm b)) = _
  rw [← compactSupportKZeroOpenPushforward_homeomorph g,
    ← compactSupportKZeroOpenPushforward_homeomorph e.symm,
    ← AddMonoidHom.comp_apply, ← compactSupportKZeroOpenPushforward_comp,
    ← AddMonoidHom.comp_apply, ← compactSupportKZeroOpenPushforward_comp]
  rfl

/-- The frame bundle's smooth Riemannian metric is continuous in the same bundle model. -/
theorem frameSphere_continuousRiemannianBundle {n r : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin r)) V]
 : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin r)) V := by
  obtain ⟨g, hg, hinner⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (n := ∞) (F := EuclideanSpace ℝ (Fin r)) (E := V)
  exact ⟨g, hg.continuous, hinner⟩

variable {n r : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V
    𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin r)) V]

local notation "RModel" => EuclideanSpace ℝ (Fin r)
local notation "W" => EuclideanSpace ℂ (Fin r)
local notation "GO" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))


attribute [local instance] orthogonalFrameTopology exteriorAlgebraNormedAddCommGroup
  exteriorAlgebraNormedSpace exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology isFiniteRank_associatedEquivariant isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace
  t2Space_cotangent locallyCompactSpace_cotangent continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent compactSpace_orthogonalGroup

variable [CompactSpace B] [T2Space B]

/-- An open extension of the prescribed Thom class through the specified representative map. -/
def HasFrameSpherePoleOpenExtension {Base Source Target Principal Fiber : Type*}
    [TopologicalSpace Base] [TopologicalSpace Source] [TopologicalSpace Target]
    [T2Space Target]
    (sourceMap : Principal → Fiber → Source) (targetMap : Principal → Fiber → Target)
    (thomClass : CompactSupportKZero Base → CompactSupportKZero Source)
    (poleClass : CompactSupportKZero Base → CompactSupportKZero Target) : Prop :=
  ∃ (j : C(Source, Target)) (hj : Topology.IsOpenEmbedding j),
    (∀ p z, j (sourceMap p z) = targetMap p z) ∧
    ∀ a, poleClass a = compactSupportKZeroOpenPushforward j hj (thomClass a)

/-- The specified pole chart extended over the original pulled-back frame bundle. -/
def frameSpherePoleAssociatedOpenMap
    {X : Type*} [TopologicalSpace X] (f : C(X, B)) (atInfinity : Bool) :
    letI := continuousSMul_orthogonalFrame r V I
    letI := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let Q := PrincipalBundlePullback f (orthogonalFrameProjection r V)
    C(AssociatedBundle GO Q W, AssociatedBundle GO Q
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r))) := by
  let := continuousSMul_orthogonalFrame r V I
  let := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  exact associatedBundleMap (orthogonalSphereCotangentChart r atInfinity)
    (orthogonalSphereCotangentChart_equivariant r atInfinity)

omit [IsManifold (𝓡 n) ∞ B] [CompactSpace B] [T2Space B] in
/-- The pulled-back pole chart is an open embedding. -/
theorem frameSpherePoleAssociatedOpenMap_isOpenEmbedding
    {X : Type*} [TopologicalSpace X] (f : C(X, B)) (atInfinity : Bool) :
    Topology.IsOpenEmbedding
      (frameSpherePoleAssociatedOpenMap (n := n) (r := r) V f atInfinity) := by
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
  exact isOpenEmbedding_associatedBundleMap (orthogonalSphereCotangentChart r atInfinity)
    (orthogonalSphereCotangentChart_equivariant r atInfinity)
    (orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity)

/-- The original musical pole factor in the twisted product over a frame pullback. -/
def frameSpherePoleAssociatedMusicalProduct
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (f : C(X, B)) (atInfinity : Bool) :
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := hP
    let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
    let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
    letI := associatedBundle_t2Space (Y := Y) hQ
    letI := associatedBundle_locallyCompactSpace (Y := Y) hQ
    CompactSupportKZero X → CompactSupportKZero (AssociatedBundle GO
      (PrincipalBundlePullback f (orthogonalFrameProjection r V)) Y) := by
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
  let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
  let := associatedBundle_t2Space (Y := Y) hQ
  let := associatedBundle_locallyCompactSpace (Y := Y) hQ
  exact fun a ↦ associatedSupportTwistedProduct (G := GO) (Y := Y) f a
    (orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r atInfinity 1))

/-- Open extension of the same exterior Bott factor in the original frame pullback. -/
def frameSpherePoleAssociatedOpenProduct
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (f : C(X, B)) (atInfinity : Bool) :
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := hP
    let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
    let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
    letI := associatedBundle_t2Space (Y := Y) hQ
    letI := associatedBundle_locallyCompactSpace (Y := Y) hQ
    CompactSupportKZero X → CompactSupportKZero (AssociatedBundle GO
      (PrincipalBundlePullback f (orthogonalFrameProjection r V)) Y) := by
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
  let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
  let := associatedBundle_t2Space (Y := Y) hQ
  let := associatedBundle_locallyCompactSpace (Y := Y) hQ
  let := associatedBundle_t2Space (Y := W) hQ
  let := associatedBundle_locallyCompactSpace (Y := W) hQ
  exact (compactSupportKZeroOpenPushforward
    (frameSpherePoleAssociatedOpenMap (n := n) (r := r) V f atInfinity)
    (frameSpherePoleAssociatedOpenMap_isOpenEmbedding (n := n) (r := r) V f atInfinity)) ∘
    (orthogonalFrameBottProduct (n := n) (r := r) V f)

omit [IsManifold (𝓡 n) ∞ B] in
private theorem frameSpherePoleAssociatedMusicalProduct_eq
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (f : C(X, B)) (atInfinity : Bool) :
    frameSpherePoleAssociatedMusicalProduct (n := n) (r := r) V f atInfinity =
      frameSpherePoleAssociatedOpenProduct (n := n) (r := r) V f atInfinity := by
  funext a
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
  let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
  let := associatedBundle_t2Space (Y := Y) hQ
  let := associatedBundle_locallyCompactSpace (Y := Y) hQ
  let := associatedBundle_t2Space (Y := W) hQ
  let := associatedBundle_locallyCompactSpace (Y := W) hQ
  let := associatedBundle_t2Space (Y := W) hP
  let := associatedBundle_locallyCompactSpace (Y := W) hP
  let := associatedBundle_t2Space (Y := Y) hP
  let := associatedBundle_locallyCompactSpace (Y := Y) hP
  let pole := orthogonalSphereCotangentChart r atInfinity
  let epole := orthogonalSphereCotangentChart_equivariant r atInfinity
  let hpole := orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity
  let b := equivariantExteriorBottClass (orthogonalComplexification_unitary r)
  have hMusical := orthogonalSphereMusicalKMap_polePushforward r atInfinity
  have hOpen := associatedSupportTwistedProduct_openPushforward
    (G := GO) (projection := orthogonalFrameProjection r V) f pole epole hpole a b
  exact (congrArg (fun v : EquivariantSupportTripleKZero GO Y ↦
    associatedSupportTwistedProduct (G := GO) (Y := Y) f a v) hMusical).trans hOpen

/-- The prescribed frame-sphere pole class in the supplied horizontal cotangent model. -/
def frameSpherePoleCotangentClass
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool) :
    letI := continuousSMul_orthogonalFrame r V I
    let S := smoothOrthogonalFrameAtlas r V I
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)) →
      CompactSupportKZero (TotalSpace (((EuclideanSpace ℝ (Fin n)) × RModel) →L[ℝ] ℝ)
        (fun z : AssociatedBundle GO P (OrthogonalSphere r) ↦
          TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)) × RModel) z →L[ℝ] ℝ)) := by
  let := continuousSMul_orthogonalFrame r V I
  let S := smoothOrthogonalFrameAtlas r V I
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let f := cotangentProjection (n := n) (M := B)
  let eCot := associatedSphereCotangentHomeomorph S H
  exact fun a ↦ compactSupportKZeroHomeomorph eCot
    (frameSpherePoleAssociatedMusicalProduct (n := n) (r := r) V f atInfinity a)

-- The source has nested original principal pullback and complexification instances.
-- Retain the three native associated, complexified pullback and cotangent bundle realizations.
-- The source, associated open map and target use the same actual quotient witnesses.
/-- The original class extends through the specified associated open map and cotangent model. -/
def HasFrameSpherePoleClassOpenExtension {Base Intermediate IntermediateTarget Target : Type*}
    [TopologicalSpace Base] [TopologicalSpace Intermediate] [TopologicalSpace IntermediateTarget]
    [TopologicalSpace Target] [T2Space IntermediateTarget]
    (jA : C(Intermediate, IntermediateTarget)) (hjA : Topology.IsOpenEmbedding jA)
    (eCot : IntermediateTarget ≃ₜ Target)
    (sourceClass : CompactSupportKZero Base → CompactSupportKZero Intermediate)
    (poleClass : CompactSupportKZero Base → CompactSupportKZero Target) : Prop :=
  ∀ a, poleClass a = compactSupportKZeroHomeomorph eCot
    (compactSupportKZeroOpenPushforward jA hjA (sourceClass a))

private theorem HasFrameSpherePoleOpenExtension.of_homeomorphs
    {Base Source Intermediate IntermediateTarget Target Principal Fiber : Type*}
    [TopologicalSpace Base] [TopologicalSpace Source] [TopologicalSpace Intermediate]
    [TopologicalSpace IntermediateTarget] [TopologicalSpace Target]
    [T2Space Intermediate] [LocallyCompactSpace Intermediate]
    [T2Space IntermediateTarget] [LocallyCompactSpace IntermediateTarget]
    [T2Space Target] [LocallyCompactSpace Target]
    (eF : Intermediate ≃ₜ Source) (jA : C(Intermediate, IntermediateTarget))
    (hjA : Topology.IsOpenEmbedding jA) (eCot : IntermediateTarget ≃ₜ Target)
    (sourceMap : Principal → Fiber → Intermediate) (targetMap : Principal → Fiber → Target)
    (thomClass : CompactSupportKZero Base → CompactSupportKZero Source)
    (poleClass : CompactSupportKZero Base → CompactSupportKZero Target)
    (hmaps : ∀ p z, eCot (jA (sourceMap p z)) = targetMap p z)
    (sourceClass : CompactSupportKZero Base → CompactSupportKZero Intermediate)
    (hclass : HasFrameSpherePoleClassOpenExtension jA hjA eCot sourceClass poleClass)
    (hThom : ∀ a, sourceClass a =
      compactSupportKZeroPullback ⟨eF, eF.continuous⟩ eF.isProperMap (thomClass a)) :
    HasFrameSpherePoleOpenExtension (fun p z ↦ eF (sourceMap p z)) targetMap
      thomClass poleClass := by
  refine ⟨⟨eCot ∘ jA ∘ eF.symm, eCot.continuous.comp (jA.continuous.comp eF.symm.continuous)⟩,
    eCot.isOpenEmbedding.comp (hjA.comp eF.symm.isOpenEmbedding), ?_, ?_⟩
  · intro p z
    change eCot (jA (eF.symm (eF (sourceMap p z)))) = _
    rw [eF.symm_apply_apply]
    exact hmaps p z
  · intro a
    exact (hclass a).trans ((congrArg (fun b ↦ compactSupportKZeroHomeomorph eCot
      (compactSupportKZeroOpenPushforward jA hjA b)) (hThom a)).trans
      (homeomorph_openPushforward_pullback eF jA hjA eCot (thomClass a)))

/-- The pointwise frame-pole Thom extension for the specified pulled-back homeomorphism. -/
def HasFrameSpherePoleThomOpenExtension
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool)
    (frameMap : OrthogonalFramePullbackHomeomorphType (n := n) (r := r) V
      (cotangentProjection (n := n) (M := B))) : Prop :=
    letI := continuousSMul_orthogonalFrame r V I
    let S := smoothOrthogonalFrameAtlas r V I
    let hP := S.toIsPrincipalBundle
    letI := hP
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    letI := complexificationTopology RModel V
    letI := ComplexBundle.isFiniteRank_complexification RModel V
    letI := frameSphere_continuousRiemannianBundle (n := n) (r := r) V
    let h := complexificationHermitianMetric (R := RModel) (E := V)
    letI (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
    letI (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
    let f := cotangentProjection (n := n) (M := B)
    let projection := orthogonalFrameProjection r V
    let Q := PrincipalBundlePullback f projection
    let Y := CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
    letI := associatedBundle_t2Space (Y := W) hP
    letI := associatedBundle_locallyCompactSpace (Y := W) hP
    let hQ := isPrincipalBundle_pullback (G := GO) (projection := projection) f
    letI := associatedBundle_t2Space (Y := W) hQ
    letI := associatedBundle_locallyCompactSpace (Y := W) hQ
    letI := associatedBundle_t2Space (Y := Y) hQ
    letI := associatedBundle_locallyCompactSpace (Y := Y) hQ
    let eCot := associatedSphereCotangentHomeomorph S H
    letI := eCot.t2Space
    letI := eCot.symm.isOpenEmbedding.locallyCompactSpace
    let eF : AssociatedBundle GO Q W ≃ₜ TotalSpace Unit ((f : CotangentTotalSpace
      (n := n) (M := B) → B) *ᵖ C) := frameMap
    HasFrameSpherePoleOpenExtension
        (fun (p : Q) (z : W) ↦ eF (associatedBundleMk GO Q W p z))
        (fun (p : Q) (z : W) ↦ eCot (associatedBundleMk GO Q Y p
          (orthogonalSphereCotangentChart r atInfinity z)))
        (fun a ↦ (h.pullback f).supportedThomHom a)
        (frameSpherePoleCotangentClass V H atInfinity)

/-- The specified frame and pulled-back complexification maps with the pole Thom extension. -/
def HasFrameSpherePoleThomOpenMap
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool) : Prop :=
  HasOrthogonalFrameHomeomorphs (n := n) (r := r) V (cotangentProjection (n := n) (M := B))
    (HasFrameSpherePoleThomOpenExtension V H atInfinity)

/-- Open extension of the prescribed Bott product in the supplied horizontal cotangent model. -/
def frameSpherePoleExtensionClass
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool) :
    letI := continuousSMul_orthogonalFrame r V I
    let S := smoothOrthogonalFrameAtlas r V I
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)) →
      CompactSupportKZero (TotalSpace (((EuclideanSpace ℝ (Fin n)) × RModel) →L[ℝ] ℝ)
        (fun z : AssociatedBundle GO P (OrthogonalSphere r) ↦
          TangentSpace 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)) × RModel) z →L[ℝ] ℝ)) := by
  let := continuousSMul_orthogonalFrame r V I
  let S := smoothOrthogonalFrameAtlas r V I
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let f := cotangentProjection (n := n) (M := B)
  let eCot := associatedSphereCotangentHomeomorph S H
  exact fun a ↦ compactSupportKZeroHomeomorph eCot
    (frameSpherePoleAssociatedOpenProduct (n := n) (r := r) V f atInfinity a)

private theorem frameSpherePoleCotangentClass_openPushforward
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool) :
    frameSpherePoleCotangentClass V H atInfinity =
      frameSpherePoleExtensionClass V H atInfinity := by
  let := continuousSMul_orthogonalFrame r V I
  let S := smoothOrthogonalFrameAtlas r V I
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let f := cotangentProjection (n := n) (M := B)
  let eCot := associatedSphereCotangentHomeomorph S H
  exact congrArg (fun F a ↦ compactSupportKZeroHomeomorph eCot (F a))
    (frameSpherePoleAssociatedMusicalProduct_eq (n := n) (r := r) V f atInfinity)

private theorem frameSpherePole_openExtension_of_thom
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool)
    (frameMap : OrthogonalFramePullbackHomeomorphType (n := n) (r := r) V
      (cotangentProjection (n := n) (M := B)))
    (hThom : HasOrthogonalFrameSupportedThomCondition V (cotangentProjection (n := n) (M := B))
      frameMap) :
    HasFrameSpherePoleThomOpenExtension V H atInfinity frameMap := by
  delta HasFrameSpherePoleThomOpenExtension
  classical
  intro S hP C h f projection Q Y hQ eCot eF
  let := continuousSMul_orthogonalFrame r V I
  let := hP
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := complexificationTopology RModel V
  let := ComplexBundle.isFiniteRank_complexification RModel V
  let := associatedBundle_t2Space (Y := W) hP
  let := associatedBundle_locallyCompactSpace (Y := W) hP
  let := associatedBundle_t2Space (Y := Y) hP
  let := associatedBundle_locallyCompactSpace (Y := Y) hP
  let := associatedBundle_t2Space (Y := W) hQ
  let := associatedBundle_locallyCompactSpace (Y := W) hQ
  let := associatedBundle_t2Space (Y := Y) hQ
  let := associatedBundle_locallyCompactSpace (Y := Y) hQ
  let := eCot.t2Space
  let := eCot.symm.isOpenEmbedding.locallyCompactSpace
  delta HasOrthogonalFrameSupportedThomCondition at hThom
  let jA := frameSpherePoleAssociatedOpenMap (n := n) (r := r) V f atInfinity
  have hjA := frameSpherePoleAssociatedOpenMap_isOpenEmbedding (n := n) (r := r) V f atInfinity
  exact HasFrameSpherePoleOpenExtension.of_homeomorphs eF jA hjA eCot _ _ _ _
    (fun p z ↦ rfl)
    (orthogonalFrameBottProduct (n := n) (r := r) V f)
    (fun a ↦ congrFun (frameSpherePoleCotangentClass_openPushforward V H atInfinity) a) hThom

private theorem frameSpherePole_thom_openMap_of_frame
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool)
    (hFrame : HasOrthogonalFrameSupportedThomHomeomorph (n := n) (r := r) V
      (cotangentProjection (n := n) (M := B))) :
    HasFrameSpherePoleThomOpenMap V H atInfinity :=
  HasOrthogonalFrameHomeomorphs.mono V (cotangentProjection (n := n) (M := B))
    (frameSpherePole_openExtension_of_thom V H atInfinity) hFrame

/-- The original sphere pole class is the actual supported Thom class extended by the
specified frame, inverse-dual pole chart and supplied horizontal lift. -/
theorem exists_frameSpherePole_thom_openMap
    (H : letI := continuousSMul_orthogonalFrame r V I
      let S := smoothOrthogonalFrameAtlas r V I
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (atInfinity : Bool) :
    HasFrameSpherePoleThomOpenMap V H atInfinity :=
  frameSpherePole_thom_openMap_of_frame V H atInfinity
    (exists_orthogonalFrame_supportedThom_homeomorph (n := n) (r := r) V
      (cotangentProjection (n := n) (M := B)))

end AtiyahSinger
