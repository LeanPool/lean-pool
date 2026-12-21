/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedThomCoefficient
public import LeanPool.AtiyahSinger.Topology.OrthogonalFrameThomClass

/-!
# The original orthogonal frame Thom class with supported coefficients

Public module ID: M1980.

The specified frame complexification homeomorphism and its original
associated Bott class identify the actual supported Thom map over every
LCH pullback base. The coefficient may have noncompact base, but its
support is compact. The complete paired-map identity retains the actual
frame coordinates and the canonical complexification metric.

This supplies the normal coefficient comparison used in SG III.13.
The sphere open extension and its stereographic scaling remain separate.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Elementwise

private theorem quotient_maps_agree {P W B : Type*} {r : Setoid (P × W)}
    (left right : Quotient r → B) (h : ∀ p w, left ⟦(p, w)⟧ = right ⟦(p, w)⟧) :
    ∀ z, left z = right z :=
  fun z ↦ Quotient.inductionOn z fun x ↦ h x.1 x.2

attribute [local instance] t2Space_totalSpace locallyCompactSpace_totalSpace in
private theorem supportedThomHom_compact_unit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] (h : ContinuousHermitianMetric E) :
    let (x : X) : NormedAddCommGroup (E x) := (h.toCore x).toNormedAddCommGroup
    let (x : X) : InnerProductSpace ℂ (E x) := InnerProductSpace.ofCore (h.toCore x).toCore
    h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm
      (kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1))) =
        exteriorThomClass E h.continuous_pairing := by
  intro normE innerE
  let := normE
  let := innerE
  change supportedThomHom E h.continuous_pairing _ = _
  rw [supportedThomHom_compact, AddMonoidHom.comp_apply]
  let unitClass := kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)
  have hunit := (compactSupportKZeroCompactEquiv X).apply_symm_apply unitClass
  exact (congrArg (exteriorThomHom E h.continuous_pairing) hunit).trans
    (complexKZeroCompactSupportAction_one
      (⟨π Unit E, continuous_proj⟩ : C(TotalSpace Unit E, X)) _)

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

variable [CompactSpace B] [T2Space B]

/-- Compatible frame homeomorphisms intertwine the original and pulled-back representatives. -/
def HasCompatibleFrameHomeomorphs
    {FrameSource FrameTarget PullbackSource PullbackTarget Base Principal Fiber : Type*}
    [TopologicalSpace FrameSource] [TopologicalSpace FrameTarget]
    [TopologicalSpace PullbackSource] [TopologicalSpace PullbackTarget]
    (frameSource : Principal → Fiber → FrameSource)
    (frameTarget : Principal → Fiber → FrameTarget)
    (pullbackSource : PullbackSource → Base × FrameSource)
    (pullbackTarget : PullbackTarget → Base × FrameTarget)
    (finish : (PullbackSource ≃ₜ PullbackTarget) → Prop) : Prop :=
  ∃ e : FrameSource ≃ₜ FrameTarget,
    (∀ p z, e (frameSource p z) = frameTarget p z) ∧
    ∃ eF : PullbackSource ≃ₜ PullbackTarget,
      (∀ z, pullbackTarget (eF z) = ((pullbackSource z).1, e (pullbackSource z).2)) ∧
      finish eF

/-- The pulled-back frame quotient and complexified bundle have the same total-space type. -/
def OrthogonalFramePullbackHomeomorphType
    {X : Type*} [TopologicalSpace X] (f : C(X, B)) : Type _ :=
    letI := continuousSMul_orthogonalFrame r V I
    letI := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := complexificationTopology RModel V
    AssociatedBundle GO (PrincipalBundlePullback f (orthogonalFrameProjection r V)) W ≃ₜ
      TotalSpace Unit ((f : X → B) *ᵖ (fun b : B ↦ ℂ ⊗[ℝ] V b))

/-- The prescribed frame and pullback homeomorphisms with a condition on the second map. -/
def HasOrthogonalFrameHomeomorphs
    {X : Type*} [TopologicalSpace X] (f : C(X, B))
    (finish : OrthogonalFramePullbackHomeomorphType (n := n) (r := r) V f → Prop) : Prop :=
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := hP
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    letI := complexificationTopology RModel V
    let projection := orthogonalFrameProjection r V
    HasCompatibleFrameHomeomorphs
      (fun (p : P) (z : W) ↦ associatedBundleMk GO P W p z)
      (fun (p : P) (z : W) ↦ (⟨p.1, (complexificationReIm (V p.1)).symm
        (p.2 (WithLp.toLp 2 (fun i ↦ (z i).re)),
          p.2 (WithLp.toLp 2 (fun i ↦ (z i).im)))⟩ : TotalSpace Unit C))
      (associatedBundlePullbackProdMap (G := GO) (Y := W) (projection := projection) f)
      (pullbackTotalSpaceEmbedding (F := Unit) (E := C) f)
      finish

omit [IsManifold (𝓡 n) ∞ B] [CompactSpace B] [T2Space B] in
/-- A pointwise implication preserves both prescribed frame homeomorphisms. -/
theorem HasOrthogonalFrameHomeomorphs.mono
    {X : Type*} [TopologicalSpace X] (f : C(X, B))
    {before after : OrthogonalFramePullbackHomeomorphType (n := n) (r := r) V f → Prop}
    (transfer : ∀ eF, before eF → after eF)
    (h : HasOrthogonalFrameHomeomorphs (n := n) (r := r) V f before) :
    HasOrthogonalFrameHomeomorphs (n := n) (r := r) V f after := by
  obtain ⟨e, he, eF, heF, hfinish⟩ := h
  exact ⟨e, he, eF, heF, transfer eF hfinish⟩

/-- The original exterior Bott factor in the twisted product over a frame pullback. -/
def orthogonalFrameBottProduct
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (f : C(X, B)) :
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := hP
    let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
    letI := associatedBundle_t2Space (Y := W) hQ
    letI := associatedBundle_locallyCompactSpace (Y := W) hQ
    CompactSupportKZero X →
      CompactSupportKZero (AssociatedBundle GO (PrincipalBundlePullback f
        (orthogonalFrameProjection r V)) W) := by
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let := associatedBundle_t2Space (Y := W) hP
  let := associatedBundle_locallyCompactSpace (Y := W) hP
  let hQ := isPrincipalBundle_pullback (G := GO) (projection := orthogonalFrameProjection r V) f
  let := associatedBundle_t2Space (Y := W) hQ
  let := associatedBundle_locallyCompactSpace (Y := W) hQ
  exact fun a ↦ associatedSupportTwistedProduct (G := GO) (Y := W) f a
    (equivariantExteriorBottClass (orthogonalComplexification_unitary r))

/-- The pulled-back homeomorphism identifies the original exterior product with the Thom class. -/
def HasOrthogonalFrameSupportedThomCondition
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (f : C(X, B))
    (frameMap : OrthogonalFramePullbackHomeomorphType (n := n) (r := r) V f) : Prop :=
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    letI := hP
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    letI := complexificationTopology RModel V
    letI := ComplexBundle.isFiniteRank_complexification RModel V
    letI : IsContinuousRiemannianBundle RModel V := by
      obtain ⟨g, hg, hinner⟩ :=
        IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := RModel) (E := V)
      exact ⟨g, hg.continuous, hinner⟩
    let h := complexificationHermitianMetric (R := RModel) (E := V)
    letI (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
    letI (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
    let projection := orthogonalFrameProjection r V
    letI := associatedBundle_t2Space (Y := W) hP
    letI := associatedBundle_locallyCompactSpace (Y := W) hP
    letI := associatedBundle_t2Space (Y := W)
      (isPrincipalBundle_pullback (G := GO) (projection := projection) f)
    letI := associatedBundle_locallyCompactSpace (Y := W)
      (isPrincipalBundle_pullback (G := GO) (projection := projection) f)
    let eF : AssociatedBundle GO (PrincipalBundlePullback f projection) W ≃ₜ
        TotalSpace Unit ((f : X → B) *ᵖ C) := frameMap
    ∀ a : CompactSupportKZero X,
      orthogonalFrameBottProduct (n := n) (r := r) V f a =
        compactSupportKZeroPullback ⟨eF, eF.continuous⟩ eF.isProperMap
          ((h.pullback f).supportedThomHom a)

/-- Compatible frame homeomorphisms carrying the original Bott product to the Thom operator. -/
def HasOrthogonalFrameSupportedThomHomeomorph
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (f : C(X, B)) : Prop :=
  HasOrthogonalFrameHomeomorphs (n := n) (r := r) V f
    (HasOrthogonalFrameSupportedThomCondition V f)

include n r V in
omit [IsManifold (𝓡 n) ∞ B] in
/-- The original associated exterior Bott product is the pulled-back supported Thom operator. -/
theorem exists_orthogonalFrame_supportedThom_homeomorph
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (f : C(X, B)) :
    HasOrthogonalFrameSupportedThomHomeomorph (n := n) (r := r) V f := by
  delta HasOrthogonalFrameSupportedThomHomeomorph
  classical
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let := hP
  let C := fun b : B ↦ ℂ ⊗[ℝ] V b
  let := complexificationTopology RModel V
  let := ComplexBundle.isFiniteRank_complexification RModel V
  let : IsContinuousRiemannianBundle RModel V := by
    obtain ⟨g, hg, hinner⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := RModel) (E := V)
    exact ⟨g, hg.continuous, hinner⟩
  let h := complexificationHermitianMetric (R := RModel) (E := V)
  let (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
  let (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
  let Z := AssociatedBundle GO P W
  let projection := orthogonalFrameProjection r V
  let := associatedBundle_t2Space (Y := W) hP
  let := associatedBundle_locallyCompactSpace (Y := W) hP
  let := associatedBundle_t2Space (Y := W)
    (isPrincipalBundle_pullback (G := GO) (projection := projection) f)
  let := associatedBundle_locallyCompactSpace (Y := W)
    (isPrincipalBundle_pullback (G := GO) (projection := projection) f)
  have frame := exists_orthogonalFrame_thomClass_homeomorph (n := n) (r := r) V
  let e := frame.choose
  have he := frame.choose_spec.1
  have hclass := frame.choose_spec.2
  have heBase := quotient_maps_agree (fun z : Z ↦ (e z).proj)
    (associatedBundleProjection (F := W) hP)
    (fun p w ↦ congrArg (fun z : TotalSpace Unit C ↦ z.proj) (he p w))
  -- The compact-base unit evaluates the same supported operator to its original exterior class.
  have hunit := supportedThomHom_compact_unit h
  let pull := compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap
  have hv := hclass.trans (congrArg pull hunit.symm)
  -- Apply the full paired-map result to this exact frame homeomorphism and exterior class.
  obtain ⟨eF, heF, hproduct⟩ := exists_associatedSupportTwistedProduct_thomHomeomorph h e heBase
    (equivariantExteriorBottClass (orthogonalComplexification_unitary r)) hv f
  exact ⟨e, he, eF, heF, hproduct⟩

end AtiyahSinger
