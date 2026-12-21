/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalResidualL2Bound
public import LeanPool.AtiyahSinger.Analysis.PairedSmoothingApproximation

/-!
# Paired smoothing of the associated vertical residual

Public module ID: M0190.

Supplied L²-bounded sphere residuals and their supported associated lifts give
a bounded extension in the fixed native metric L² spaces. A single smoothing
operator simultaneously approximates this extension and its Hilbert adjoint
after the prescribed order-one Sobolev inclusions. Both errors use the same
residual extension and the same smoothing operator.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
  [T2Space B]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- A bounded native realization of the residual admits a simultaneous smoothing of its adjoint. -/
def HasNativeResidualPairedSmoothing {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source) (B : SmoothComplexBundleAtlas (n := m) Target)
    (l : ContinuousHermitianMetric Source) (l' : ContinuousHermitianMetric Target)
    (residual : A.smoothSections →ₗ[ℂ] B.smoothSections) : Prop :=
  ∀ (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η],
  letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  ∀ (e : Iso Source N.Fiber)
    (he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N.Fiber)
      e.toHom.linearMap)
    (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) A
      e.symm.toHom.linearMap)
    (e' : Iso Target N'.Fiber)
    (he' : IsSmoothAtlasBundleMap B (nativeSmoothComplexBundleAtlas N'.Fiber)
      e'.toHom.linearMap)
    (hi' : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N'.Fiber) B
      e'.symm.toHom.linearMap),
    (∀ (z : M) (v w : Source z),
      kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
        (l.toCore z).inner v w) →
    (∀ (z : M) (v w : Target z),
      kGlobal'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) =
        (l'.toCore z).inner v w) →
    let sectionEquiv :=
      (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
        (nativeSmoothSectionLinearEquiv N.Fiber)
    let sectionEquiv' :=
      (atlasSmoothSectionEquiv B (nativeSmoothComplexBundleAtlas N'.Fiber)
        e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
    let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
    let inclusion' := (kGlobal'.smoothToL2 η).comp sectionEquiv'.toLinearMap
    ∃ R : kGlobal.L2SectionSpace η →L[ℂ] kGlobal'.L2SectionSpace η,
      (∀ w : A.smoothSections, R (inclusion w) = inclusion' (residual w)) ∧
      ∀ (Li : SmoothBundlePresentation (n := m) (r := N.rank) N.Fiber)
        (Lo : SmoothBundlePresentation (n := m) (r := N'.rank) N'.Fiber)
        (ε : ℝ), 0 < ε →
        HasPairedSmoothingApproximation (μ := η) kGlobal kGlobal' Li Lo R ε

private theorem hasNativeResidualPairedSmoothing_of_l2Estimate
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source) (B : SmoothComplexBundleAtlas (n := m) Target)
    (l : ContinuousHermitianMetric Source) (l' : ContinuousHermitianMetric Target)
    (residual : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (hbound : HasNativeAtlasL2Estimate A B l l' (fun inclusion inclusion' ↦
      ∃ C : ℝ, ∀ w, ‖inclusion' (residual w)‖ ≤ C * ‖inclusion w‖)) :
    HasNativeResidualPairedSmoothing A B l l' residual := by
  delta HasNativeResidualPairedSmoothing
  intro N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair' sectionEquiv sectionEquiv' inclusion inclusion'
  obtain ⟨C, hCbound⟩ := hbound N N' kGlobal kGlobal' η e he hi e' he' hi' hpair hpair'
  have hdense : DenseRange inclusion := by
    change Dense (Set.range (kGlobal.smoothToL2 η ∘ sectionEquiv))
    rw [sectionEquiv.surjective.range_comp]
    exact kGlobal.denseRange_smoothToL2 η
  let f := inclusion'.comp residual
  let R : kGlobal.L2SectionSpace η →L[ℂ] kGlobal'.L2SectionSpace η :=
    f.extendOfNorm inclusion
  have hR (w : A.smoothSections) : R (inclusion w) = inclusion' (residual w) :=
    f.extendOfNorm_eq hdense ⟨C, hCbound⟩ w
  refine ⟨R, hR, ?_⟩
  intro Li Lo ε hε
  let smoothCore : Submodule ℂ (kGlobal.SmoothL2Section η) := ⊤
  have hD : DenseRange (fun u : smoothCore ↦ kGlobal.smoothToL2 η u.val) := by
    have hrange : Set.range (fun u : smoothCore ↦ kGlobal.smoothToL2 η u.val) =
        Set.range (kGlobal.smoothToL2 η) := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u.val, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨⟨u, Submodule.mem_top⟩, rfl⟩
    change Dense (Set.range _)
    rw [hrange]
    exact kGlobal.denseRange_smoothToL2 η
  have hcore (u : smoothCore) : ∃ v : smoothSections (n := m) (r := N'.rank) N'.Fiber,
      R (kGlobal.smoothToL2 η u.val) = kGlobal'.smoothToL2 η v := by
    refine ⟨sectionEquiv' (residual (sectionEquiv.symm u.val)), ?_⟩
    have h := hR (sectionEquiv.symm u.val)
    change R (kGlobal.smoothToL2 η (sectionEquiv (sectionEquiv.symm u.val))) = _ at h
    exact (congrArg (fun v ↦ R (kGlobal.smoothToL2 η v))
      (sectionEquiv.apply_symm_apply u.val)).symm.trans h
  exact exists_paired_smoothing_approximation_of_smooth_core
    kGlobal kGlobal' Li Lo smoothCore hD R hcore ε hε

/-- The literal finite residual has a native realization and a paired smoothing. -/
def HasAssociatedSphereTensorVerticalResidualPairedSmoothing
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  let hA := σ.isSmoothAtlas_native IG hσ
  let hA' := σ'.isSmoothAtlas_native IG hσ'
  refine ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
    (Npiece : Fin J.size → ℕ)
    (Ppiece : ∀ j : Fin J.size, Fin (Npiece j) → AtlasPseudodifferentialPiece A A' 1)
    (R₀ : ∀ _j : Fin J.size, L.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
      L'.toAtlasBundlePresentation.SobolevSpace 0),
    (∀ j u, R₀ j (L.toAtlasBundlePresentation.smoothToSobolev 0 u) =
      L'.toAtlasBundlePresentation.smoothToSobolev 0
        ((Q.toLinearMap - ∑ i, (Ppiece j i).toLinearMap) u)) → ?_
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  exact ∀ W : Fin J.size → AT.smoothSections →ₗ[ℂ] AT'.smoothSections,
    (∀ j (w : AT.smoothSections) z,
      πS z ∉ tsupport (J.cutoff j) → (W j w).val z = 0) →
    (∀ j (w : AT.smoothSections) x, x ∈ (J.chart j).source →
      x ∈ (S.trivialization (b j)).baseSet → x ∈ (J.frame j).baseSet → ∀ y : Y,
        let q := (S.trivialization (b j)).toOpenPartialHomeomorph.symm (x, 1)
        (W j w).val (associatedBundleMk G P Y q y) =
          (J.cutoff j x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
            ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
              (Q.toLinearMap - ∑ i, (Ppiece j i).toLinearMap)
              (associatedSphereTensorFiberRestriction (a := a) S E A σ hA q w)).val y)) →
    ∀ (_G₀ : AtlasBundlePresentation AT) (_G₀' : AtlasBundlePresentation AT')
      (l : ContinuousHermitianMetric T) (_hl : AT.IsSmoothHermitianMetric l)
      (l' : ContinuousHermitianMetric T') (_hl' : AT'.IsSmoothHermitianMetric l'),
      HasNativeResidualPairedSmoothing AT AT' l l' (∑ j, W j)

include k k' in
/-- The same actual vertical residual admits a simultaneous whole-space smoothing approximation. -/
theorem exists_associatedSphereTensorVerticalResidual_paired_smoothing
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedSphereTensorVerticalResidualPairedSmoothing S E F F' σ σ' hσ hσ' L L' J b := by
  delta HasAssociatedSphereTensorVerticalResidualPairedSmoothing
  classical
  have hbound := exists_associatedSphereTensorVerticalResidual_global_l2_bound (a := a)
    S E F F' σ σ' hσ hσ' k k' ν L L' J b hJ
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q Npiece Ppiece R₀ hR₀
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' W hWzero hreturn G₀ G₀' l hl l' hl'
  apply hasNativeResidualPairedSmoothing_of_l2Estimate
  delta HasNativeAtlasL2Estimate
  intro N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair' sectionEquiv sectionEquiv' inclusion inclusion'
  have hactual := hbound Q Npiece Ppiece R₀ hR₀ W hWzero hreturn
    G₀ G₀' l hl l' hl' N N' kGlobal kGlobal' η e he hi e' he' hi' hpair hpair'
  refine ⟨∑ j, hactual.choose j, fun w ↦ ?_⟩
  have hsum := congrArg (fun v ↦ ‖inclusion' v‖) (LinearMap.sum_apply Finset.univ W w)
  exact hsum.trans_le (hactual.choose_spec.2.2 w)

end AtiyahSinger
