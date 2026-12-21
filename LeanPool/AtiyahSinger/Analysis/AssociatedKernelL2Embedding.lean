/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelEvaluationMetric
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductDensity
public import LeanPool.AtiyahSinger.Geometry.AtlasNativeMetric
public import LeanPool.AtiyahSinger.Geometry.AtlasSectionEquiv
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The original associated kernel evaluation on metric L² completions

Public module ID: M0100.

Whole-fiber integration identifies the original coefficient Gram pairing
with the upstairs tensor pairing. The specified native isomorphisms retain
that identity on smooth sections. Its completion is a linear isometric
embedding between the same metric L² spaces, with the original evaluation
formula on every smooth input.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- The smooth-section equivalence induced by the specified native bundle comparison. -/
def SmoothAtlasNativeComparison.sectionEquiv
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {Source : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [TopologicalSpace (TotalSpace Unit Source)] (A : SmoothComplexBundleAtlas (n := m) Source)
    (N : SmoothFiniteComplexBundle (n := m) M) (comparison : SmoothAtlasNativeComparison A N) :
    A.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := N.rank) N.Fiber :=
  letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let native := nativeSmoothComplexBundleAtlas (n := m) (r := N.rank) N.Fiber
  (atlasSmoothSectionEquiv A native comparison.iso comparison.smooth_to_native
    comparison.smooth_from_native).trans (nativeSmoothSectionLinearEquiv N.Fiber)

private theorem completion_isometry_of_pairing {A B SourceSpace TargetSpace : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup SourceSpace] [InnerProductSpace ℂ SourceSpace]
    [NormedAddCommGroup TargetSpace] [InnerProductSpace ℂ TargetSpace]
    (source : A ≃ₗ[ℂ] SourceSpace) (target : B ≃ₗ[ℂ] TargetSpace) (operator : A →ₗ[ℂ] B)
    (h : ∀ u v, inner ℂ (target (operator u)) (target (operator v)) =
      inner ℂ (source u) (source v)) :
    ∃ e : UniformSpace.Completion SourceSpace →ₗᵢ[ℂ] UniformSpace.Completion TargetSpace,
      ∀ u, e (source u) = (target (operator u) : UniformSpace.Completion TargetSpace) := by
  let map := target.toLinearMap.comp (operator.comp source.symm.toLinearMap)
  have hinner (u v : SourceSpace) : inner ℂ (map u) (map v) = inner ℂ u v :=
    (h (source.symm u) (source.symm v)).trans
      (congrArg₂ (inner ℂ) (source.apply_symm_apply u) (source.apply_symm_apply v))
  let e := map.isometryOfInner hinner
  refine ⟨e.completion, ?_⟩
  intro u
  have heval : e (source u) = target (operator u) :=
    congrArg (fun x ↦ target (operator x)) (source.symm_apply_apply u)
  exact (e.completion_apply_coe (source u)).trans
    (congrArg (fun v : TargetSpace ↦ (v : UniformSpace.Completion TargetSpace)) heval)

/-- Native isometric realization of the given evaluation between two atlas spaces. -/
def HasNativeGreenEvaluation {n m : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {S : Base → Type*} {T : Total → Type*}
    [∀ b, AddCommGroup (S b)] [∀ b, Module ℂ (S b)] [TopologicalSpace (TotalSpace Unit S)]
    [∀ z, AddCommGroup (T z)] [∀ z, Module ℂ (T z)] [TopologicalSpace (TotalSpace Unit T)]
    (AC : SmoothComplexBundleAtlas (n := n) S) (AT : SmoothComplexBundleAtlas (n := m) T)
    (c : ContinuousHermitianMetric S) (l : ContinuousHermitianMetric T)
    (Φ : AC.smoothSections →ₗ[ℂ] AT.smoothSections) : Prop :=
  ∀ (NC : SmoothFiniteComplexBundle (n := n) Base) (NT : SmoothFiniteComplexBundle (n := m) Total)
    (kC : SmoothHermitianMetric (n := n) (r := NC.rank) NC.Fiber)
    (kT : SmoothHermitianMetric (n := m) (r := NT.rank) NT.Fiber),
    letI := modelTopology (EuclideanSpace ℂ (Fin NC.rank)) NC.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin NT.rank)) NT.Fiber
    ∀ (eC : Iso S NC.Fiber) (eT : Iso T NT.Fiber)
      (heC : IsSmoothAtlasBundleMap AC (nativeSmoothComplexBundleAtlas NC.Fiber) eC.toHom.linearMap)
      (hiC : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas NC.Fiber) AC
        eC.symm.toHom.linearMap)
      (heT : IsSmoothAtlasBundleMap AT (nativeSmoothComplexBundleAtlas NT.Fiber) eT.toHom.linearMap)
      (hiT : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas NT.Fiber) AT
        eT.symm.toHom.linearMap),
      (∀ b u v, kC.pairing b (eC.linearEquiv b u) (eC.linearEquiv b v) = (c.toCore b).inner u v) →
      (∀ z u v, kT.pairing z (eT.linearEquiv z u) (eT.linearEquiv z v) = (l.toCore z).inner u v) →
      let SC := (atlasSmoothSectionEquiv AC (nativeSmoothComplexBundleAtlas NC.Fiber)
        eC heC hiC).trans (nativeSmoothSectionLinearEquiv NC.Fiber)
      let ST := (atlasSmoothSectionEquiv AT (nativeSmoothComplexBundleAtlas NT.Fiber)
        eT heT hiT).trans (nativeSmoothSectionLinearEquiv NT.Fiber)
      ∃ j : kC.L2SectionSpace μ →ₗᵢ[ℂ] kT.L2SectionSpace η,
        ∀ u, j (kC.smoothToL2 μ (SC u)) = kT.smoothToL2 η (ST (Φ u))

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
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "C" => fun b : B ↦ E b ⊗[ℂ] K b

-- Normalize the same associated evaluation and its specified metric completions.
/-- The original associated evaluation extends isometrically to the specified metric completions. -/
theorem exists_associatedTensorKernelEvaluation_l2_isometry
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (k : ContinuousHermitianMetric F) (hk : A.IsSmoothHermitianMetric k)
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (f : (Fin ρ.dimension → ℂ) →ₗ[ℂ] A.smoothSections)
    (ev : Hom ((πS : Z → B) *ᵖ K) D)
    (hev : ∀ (p : P) (y : Y) (v : Fin ρ.dimension → ℂ),
      ev.linearMap (associatedBundleMk G P Y p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((f v).val y)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    ∀ (l : ContinuousHermitianMetric T) (c : ContinuousHermitianMetric C),
      AT.IsSmoothHermitianMetric l →
      (∀ (p : P) (y : Y) (u v : E (projection p)) (s t : F y),
        (l.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S E σ p y (u ⊗ₜ[ℂ] s))
            (associatedSphereTensorFiberEquiv S E σ p y (v ⊗ₜ[ℂ] t)) =
          h.pairing (projection p) u v * (k.toCore y).inner s t) →
      (∀ (p : P) (u v : E (projection p)) (s t : Fin ρ.dimension → ℂ),
        (c.toCore (projection p)).inner
            (u ⊗ₜ[ℂ] associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl s)
            (v ⊗ₜ[ℂ] associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl t) =
          h.pairing (projection p) u v *
            ∫ y, (k.toCore y).inner ((f s).val y) ((f t).val y) ∂ν) →
      ∀ (Φ : AC.smoothSections →ₗ[ℂ] AT.smoothSections),
        (∀ (u : AC.smoothSections) z,
          (Φ u).val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (πS z))) →
        let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
        letI : IsSmoothPositiveMeasure (n := n + r) η :=
          isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
        HasNativeGreenEvaluation μ η AC AT c l Φ := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AT AC l c hl hpair hgram Φ hΦ η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  delta HasNativeGreenEvaluation
  intro NC NT kC kT
  let := modelTopology (EuclideanSpace ℂ (Fin NC.rank)) NC.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NT.rank)) NT.Fiber
  intro eC eT heC hiC heT hiT hkC hkT SC ST
  -- Native transport retains the same two pointwise pairings before integration.
  have hC (u v : AC.smoothSections) :
      kC.sectionPairing μ (SC u) (SC v) = ∫ b, (c.toCore b).inner (u.val b) (v.val b) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun b ↦ hkC b (u.val b) (v.val b)
  have hT (u v : AT.smoothSections) :
      kT.sectionPairing η (ST u) (ST v) = ∫ z, (l.toCore z).inner (u.val z) (v.val z) ∂η := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hkT z (u.val z) (v.val z)
  have hPhiPair (u v : AC.smoothSections) :
      kT.sectionPairing η (ST (Φ u)) (ST (Φ v)) = kC.sectionPairing μ (SC u) (SC v) := by
    have hp := associatedTensorKernelEvaluation_integral S E A σ hσ ρ h k hk μ ν hν f ev hev
      l c hl hpair hgram u v (Φ u) (Φ v) (hΦ u) (hΦ v)
    exact (hT (Φ u) (Φ v)).trans (hp.trans (hC u v).symm)
  exact completion_isometry_of_pairing
    (SourceSpace := kC.SmoothL2Section μ) (TargetSpace := kT.SmoothL2Section η) SC ST Φ hPhiPair

end AtiyahSinger
