/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelMetricAdjoint
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalFormalAdjoint
public import LeanPool.AtiyahSinger.Analysis.EquivariantGreenAtlasData
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasCovariantSobolev

/-!
# Metric comparisons for the associated Green operators

The chosen orthogonal kernel projection induces integral adjunction and the
coefficient evaluation gives the corresponding native metric isometries.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- Evaluation on a specified section subspace has the corresponding native realization. -/
def HasNativeGreenKernelEvaluation {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {Source : Base → Type*} {Target : Total → Type*}
    [∀ b, AddCommGroup (Source b)] [∀ b, Module ℂ (Source b)]
    [TopologicalSpace (TotalSpace Unit Source)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Target)]
    (AC : SmoothComplexBundleAtlas (n := n) Source)
    (AT : SmoothComplexBundleAtlas (n := m) Target)
    (kernel : Submodule ℂ AT.smoothSections)
    (paired : ContinuousHermitianMetric Target → Prop)
    (gram : ContinuousHermitianMetric Source → Prop)
    (eval : Evaluation → Prop)
    (evaluates : Evaluation → (AC.smoothSections ≃ₗ[ℂ] kernel) → Prop) : Prop :=
  ∀ ev (Φ : AC.smoothSections ≃ₗ[ℂ] kernel), eval ev → evaluates ev Φ →
    ∀ l c, AT.IsSmoothHermitianMetric l → paired l → gram c →
      HasNativeGreenEvaluation μ η AC AT c l (kernel.subtype.comp Φ.toLinearMap)

/-- The native metric realizations of the two prescribed adjoint kernels. -/
structure AdjointGreenEvaluationData {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ : Base → Type*} {F₂ F₃ : Total → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (W : Submodule ℂ AT'.smoothSections) (W' : Submodule ℂ AU'.smoothSections)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (eval : Evaluation → Prop) (eval₀ : Evaluation → (AC.smoothSections ≃ₗ[ℂ] W) → Prop)
    (eval₁ : Evaluation → (AC'.smoothSections ≃ₗ[ℂ] W') → Prop) where
  /-- The evaluation on the source coefficient kernel. -/
  evaluation₀ : HasNativeGreenKernelEvaluation μ η AC AT' W paired₂ gram₀ eval eval₀
  /-- The evaluation on the target coefficient kernel. -/
  evaluation₁ : HasNativeGreenKernelEvaluation μ η AC' AU' W' paired₃ gram₁ eval eval₁

variable {n r a a' : ℕ} {P : Type u} {B : Type v}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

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
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z
local notation "C" => fun b : B ↦ E b ⊗[ℂ] K b
local notation "C'" => fun b : B ↦ E' b ⊗[ℂ] K b

private theorem nativeAtlasStarProjection_pairing {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (ν : Measure M) [IsSmoothPositiveMeasure (n := d) ν]
    (N : SmoothFiniteComplexBundle (n := d) M)
    (k : SmoothHermitianMetric (n := d) (r := N.rank) N.Fiber)
    (W : Submodule ℂ (k.SmoothL2Section ν)) [FiniteDimensional ℂ W]
    (J : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      let A := nativeSmoothComplexBundleAtlas (n := d) (r := N.rank) N.Fiber
      AtlasPseudodifferentialOperator A A 0)
    (hJ : letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      let en := nativeSmoothSectionLinearEquiv (n := d) (r := N.rank) N.Fiber
      ∀ s, J.toLinearMap s = en.symm (W.starProjection (en s))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := d) (r := N.rank) N.Fiber
    ∀ s t : A.smoothSections,
      Integrable (fun y ↦ (k.toCore y).inner (s.val y) (t.val y)) ν ∧
      (∫ y, (k.toCore y).inner ((J.toLinearMap s).val y) (t.val y) ∂ν) =
        ∫ y, (k.toCore y).inner (s.val y) ((J.toLinearMap t).val y) ∂ν := by
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro A s t
  let en := nativeSmoothSectionLinearEquiv (n := d) (r := N.rank) N.Fiber
  refine ⟨k.integrable_pairing ν (en s) (en t), ?_⟩
  have hs : en (J.toLinearMap s) = W.starProjection (en s) :=
    (congrArg en (hJ s)).trans (en.apply_symm_apply _)
  have ht : en (J.toLinearMap t) = W.starProjection (en t) :=
    (congrArg en (hJ t)).trans (en.apply_symm_apply _)
  change k.sectionPairing ν (en (J.toLinearMap s)) (en t) =
    k.sectionPairing ν (en s) (en (J.toLinearMap t))
  rw [hs, ht]
  exact W.inner_starProjection_left_eq_right (en s) (en t)

private theorem nativeAtlasStarProjection_pairing_of_operator
    {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (ν : Measure M) [IsSmoothPositiveMeasure (n := d) ν]
    (N N' : SmoothFiniteComplexBundle (n := d) M)
    (k : SmoothHermitianMetric (n := d) (r := N.rank) N.Fiber)
    (P : PseudodifferentialOperator (n := d) (r := N.rank) (q := N'.rank)
      N.Fiber N'.Fiber ν 1) (hP : P.IsElliptic)
    (L : SmoothBundlePresentation (n := d) (r := N.rank) N.Fiber)
    (L' : SmoothBundlePresentation (n := d) (r := N'.rank) N'.Fiber) :
    let W : Submodule ℂ (k.SmoothL2Section ν) := P.toLinearMap.ker
    letI : FiniteDimensional ℂ W := P.finiteDimensional_ker_of_isElliptic L L' hP
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := d) (r := N.rank) N.Fiber
    let en := nativeSmoothSectionLinearEquiv (n := d) (r := N.rank) N.Fiber
    ∀ (J : AtlasPseudodifferentialOperator A A 0)
      (_hJ : ∀ u : A.smoothSections,
        J.toLinearMap u = en.symm (W.starProjection (en u))),
      (∀ s t : A.smoothSections,
        Integrable (fun y ↦ (k.toCore y).inner (s.val y) (t.val y)) ν) ∧
      (∀ s t : A.smoothSections,
        (∫ y, (k.toCore y).inner ((J.toLinearMap s).val y) (t.val y) ∂ν) =
          ∫ y, (k.toCore y).inner (s.val y) ((J.toLinearMap t).val y) ∂ν) := by
  intro W A en J hJ
  let : FiniteDimensional ℂ W := P.finiteDimensional_ker_of_isElliptic L L' hP
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  have pairing := nativeAtlasStarProjection_pairing ν N k W J hJ
  exact ⟨fun s t ↦ (pairing s t).1, fun s t ↦ (pairing s t).2⟩

/-- Integral adjunction for both projections and the native coefficient evaluation isometries. -/
def HasAssociatedAdjointGreenMetricLifts
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker)
      (J : AtlasPseudodifferentialOperator A' A' 0)
      (_hJ : J.IsEquivariant IG σ' σ' hA' hA'), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA' Qa e J hJ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
  let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
  let paired₀ := IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore
  let paired₁ := IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore
  let gram (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, (k'.toCore y).inner ((e s).val.val y) ((e t).val.val y) ∂ν
  let gram₀ := IsAssociatedKernelGramPairing S E ρ h.pairing gram
  let gram₁ := IsAssociatedKernelGramPairing S E' ρ h'.pairing gram
  let evaluates := IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val)
  exact (∀ l, AT'.IsSmoothHermitianMetric l → paired₀ l →
      IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
        (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₀ J₀) ∧
    (∀ l, AU'.IsSmoothHermitianMetric l → paired₁ l →
      IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
        (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₁ J₁) ∧
    (∀ ev (W : Submodule ℂ AT'.smoothSections) (Φ : AC.smoothSections ≃ₗ[ℂ] W),
      evaluates ev → (∀ u : AC.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val) →
      ∀ l c, AT'.IsSmoothHermitianMetric l → paired₀ l → gram₀ c →
      HasNativeGreenEvaluation μ η AC AT' c l (W.subtype.comp Φ.toLinearMap)) ∧
    (∀ ev (W : Submodule ℂ AU'.smoothSections) (Ψ : AC'.smoothSections ≃ₗ[ℂ] W),
      evaluates ev → (∀ u : AC'.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val) →
      ∀ l c, AU'.IsSmoothHermitianMetric l → paired₁ l → gram₁ c →
      HasNativeGreenEvaluation μ η AC' AU' c l (W.subtype.comp Ψ.toLinearMap))

private theorem prepares_associatedAdjointGreenMetricLifts
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker)
      (J : AtlasPseudodifferentialOperator A' A' 0) (hJ : J.IsEquivariant IG σ' σ' hA' hA')
      (_hInt : ∀ s t : A'.smoothSections,
        Integrable (fun y ↦ (k'.toCore y).inner (s.val y) (t.val y)) ν)
      (_hJpair : ∀ s t : A'.smoothSections,
        (∫ y, (k'.toCore y).inner ((J.toLinearMap s).val y) (t.val y) ∂ν) =
          ∫ y, (k'.toCore y).inner (s.val y) ((J.toLinearMap t).val y) ∂ν),
      HasAssociatedAdjointGreenMetricLifts S E E' F F' σ' hσ' ρ μ ν hν h h' k'
        Qa e J hJ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA' Qa e J hJ hInt hJpair
  let projectionAdjoint₀ := associatedSphereTensorVerticalOperator_integral_adjoint (a := a)
    S E A' σ' hA' A' σ' hA' J J hJ hJ μ ν hν h.toCore k'.toCore k'.toCore
    hInt hInt hJpair
  let projectionAdjoint₁ := associatedSphereTensorVerticalOperator_integral_adjoint (a := a')
    S E' A' σ' hA' A' σ' hA' J J hJ hJ μ ν hν h'.toCore k'.toCore k'.toCore
    hInt hInt hJpair
  let f := Qa.toLinearMap.ker.subtype.comp e.toLinearMap
  let evaluation₀ := exists_associatedTensorKernelEvaluation_l2_isometry (a := a)
    S E A' σ' hA' ρ h k'.toContinuousHermitianMetric k'.isSmoothHermitianMetric_nativeAtlas
    μ ν hν f
  let evaluation₁ := exists_associatedTensorKernelEvaluation_l2_isometry (a := a')
    S E' A' σ' hA' ρ h' k'.toContinuousHermitianMetric k'.isSmoothHermitianMetric_nativeAtlas
    μ ν hν f
  let projectionAdjoint₀Same := fun l hl hpure ↦ projectionAdjoint₀ l l hl hl hpure hpure
  let projectionAdjoint₁Same := fun l hl hpure ↦ projectionAdjoint₁ l l hl hl hpure hpure
  let evaluationSubspace₀ := fun ev (W : Submodule ℂ _) (Φ : _ ≃ₗ[ℂ] W)
      hev hΦ l c hl hpure hgram ↦
    evaluation₀ ev hev l c hl hpure hgram (W.subtype.comp Φ.toLinearMap) hΦ
  let evaluationSubspace₁ := fun ev (W : Submodule ℂ _) (Ψ : _ ≃ₗ[ℂ] W)
      hev hΨ l c hl hpure hgram ↦
    evaluation₁ ev hev l c hl hpure hgram (W.subtype.comp Ψ.toLinearMap) hΨ
  exact ⟨projectionAdjoint₀Same, projectionAdjoint₁Same, evaluationSubspace₀, evaluationSubspace₁⟩

/-- Metric adjunction and evaluation on the actual lifted adjoint kernels. -/
def HasAssociatedAdjointGreenKernelMetricLifts
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker)
      (J : AtlasPseudodifferentialOperator A' A' 0)
      (_hJ : J.IsEquivariant IG σ' σ' hA' hA'), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa e J hJ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
  let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
  let paired₀ := IsAssociatedSphereTensorPairing S E σ' h.toCore
    k'.toContinuousHermitianMetric.toCore
  let paired₁ := IsAssociatedSphereTensorPairing S E' σ' h'.toCore
    k'.toContinuousHermitianMetric.toCore
  let gram (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, (k'.toContinuousHermitianMetric.toCore y).inner ((e s).val.val y) ((e t).val.val y) ∂ν
  let gram₀ := IsAssociatedKernelGramPairing S E ρ h.pairing gram
  let gram₁ := IsAssociatedKernelGramPairing S E' ρ h'.pairing gram
  let evaluates := IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val)
  exact (∀ l, AT'.IsSmoothHermitianMetric l → paired₀ l →
      IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
        (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₀ J₀) ∧
    (∀ l, AU'.IsSmoothHermitianMetric l → paired₁ l →
      IsIntegralSectionAdjoint η (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z))
        (fun u v z ↦ (l.toCore z).inner (u.val z) (v.val z)) J₁ J₁) ∧
    Nonempty (AdjointGreenEvaluationData μ η AC AC' AT' AU' Va.ker Va'.ker
      paired₀ paired₁ gram₀ gram₁ evaluates
      (fun ev Φ ↦ ∀ u : AC.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
      (fun ev Ψ ↦ ∀ u : AC'.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private theorem prepares_associatedAdjointGreenKernelMetricLifts
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1)
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker)
      (J : AtlasPseudodifferentialOperator A' A' 0) (hJ : J.IsEquivariant IG σ' σ' hA' hA')
      (_hInt : ∀ s t : A'.smoothSections,
        Integrable (fun y ↦ (k'.toCore y).inner (s.val y) (t.val y)) ν)
      (_hJpair : ∀ s t : A'.smoothSections,
        (∫ y, (k'.toCore y).inner ((J.toLinearMap s).val y) (t.val y) ∂ν) =
          ∫ y, (k'.toCore y).inner (s.val y) ((J.toLinearMap t).val y) ∂ν),
      HasAssociatedAdjointGreenKernelMetricLifts S E E' F F' σ σ' hσ hσ' ρ μ ν hν h h' k'
        Qa hQa e J hJ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa e J hJ hInt hJpair
  have generic := prepares_associatedAdjointGreenMetricLifts S E E' F F' σ' hσ' ρ
    μ ν hν h h' k' Qa e J hJ hInt hJpair
  unfold HasAssociatedAdjointGreenMetricLifts at generic
  delta HasAssociatedAdjointGreenKernelMetricLifts
  intro _ _ _ _ _ _ _ _ _ _ η _ AT' AU' AC AC' Va Va' J₀ J₁
    paired₀ paired₁ gram gram₀ gram₁ evaluates
  refine ⟨generic.1, generic.2.1, ⟨{ evaluation₀ := ?_, evaluation₁ := ?_ }⟩⟩
  · intro ev Φ hev hΦ l c hl hpure hgram
    exact generic.2.2.1 ev Va.ker Φ hev hΦ l c hl hpure hgram
  · intro ev Ψ hev hΨ l c hl hpure hgram
    exact generic.2.2.2 ev Va'.ker Ψ hev hΨ l c hl hpure hgram

/-- Metric adjunction and evaluation for the chosen kernel projection and coefficient basis. -/
def HasAssociatedAdjointGreenMetricPackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  let hA := σ.isSmoothAtlas_native IG hσ
  let hA' := σ'.isSmoothAtlas_native IG hσ'
  refine ∀ (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), ?_
  let greenData := Classical.choice hGreenData
  let J := greenData.val.2
  let hJ := greenData.property.2.1
  exact HasAssociatedAdjointGreenKernelMetricLifts S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν h h' k' Qa hQa e J hJ

/-- The chosen orthogonal kernel projection and evaluation have the specified metric properties. -/
theorem prepares_associatedAdjointGreenMetricPackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasAssociatedAdjointGreenMetricPackets S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν h h' k k' Qn hQn L₀ L₁ hGreenData := by
  delta HasAssociatedAdjointGreenMetricPackets
  intro Qa A A' hA hA' hQa e greenData J hJ
  let hJproj := greenData.property.2.2.1
  let projectionPairing := nativeAtlasStarProjection_pairing_of_operator ν F' F k'
    (Qn.metricFormalAdjoint k k') ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)
    L₁ L₀ J hJproj
  exact prepares_associatedAdjointGreenKernelMetricLifts S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν h h' k' Qa hQa e J hJ projectionPairing.1 projectionPairing.2

end AtiyahSinger
