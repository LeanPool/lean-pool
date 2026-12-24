/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexAssembly

/-!
# A Green realization with its coefficient-index consequence

Public module ID: M0116.

The theorem retains the four native bundles, metrics, smooth equivalences,
eight corner maps, joint graphs and the signed graded formal-adjoint pair.
It derives closed range, finite kernels and the coefficient-index formula
from the same graded Green realization. The additional coefficient model
witnesses stay inside this proof.

The associated-sphere twisted-product index equality is a later consequence.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent

variable {n r a : ℕ} {P : Type u} {B : Type v} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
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
  (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
  (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

variable {a' : ℕ} [T2Space B] [SecondCountableTopology B]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

/-- The two original closed ranges, finite kernels and prescribed index consequence. -/
def HasNativeGradedGreenRangeData {Source Target : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (graded : Source →ₗ.[ℂ] Target) (adjoint : Target →ₗ.[ℂ] Source) (finish : Prop) : Prop :=
  IsClosed (SetLike.coe graded.toFun.range) ∧ FiniteDimensional ℂ graded.ker ∧
    IsClosed (SetLike.coe adjoint.toFun.range) ∧ FiniteDimensional ℂ adjoint.ker ∧ finish

/-- The original coefficient-index formula at the given signed graded index. -/
def AssociatedSphereCoefficientIndexFormula
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (gradedIndex : ℤ) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  ∀ (g : SmoothCotangentMetric (n := n) (M := B))
      (p : AtlasSymbolFunction (n := n) E E'),
      let B₀ := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
      let B₁ := nativeSmoothComplexBundleAtlas (n := n) (r := a') E'
      ∀ (hs : IsSmoothOffZeroAtlasSymbol B₀ B₁ p)
        (hh : IsHomogeneousAtlasSymbol 1 p) (hi : IsEllipticAtlasSymbol p),
        C₀.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
          atlasGlobalPrincipalSymbolClass B₀ B₁ 1 (atlasRegularizedSymbol B₀ B₁ g 1 p hs hh) →
        analyticIndexOfComponents μ
          (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
            (associatedRepresentationKZero S.toIsPrincipalBundle
              (Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell))
            (atlasSymbolKClass B₀ B₁ p hs hi)) =
          gradedIndex

/-- Closed ranges, finite kernels, and the index of the original four joint graphs. -/
def HasAssociatedGradedKernelRangeIndexData
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') :
    AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientDataType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact HasNativeGradedGreenRangeData L La
    (AssociatedSphereCoefficientIndexFormula S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ
      ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker))

private theorem associatedSphereKernelRepresentations_elim
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (finish : ∀ (ρ ρp : FiniteContinuousRepresentation G),
        ((Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y) →
        ((Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) → Prop) (result : Prop),
      (∀ ρ ρp evaluateMinus evaluatePlus, finish ρ ρp evaluateMinus evaluatePlus → result) →
      HasAssociatedSphereKernelRepresentations F F' σ σ' k k' ν Q hSphere hSphere'
        A A' QA JA finish → result := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA finish result transfer h
  delta HasAssociatedSphereKernelRepresentations at h
  obtain ⟨ρ, ρp, _en, _enp, _hen, _henp, e, ep, _hevalue, _hepvalue, _he, _hep, hfinish⟩ := h
  exact transfer ρ ρp (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val) hfinish

private theorem gradedCoefficientMetricModels_conclusion {n : ℕ} {Base : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    {C₀ C₁ D₀ D₁ : Base → Type*}
    [∀ b, AddCommGroup (C₀ b)] [∀ b, Module ℂ (C₀ b)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ b, AddCommGroup (C₁ b)] [∀ b, Module ℂ (C₁ b)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ b, AddCommGroup (D₀ b)] [∀ b, Module ℂ (D₀ b)]
    [TopologicalSpace (TotalSpace Unit D₀)]
    [∀ b, AddCommGroup (D₁ b)] [∀ b, Module ℂ (D₁ b)]
    [TopologicalSpace (TotalSpace Unit D₁)]
    {AC : SmoothComplexBundleAtlas (n := n) C₀} {AC' : SmoothComplexBundleAtlas (n := n) C₁}
    {AK₀ : SmoothComplexBundleAtlas (n := n) D₀} {AK₁ : SmoothComplexBundleAtlas (n := n) D₁}
    {rankC₀ rankC₁ rankD₀ rankD₁ : ℕ}
    {gramC₀ : ContinuousHermitianMetric C₀ → Prop} {gramC₁ : ContinuousHermitianMetric C₁ → Prop}
    {gramD₀ : ContinuousHermitianMetric D₀ → Prop} {gramD₁ : ContinuousHermitianMetric D₁ → Prop}
    {finish : ∀ (d₀ : ContinuousHermitianMetric D₀) (d₁ : ContinuousHermitianMetric D₁)
      (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁),
      NativeAtlasMetricModel AK₀ d₀ rankD₀ → NativeAtlasMetricModel AK₁ d₁ rankD₁ →
      NativeAtlasMetricModel AC c₀ rankC₀ → NativeAtlasMetricModel AC' c₁ rankC₁ → Prop}
    {conclusion : Prop}
    (h : HasGradedCoefficientMetricModels AC AC' AK₀ AK₁
      rankC₀ rankC₁ rankD₀ rankD₁ gramC₀ gramC₁ gramD₀ gramD₁
      (fun d₀ d₁ c₀ c₁ nativeD₀ nativeD₁ nativeC₀ nativeC₁ ↦
        finish d₀ d₁ c₀ c₁ nativeD₀ nativeD₁ nativeC₀ nativeC₁ ∧ conclusion)) : conclusion := by
  delta HasGradedCoefficientMetricModels at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hconclusion⟩ := h
  exact hconclusion

private def associatedGradedKernelRangeData :
    AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact IsClosed (L.toFun.range : Set (WithLp 2 (Y₀ × Y₁))) ∧
    FiniteDimensional ℂ L.ker ∧ IsClosed (La.toFun.range : Set (WithLp 2 (X₀ × X₁))) ∧
    FiniteDimensional ℂ La.ker

omit [IsFiniteMeasure μ] in
private theorem associatedGradedKernelRangeData_of_realization
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) :
    AssociatedGradedKernelRealizationsTransfer S E F F' σ σ' E'
      (HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus)
      (associatedGradedKernelRangeData S E F F' σ σ' E') := by
  classical
  delta AssociatedGradedKernelRealizationsTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusionTransfer
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusionTransfer
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoefficient
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  let : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  dsimp only [HasAssociatedGradedKernelCoefficientRealizations,
    NativeGradedKernelModelConclusion.ofFourJointComparison,
    HasAssociatedGradedKernelCoefficientComparison, id] at hcoefficient
  dsimp only [HasNativeGradedCoefficientGreenRealization, id] at hcoefficient
  have hRange := gradedCoefficientMetricModels_conclusion
    (conclusion := IsClosed (L.toFun.range : Set (WithLp 2 (Y₀ × Y₁))) ∧
      FiniteDimensional ℂ L.ker ∧ IsClosed (La.toFun.range : Set (WithLp 2 (X₀ × X₁))) ∧
      FiniteDimensional ℂ La.ker) hcoefficient
  dsimp only [associatedGradedKernelRangeData, id]
  exact hRange

private def HasAssociatedGradedKernelRangeIndexFromIndex
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') : Prop :=
  AssociatedGradedKernelCoefficientTransfer S E F F' σ σ' E'
      (HasAssociatedGradedKernelCoefficientIndexData S E F F' σ σ' k k' E' C₀ h h' ν Q
        hσ hσ' hQell hQ)
      (HasAssociatedGradedKernelRangeIndexData S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ)

omit [IsFiniteMeasure μ] in
private theorem associatedGradedKernelRangeIndexData_of_index
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') :
    HasAssociatedGradedKernelRangeIndexFromIndex S E F F' σ σ' hσ hσ' k k' E'
      C₀ h h' ν Q hQell hQ := by
  classical
  delta HasAssociatedGradedKernelRangeIndexFromIndex
  delta AssociatedGradedKernelCoefficientTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA
  delta AssociatedGradedKernelRealizationsTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusionTransfer
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusionTransfer
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hactual
  dsimp only [HasAssociatedGradedKernelCoefficientIndexData, id] at hactual
  refine associatedSphereKernelRepresentations_elim F F' σ σ' k k' ν Q hσ hσ' A A' QA JA
    (fun ρ ρp evaluateMinus evaluatePlus ↦
      HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
        l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La ∧
      HasAssociatedGradedKernelIndexFormula S E F F' σ σ' hσ hσ' E'
        C₀ ν Q hQell hQ ρ ρp ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker))
    _ ?_ hactual
  intro ρ ρp evaluateMinus evaluatePlus hdata
  dsimp only [HasAssociatedGradedKernelRangeIndexData, HasNativeGradedGreenRangeData, id]
  have hcoefficient := hdata.1
  have hIndex := hdata.2
  have hRangeTransfer := associatedGradedKernelRangeData_of_realization S E F F' σ σ' k k' E'
    C₀ h h' ν ρ ρp evaluateMinus evaluatePlus
  have hRange := hRangeTransfer η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
    l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
    R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoefficient
  exact ⟨hRange.1, hRange.2.1, hRange.2.2.1, hRange.2.2.2, hIndex.2.2⟩

include hk hk' in
/-- The original Green models have finite closed kernels with the full coefficient index. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_gradedIndexSummary
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Bpres : SmoothBundlePresentation (n := n) (r := a) E)
    (Bpres' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Bpres.size → B) (b' : Fin Bpres'.size → B)
    (hb : ∀ j, tsupport (Bpres.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hb' : ∀ j, tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    let JA := (Q.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    ∃ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        (HasAssociatedGradedKernelRangeIndexData S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ)
        A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA
  obtain ⟨hQA, hJA, hactual⟩ := C₀.exists_associated_gradedKernelIndexRealization
    S E F F' σ σ' hσ hσ' k k' hk hk' E' hC h h' ν hν Q hQell hQ
    L₀ L₁ Bpres Bpres' b b' hb hb'
  have transfer := associatedGradedKernelRangeIndexData_of_index S E F F' σ σ' hσ hσ'
    k k' E' C₀ h h' ν Q hQell hQ
  exact ⟨hQA, hJA, associatedGradedKernelGraph_of_transfer S E F F' σ σ' k k' E' C₀ h h' ν hν
    _ _ transfer A A' hA hA' QA JA hQA hJA hactual⟩

end AtiyahSinger
