/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedNativeJointReverseBoundData

import all LeanPool.AtiyahSinger.Analysis.AssociatedNativeJointReverseBoundData

/-!
# The original joint horizontal and vertical graph controls H1

Public module ID: M0097.

For arbitrary original elliptic C and the specified invariant elliptic full symbol
of the original equivariant Q, the joint graph bound uses the supplied native corner models,
metrics and source domain.
The auxiliary cutoff matrix is constructed internally on those same models.
Its quantitative full-symbol ellipticity follows from the original finite
cutoff factors. All localizations and cutoffs used in the graph estimate are
the ones used by this actual auxiliary matrix; no target graph estimate or
ellipticity of a supplied auxiliary operator is assumed.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

variable {n r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
  (E E' : SmoothFiniteComplexBundle (n := n) B)
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Sphere" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Sphere

variable [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- The reverse bound holds for every presentation of the original source atlas. -/
def HasNativeJointReverseBound {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections) : Prop :=
  ∀ Li : AtlasBundlePresentation A₀₀,
    HasNativeJointReverseBoundAtPresentation A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li

/-- The original invariant symbol and prescribed native tensor models for the reverse bound. -/
def HasAssociatedJointReverseBound
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    have hA := σ.isSmoothAtlas_native IG hσ
    have hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
    let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
    let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
    let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
    let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
    let c₀ (z : Z) := h.toCore (πS z)
    let c₁ (z : Z) := h'.toCore (πS z)
    let d₀ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
    let d₁ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
    HasNativeJointReverseBound (dimension := n + r) (M := Z)
      (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
      (D := D) (D' := D') A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
      (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
      (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA)

private def HasAssociatedHorizontalChartPrincipalFactor
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (_hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (_hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (_hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (_hκK : ∀ k j, HasCompactSupport (κ k j))
    (_hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let Kout (k : Fin C.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
    ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
  let Din (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E.Fiber A σ hA (C.center k) (C.piece k).chart
      (C.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦ C.piece_support k ⟨x, Or.inr hx, hxy⟩)
      (J.chart j) (J.chartCutoff j)
  let Dout (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E'.Fiber A σ hA (C.center k) (C.piece k).chart
      (Co k) (hCo k) (J.chart j) (Kout k j)
  let α (k : Fin C.size) := zeroExtendedSymbol Set.univ (C.piece k).output.cutoff (C.piece k).symbol
  exact HasChartPrincipalFactor (A := AT) (B := AT') (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j))
    (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
    (fun k j ε x ξ ↦ tensorIdentitySymbolMap E.rank E'.rank (A.rank (J.frameIndex j))
      (productCutoffSymbol (α k) (κ k j) ε x ξ))
    (fun ε z ξ ↦ TensorProduct.map
      (PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
        (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C J ε z ξ)
      (LinearMap.id : Module.End ℂ (D z)))

private def HasAssociatedHorizontalChartOperators
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (_hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (_hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (_hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (_hκK : ∀ k j, HasCompactSupport (κ k j))
    (_hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let Kout (k : Fin C.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
    ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
  let Din (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E.Fiber A σ hA (C.center k) (C.piece k).chart
      (C.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦ C.piece_support k ⟨x, Or.inr hx, hxy⟩)
      (J.chart j) (J.chartCutoff j)
  let Dout (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E'.Fiber A σ hA (C.center k) (C.piece k).chart
      (Co k) (hCo k) (J.chart j) (Kout k j)
  let α (k : Fin C.size) := zeroExtendedSymbol Set.univ (C.piece k).output.cutoff (C.piece k).symbol
  exact HasChartCutoffOperators (A := AT) (B := AT') (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j))
    (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
    (fun k j ε x ξ ↦ tensorIdentitySymbolMap E.rank E'.rank (A.rank (J.frameIndex j))
      (productCutoffSymbol (α k) (κ k j) ε x ξ))

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_associatedHorizontalChartPrincipalFactor
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (hκK : ∀ k j, HasCompactSupport (κ k j))
    (hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
    (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
      (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
    (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
    (_hκOne : ∀ k j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ k j y = 1),
    HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C J
      Co hCo κ hκ hκK hκsupport := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport hCoF hCoI hCoOne hκOne
  delta HasAssociatedHorizontalChartPrincipalFactor
  intro πS D
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AT AT' Kout Din Dout α
  have rawPrincipal := C.exists_horizontalCutoff_principalSymbol
    S E.Fiber A σ E'.Fiber hA J Co hCo κ hκ hκK hκsupport hCoF hCoI
  have factor := PrincipalPseudodifferentialLocalization.horizontalCutoff_sum_eq_tensorFactor
    S E.Fiber A σ E'.Fiber C hA J Co hCo hCoF hCoOne κ hκ hκK hκsupport hκOne
  exact HasChartPrincipalFactor.of_sum (A := AT) (B := AT')
    (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j)) _ _ _ _ _
    rawPrincipal factor

private def HasPreparedAssociatedJointReverseBound
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    have hA := σ.isSmoothAtlas_native IG hσ
    have hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
    let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
    let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
    let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
    let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
    let c₀ (z : Z) := h.toCore (πS z)
    let c₁ (z : Z) := h'.toCore (πS z)
    let d₀ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
    let d₁ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
    let L₀ := sphereData.first
    let L₁ := sphereData.second
    let Bpres := baseData.chartData.first
    let Bpres' := baseData.chartData.second
    let b := baseData.center
    have hb := baseData.principalSupport
    have hb' (j : Fin Bpres'.size) :
        tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
    let JH := L₀.toAtlasBundlePresentation
    let JH' := L₁.toAtlasBundlePresentation
    let JV := Bpres
    let JV' := Bpres'
    have hJV := hb
    have hJV' := hb'
    let qa := nativeAtlasGlobalSymbol 1 qfull
    let Lq := fun j ↦ (Rq.patch j).toPiece qa
    ∀ (Li : AtlasBundlePresentation A₀₀) (_Lo : AtlasBundlePresentation A₁₀)
      (_Li₁ : AtlasBundlePresentation A₀₁) (_Lo₁ : AtlasBundlePresentation A₁₁)
      (_hregH₀ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftRegularization
        S E.Fiber A σ E'.Fiber C hA JH)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg0 : HasAssociatedSphereTensorVerticalGlobalFamilyRegularization
        (a := E.rank) S E.Fiber A σ A' σ' hA hA' QA hQA Rq.size Lq JV b hJV)
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq _Lo _Lo₁),
      HasNativeJointReverseBoundAtPresentation (dimension := n + r) (M := Z)
      (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
      (D := D) (D' := D') A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
      (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
      (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li

private def HasPreparedAssociatedJointReverseBoundAtCutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let QA := Q.toAtlasPseudodifferentialOperator
  have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
  let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
  let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
  let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  letI : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
  let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  exact ∀ (Li : AtlasBundlePresentation A₀₀) (Lo : AtlasBundlePresentation A₁₀)
      (Li₁ : AtlasBundlePresentation A₀₁) (Lo₁ : AtlasBundlePresentation A₁₁)
      (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
      (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
        (S.trivialization (C.center k)).baseSet)
      (κ : Fin C.size → Fin JH.size → Er → ℝ)
      (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
      (hκs : ∀ k j, tsupport (κ k j) ⊆ (JH.chart j).target ∩
        (JH.chart j).symm ⁻¹' (A.chart (JH.frameIndex j)).baseSet)
      (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
      (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
        (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
      (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
      (_hκOne : ∀ k j y, y ∈ tsupport (JH.chartCutoff j).cutoff → κ k j y = 1),
      ∀ (_horizontalOperators : HasAssociatedHorizontalChartOperators S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (_principalH₀ : HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (cutoffs0 : AssociatedVerticalGlobalCutoffFamily S E.Fiber A A' Rq.size Lq JV b)
      (_cutoffBounds0 : HasAssociatedVerticalGlobalFamilyCutoffs S E.Fiber A σ A' σ' hA hA'
        QA hQA Rq.size Lq JV b hJV Li Li₁ cutoffs0)
      (_principalV₀ : HasAssociatedVerticalPrincipalFactor S E.Fiber A σ A' σ' hA hA' JV b hJV
        Rq.size Lq cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
        cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
        cutoffs0.sphereCompact cutoffs0.sphereSupport)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁),
      letI : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
      letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
      letI (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
      letI (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
      letI (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
      letI (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
      ∃ size : ℕ, Nonempty (NativeJointReverseBoundFamilies (dimension := n + r) (M := Z)
        (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
        (D := D) (D' := D') (OuterH := Fin C.size) (InnerH := Fin JH.size)
        (OuterV := Fin JV.size) (InnerV := Fin Rq.size) (ι := Fin size)
        A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
        (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li)

private def HasPreparedAssociatedJointReverseFinishAtCutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let QA := Q.toAtlasPseudodifferentialOperator
  have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
  let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
  let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
  let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  letI : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
  let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  refine ∀ (Li : AtlasBundlePresentation A₀₀) (Lo : AtlasBundlePresentation A₁₀)
      (Li₁ : AtlasBundlePresentation A₀₁) (Lo₁ : AtlasBundlePresentation A₁₁)
      (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
      (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
        (S.trivialization (C.center k)).baseSet)
      (κ : Fin C.size → Fin JH.size → Er → ℝ)
      (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
      (hκs : ∀ k j, tsupport (κ k j) ⊆ (JH.chart j).target ∩
        (JH.chart j).symm ⁻¹' (A.chart (JH.frameIndex j)).baseSet)
      (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
      (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
        (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
      (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
      (_hκOne : ∀ k j y, y ∈ tsupport (JH.chartCutoff j).cutoff → κ k j y = 1),
      ∀ (_horizontalOperators : HasAssociatedHorizontalChartOperators S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (principalH₀ : HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (cutoffs0 : AssociatedVerticalGlobalCutoffFamily S E.Fiber A A' Rq.size Lq JV b)
      (_cutoffBounds0 : HasAssociatedVerticalGlobalFamilyCutoffs S E.Fiber A σ A' σ' hA hA'
        QA hQA Rq.size Lq JV b hJV Li Li₁ cutoffs0)
      (principalV₀ : HasAssociatedVerticalPrincipalFactor S E.Fiber A σ A' σ' hA hA' JV b hJV
        Rq.size Lq cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
        cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
        cutoffs0.sphereCompact cutoffs0.sphereSupport)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁), ?_
  delta HasAssociatedHorizontalChartPrincipalFactor at principalH₀
  delta HasAssociatedVerticalPrincipalFactor at principalV₀
  let pf := PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
    (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C JH
  let qf := verticalCutoffFactor (a := E.rank) S E.Fiber A σ A' σ' hA hA' JV b Rq.size Lq
  exact HasNativeJointReverseBoundFromChartFactors A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
    (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
    (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li
    pf qf principalH₀ principalV₀

private def HasAssociatedJointUniformInverseBounds
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let JH := sphereData.first.toAtlasBundlePresentation
  let JV := baseData.chartData.first
  let b := baseData.center
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  let pfFamily := PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
    (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C JH
  let qfFamily := verticalCutoffFactor (a := E.rank) S E.Fiber A σ A' σ' hA hA'
    JV b Rq.size Lq
  exact ∃ (N : ℕ) (CC : Fin N → OpenPartialHomeomorph Z Enr) (KK : Fin N → Set Z),
    (∀ i, CC i ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z) ∧
    (∀ i, IsCompact (KK i)) ∧ (∀ i, KK i ⊆ (CC i).source) ∧
    (∀ z : Z, ∃ i, z ∈ KK i) ∧
    HasUniformTensorCutoffInverseBounds c₀ c₁ d₀ d₁ CC KK pfFamily qfFamily

omit [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_associatedJointUniformInverseBounds
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasAssociatedJointUniformInverseBounds S μ E E' F F' σ σ' hσ hσ' k k'
      qfull C h h' sphereData baseData Rq := by
  delta HasAssociatedJointUniformInverseBounds
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' πS D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro c₀ c₁ d₀ d₁ JH JV b qa Lq pfFamily qfFamily
  have hJV := baseData.principalSupport
  let gB : SmoothCotangentMetric (n := n) (M := B) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := n) (M := B))
  let g : SmoothCotangentMetric (n := r) (M := Sphere) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := r) (M := Sphere))
  -- Quantitative inverse bounds use the same finite C/R(q) factors and all original metrics.
  have hFinite := exists_associatedSphereCutoffTensorSymbol_finite_inverse_bounds
    (n := n) (r := r) (d := F.rank) (e := F'.rank) (ι := Fin JV.size)
    S σ σ' E.Fiber E'.Fiber C hCell gB h h' qfull hqfixed hqfull g k k' hk hk'
    hA hA' JH Rq b JV.chart JV.chart_mem_atlas
    (fun j ↦ (JV.chartCutoff E.Fiber j).cutoff)
    (fun j ↦ (JV.chartCutoff E.Fiber j).compact_support)
    (fun j _ hx ↦ ((JV.chartCutoff E.Fiber j).support_subset hx).1)
    (fun j _ hx ↦ hJV j (JV.chartCutoff_support_subset E.Fiber j hx)) baseData.covers
  let N := hFinite.choose
  let CC := hFinite.choose_spec.choose
  let KK := hFinite.choose_spec.choose_spec.choose
  have hFiniteData := hFinite.choose_spec.choose_spec.choose_spec
  have hCC := hFiniteData.1
  have hKK := hFiniteData.2.1
  have hKKsource := hFiniteData.2.2.1
  have hcover := hFiniteData.2.2.2.1
  have hlocal := hFiniteData.2.2.2.2
  have hUniform := HasUniformTensorCutoffInverseBounds.of_scalar c₀ c₁ d₀ d₁
    CC KK pfFamily qfFamily hlocal
  exact ⟨N, CC, KK, hCC, hKK, hKKsource, hcover, hUniform⟩

private theorem associated_joint_reverse_finish_at_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseFinishAtCutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  delta HasPreparedAssociatedJointReverseFinishAtCutoffs
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  let Co0 (k : Fin JV.size) (j : Fin Rq.size) : BundleChartCutoff E.Fiber (JV.chart k) := {
    JV.chartCutoff E.Fiber k with
      cutoff := cutoffs0.baseCutoff k j
      smooth_cutoff := cutoffs0.baseSmooth k j
      compact_support := cutoffs0.baseCompact k j
      support_subset := cutoffs0.baseSupport k j }
  let Kov0 (i : Fin JV.size) (j : Fin Rq.size) : AtlasChartCutoff A' (Lq j).chart := {
    (Lq j).output with
      cutoff := cutoffs0.sphereCutoff i j
      smooth_cutoff := cutoffs0.sphereSmooth i j
      compact_support := cutoffs0.sphereCompact i j
      support_subset := cutoffs0.sphereSupport i j }
  have forwardRule := associated_forward_joint_reverse_bound
    S E.Fiber F σ hσ F' σ' hσ' E'.Fiber
    ν k k' Q hQ (by exact ⟨qfull, hQpr, hqfull⟩) L₁ C L₀
    Co hCoF hCo hCoOne κ hκ hκK hκs hκOne
    Rq.size JV b hJV Co0 cutoffs0.principalSupport Lq Kov0
  unfold HasAssociatedForwardJointReverseBound at forwardRule
  delta HasNativeJointReverseBoundFromChartFactors
  intro _ _
  exact HasNativeJointReverseBoundFromFamilies.of_forward A₀₀ A₁₀ A₀₁ A₁₁
    c₀ c₁ d₀ d₁ _ _ Li Li₁ Lo _ _ forwardRule

private theorem associated_joint_reverse_bound_at_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseBoundAtCutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  have finishBuilder := associated_joint_reverse_finish_at_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k'
    Q hQ qfull hQpr hqfull C h h' sphereData baseData Rq
  have uniformBounds := exists_associatedJointUniformInverseBounds S μ E E' F F' σ σ'
    hσ hσ' k k' hk hk' qfull hqfixed hqfull C hCell h h' sphereData baseData Rq
  unfold HasAssociatedJointUniformInverseBounds at uniformBounds
  let N := uniformBounds.choose
  have coverData := uniformBounds.choose_spec
  let CC := coverData.choose
  have compactSets := coverData.choose_spec
  let KK := compactSets.choose
  have hypotheses := compactSets.choose_spec
  have hCC := hypotheses.1
  have hKK := hypotheses.2.1
  have hKKsource := hypotheses.2.2.1
  have hcover := hypotheses.2.2.2.1
  have hUniform := hypotheses.2.2.2.2
  have factorEquality := paired_verticalCutoffFactor_eq S E E' F F' σ σ'
    baseData.chartData baseData.center
  have horizontalEquality := paired_horizontalCutoffFactor_eq S μ E E' F F' sphereData C
  delta HasPreparedAssociatedJointReverseBoundAtCutoffs
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  have finish := finishBuilder Li Lo Li₁ Lo₁ Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  have hfactor := factorEquality A A' hA hA' Rq.size Lq
  delta HasAssociatedSphereVerticalAtlasApproximation at hreg1
  have symbolsV₁ := HasAtlasVerticalApproximation.nativeSymbols
    (A := A₁₀) (B := A₁₁) (fun (z : Z) (u : E'.Fiber (πS z)) (v : D z) ↦ u ⊗ₜ[ℂ] v) hreg1
  let actualVerticalValue := NativeLiftSymbolFamily.symbolValue symbolsV₁
  have symbolsH₁ := PrincipalPseudodifferentialLocalization.HasNativeLiftInAtlas.symbols
    A₀₁ A₁₁ Li₁ Lo₁ _ _ _ (hregH₁ Li₁ Lo₁)
  have verticalOperators₀ := verticalCutoffOperators Li Li₁ _ _ _ _ _ _ _ _ _ _ _
    cutoffBounds0.2.2.2
  delta HasAssociatedHorizontalChartOperators at horizontalOperators
  delta HasAssociatedHorizontalChartPrincipalFactor at principalH₀
  let horizontalNative := NativeFactoredChartCutoffFamily.of_models
    (A := A₀₀) (B := A₁₀) _ _ _ _ _ _ horizontalOperators principalH₀
  let actualHorizontalFormula := NativeFactoredChartCutoffFamily.formula horizontalNative
  delta HasAssociatedVerticalPrincipalFactor at principalV₀
  let verticalNative := NativeFactoredChartCutoffFamily.of_models
    (A := A₀₀) (B := A₀₁) _ _ _ _ _ _ verticalOperators₀ principalV₀
  let actualVerticalFormula := NativeFactoredChartCutoffFamily.formula verticalNative
  let gZ : SmoothCotangentMetric (n := n + r) (M := Z) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := n + r) (M := Z))
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
  let pf := equalityRight horizontalEquality
  let pfOther := equalityLeft horizontalEquality
  let qf := equalityRight hfactor
  let qfOther := equalityLeft hfactor
  refine ⟨N, ⟨?_⟩⟩
  refine {
    pf := pf,
    pfOther := pfOther,
    hHorizontalFactor := horizontalEquality,
    qf := qf,
    qfOther := qfOther,
    hFactor := hfactor,
    horizontalFormula := actualHorizontalFormula,
    horizontalFamily := horizontalNative,
    hHorizontalFormula := ?_,
    verticalFormula := actualVerticalFormula,
    verticalFamily := verticalNative,
    hVerticalFormula := ?_,
    symbolsH₁ := symbolsH₁,
    verticalSymbolValue := actualVerticalValue,
    symbolsV₁ := symbolsV₁,
    hVerticalSymbol := ?_,
    gZ := gZ,
    CC := CC,
    hCC := hCC,
    KK := KK,
    hKK := hKK,
    hKKsource := hKKsource,
    hcover := hcover,
    hUniform := hUniform,
    finish := ?_
  }
  · funext ε z ξ
    rfl
  · funext ε z ξ
    rfl
  · funext ε z ξ u v
    rfl
  · unfold HasNativeJointReverseBoundFromChartFactors at finish
    exact finish



private theorem associated_joint_reverse_bound_of_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  delta HasPreparedAssociatedJointReverseBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    hregH₀ hregH₁ hreg0 hreg1
  obtain ⟨Co, hCo, κ, hκ, hκK, hκs, hCoF, hCoI, hCoOne, hκOne, hio⟩ := hregH₀ Li Lo
  have horizontalOperators := horizontalCutoffOperators Li Lo _ _ _ _ _ _ hio
  -- The first-column chart data retain the original cutoffs and raw quantizations.
  have cutoffData0 := hreg0 Li Li₁
  let cutoffs0 := cutoffData0.choose
  have cutoffBounds0 := cutoffData0.choose_spec
  have principalH₀ := exists_associatedHorizontalChartPrincipalFactor S μ E E' F
    A σ hA C JH Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
  have principalV₀ := exists_associatedVerticalPrincipalFactor
    (a := E.rank) S E.Fiber A σ A' σ' hA hA' JV b hJV Rq.size Lq
    cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
    cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
    cutoffs0.sphereCompact cutoffs0.sphereSupport cutoffBounds0.2.2.1
    cutoffBounds0.1 cutoffBounds0.2.1
  have prepared := associated_joint_reverse_bound_at_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' hk hk'
    Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq
    Li Lo Li₁ Lo₁ Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
  have data := prepared
  let size := data.choose
  apply HasNativeJointReverseBoundAtPresentation.of_cutoff_families
    (OuterH := Fin C.size) (InnerH := Fin JH.size) (OuterV := Fin JV.size) (InnerV := Fin Rq.size)
    (ι := Fin size)
  exact Classical.choice data.choose_spec


private theorem associated_joint_reverse_bound_of_presentations
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ C h h' := by
  delta HasAssociatedJointReverseBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  -- Select the actual component domains once, then retain every original cutoff-row witness.
  let Lo : AtlasBundlePresentation A₁₀ :=
    Classical.choice (nonempty_atlasBundlePresentation A₁₀)
  let Li₁ : AtlasBundlePresentation A₀₁ :=
    Classical.choice (nonempty_atlasBundlePresentation A₀₁)
  let Lo₁ : AtlasBundlePresentation A₁₁ :=
    Classical.choice (nonempty_atlasBundlePresentation A₁₁)
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  delta HasNativeJointReverseBound
  intro Li
  have hregH₀ := C.exists_horizontalLift_regularization S E.Fiber A σ E'.Fiber hA JH
  have hregH₁ := C.exists_horizontalLift_native_regularization
    S E.Fiber A' σ' E'.Fiber hA' JH'
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  have hreg0 := exists_associatedSphereTensorVerticalGlobalFamily_regularization
    (a := E.rank) S E.Fiber A σ A' σ' hA hA' QA hQA Rq.size Lq JV b hJV
  have hreg1 := exists_associatedSphereTensorVertical_atlas_approximation
    (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁
  exact associated_joint_reverse_bound_of_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' hk hk'
    Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq Li Lo Li₁ Lo₁
    hregH₀ hregH₁ hreg0 hreg1


/-- The original operators and specified invariant full symbol control their joint domain. -/
theorem associated_joint_reverse_bound_of_invariant_full_symbol
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber) :
    HasAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ C h h' := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let sphereData := Classical.choice (pairedNativePresentation_nonempty F F')
  let baseData := Classical.choice (jointBasePartition_nonempty S E E')
  let Rq := Classical.choice (nonempty_atlasQuantizationPresentation
    (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
    (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber))
  exact associated_joint_reverse_bound_of_presentations S μ E E' F F' σ σ' hσ hσ' ν
    k k' hk hk' Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq

end AtiyahSinger
