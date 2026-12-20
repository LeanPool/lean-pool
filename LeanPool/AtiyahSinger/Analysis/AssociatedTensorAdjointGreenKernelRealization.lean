/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedAdjointGreenKernelData

import all LeanPool.AtiyahSinger.Analysis.AssociatedAdjointGreenKernelData

/-!
# The original reverse horizontal joint kernel through actual Green maps

Public module ID: M0132.

Use the original native sphere metric adjoint, its actual kernel projection
and Green operator. The original reverse horizontal map is retained through
its integral adjunction and is identified on the same full-kernel evaluation
with the native coefficient metric adjoint. Actual completion embeddings and
vertical extensions then give regularity and closed range of the prescribed
reverse joint graph, in its original vertical-first output order.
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

private def HasAssociatedAdjointGreenCoreDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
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
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let _V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact Nonempty (AdjointGreenCoreData (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private def HasAssociatedAdjointGreenOperatorDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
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
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  exact Nonempty (AdjointGreenOperatorData η AU AT' AU' H Va'
    (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
    (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore))

private def HasAssociatedAdjointGreenDataInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_Q : AtlasPseudodifferentialOperator A A' 1)
      (_hQ : _Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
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
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let _V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  exact Nonempty (AdjointGreenMetricData (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (C₀ := C) (C₁ := C') (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' H Va Va' Pc
        (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
        (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
        (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
        (IsAssociatedKernelGramPairing S E ρ h.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelGramPairing S E' ρ h'.pairing
          (fun s t ↦ ∫ y, k'.pairing y
            ((e s).val.val y) ((e t).val.val y) ∂ν))
        (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
        (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦ ∀ u : AC.smoothSections,
          IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
        (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦ ∀ u : AC'.smoothSections,
          IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val))

private def HasPreparedAdjointGreenData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
        h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
      HasAssociatedAdjointGreenDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem associatedAdjointGreenKernelRealizationInAtlas_of_data
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1)
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedAdjointGreenDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e →
      HasAssociatedAdjointGreenKernelRealizationInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e prepared
  delta HasAssociatedAdjointGreenDataInAtlas at prepared
  delta HasAssociatedAdjointGreenKernelRealizationInAtlas
  dsimp only at prepared ⊢
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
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
  apply HasAdjointGreenMetricComparison.of_data
  exact Classical.choice prepared

private def HasAssociatedAdjointGreenCorePackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedCoefficientMetricAdjoint S E E' A' σ' hA' A σ hA ρ C₀
        h h' ν hν k'.toContinuousHermitianMetric Q hQ Qa hQa e →
      HasAssociatedAdjointGreenCoreDataInAtlas S E E' F F' σ σ' ρ μ ν hν C₀ h h' k k'
        A A' hA hA' Q hQ Qa hQa e

private theorem prepares_associatedAdjointGreenCorePackets
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore) :
    HasAssociatedAdjointGreenCorePackets S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasAssociatedAdjointGreenCorePackets
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  have preparedData := prepares_associatedGreenCoefficientData S E E' F F' σ σ' ρ
    μ ν hν C₀ h h' k' A A' hA hA' Q hQ Qa hQa e hAdjointData
  have hV₀ := hV₀Data.choose_spec.choose_spec
  have hV₁ := hV₁Data.choose_spec.choose_spec
  unfold HasAssociatedSphereTensorVerticalAdjunctionAtAtlas at hV₀ hV₁
  have hPc := C₀.coefficientOperator_isElliptic S E E' ρ hC
  delta HasAssociatedAdjointGreenCoreDataInAtlas
  intro _ _ _ _ _ _ _ _ _ _ _ _ η _ AT AT' AU AU' AC AC' H V V' Va Va' Pc
  refine ⟨{ V := V, V' := V', hPc := hPc, data := ?_, hV₀ := ?_, hV₁ := ?_ }⟩
  · with_reducible_and_instances exact preparedData
  · intro l₀ l₂ hl₀ hl₂ hpure₀ hpure₂
    exact hV₀ l₀ l₂ hl₀ hl₂ hpure₀ hpure₂
  · intro l₁ l₃ hl₁ hl₃ hpure₁ hpure₃
    exact hV₁ l₁ l₃ hl₁ hl₃ hpure₁ hpure₃


omit [MeasurableSpace Z] [BorelSpace Z] [T2Space Z] [CompactSpace Z]
  [SecondCountableTopology Z] in
private theorem prepares_associatedAdjointGreenOperatorIdentities
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1) (J : AtlasPseudodifferentialOperator A' A' 0)
      (Green : AtlasPseudodifferentialOperator A A' (-1))
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA) (hJ : J.IsEquivariant IG σ' σ' hA' hA')
      (hGreen : Green.IsEquivariant IG σ σ' hA hA'),
      Qa.toLinearMap.comp J.toLinearMap = 0 →
      Green.toLinearMap.comp Qa.toLinearMap = LinearMap.id - J.toLinearMap →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
      letI : TopologicalSpace (TotalSpace Unit T') :=
        pullbackTensorTotalTopology πS E D'
      letI : TopologicalSpace (TotalSpace Unit U) :=
        pullbackTensorTotalTopology πS E' D
      letI : TopologicalSpace (TotalSpace Unit U') :=
        pullbackTensorTotalTopology πS E' D'
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      let H := C₀.horizontalLift S E A' σ' E' hA'
      let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
      let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
      let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
      let G₀ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Green hGreen
      HasAdjointGreenOperatorIdentities H Va' J₀ J₁ G₀ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J Green hQa hJ hGreen hQaJ hGQa
  have hforward := prepares_associatedAdjointGreenProjectionCommutes (a := a) (a' := a')
    S E E' F' σ' hσ' μ C₀ J hJ
  have hJker := prepares_associatedAdjointGreenProjectionKernel (a := a')
    S E' F F' σ σ' hσ hσ' Qa J hQa hJ hQaJ
  have hgreen := prepares_associatedAdjointGreenCompositionIdentity (a := a')
    S E' F F' σ σ' hσ hσ' Qa J Green hQa hJ hGreen hGQa
  unfold HasAssociatedAdjointGreenProjectionCommutes at hforward
  unfold HasAssociatedAdjointGreenProjectionKernel at hJker
  unfold HasAssociatedAdjointGreenCompositionIdentity at hgreen
  exact ⟨LinearMap.congr_fun hforward, hJker, LinearMap.congr_fun hgreen⟩

omit [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
private theorem prepares_associatedAdjointGreenOperatorRealizations
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (J : AtlasPseudodifferentialOperator A' A' 0)
      (Green : AtlasPseudodifferentialOperator A A' (-1))
      (hJ : J.IsEquivariant IG σ' σ' hA' hA') (hGreen : Green.IsEquivariant IG σ σ' hA hA')
      (Rzero : L₀.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L₁.toAtlasBundlePresentation.SobolevSpace 0)
      (Jzero : L₁.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L₁.toAtlasBundlePresentation.SobolevSpace 0),
      (∀ u, Rzero (L₀.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L₁.toAtlasBundlePresentation.smoothToSobolev 0 (Green.toLinearMap u)) →
      (∀ u, Jzero (L₁.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L₁.toAtlasBundlePresentation.smoothToSobolev 0 (J.toLinearMap u)) →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
      letI : TopologicalSpace (TotalSpace Unit T') :=
        pullbackTensorTotalTopology πS E D'
      letI : TopologicalSpace (TotalSpace Unit U) :=
        pullbackTensorTotalTopology πS E' D
      letI : TopologicalSpace (TotalSpace Unit U') :=
        pullbackTensorTotalTopology πS E' D'
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
      let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
      let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
      let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A' σ' hA' J hJ
      let G₀ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Green hGreen
      HasAdjointGreenOperatorRealizations AU AT' AU' J₀ J₁ G₀ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' J Green hJ hGreen Rzero Jzero hRzero hJzero
  have prepareProjection₃ := prepares_associatedAdjointGreenProjectionLift (a := a')
    S E' F' σ' hσ' ν k' L₁ Jbase' b' hJbase' J hJ Jzero hJzero
  have prepareProjection₂ := prepares_associatedAdjointGreenProjectionLift (a := a)
    S E F' σ' hσ' ν k' L₁ Jbase b hJbase J hJ Jzero hJzero
  have prepareGreen := prepares_associatedAdjointGreenOperatorLift (a := a')
    S E' F F' σ σ' hσ hσ' ν k k' L₀ L₁ Jbase' b' hJbase' Green hGreen Rzero hRzero
  unfold HasAssociatedAdjointGreenProjectionLift at prepareProjection₃ prepareProjection₂
  unfold HasAssociatedAdjointGreenOperatorLift at prepareGreen
  exact ⟨prepareProjection₃, prepareProjection₂, prepareGreen⟩

private theorem prepares_associatedAdjointGreenOperatorData
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (_ : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedAdjointGreenMetricPackets S E E' F F' σ σ' hσ hσ' ρ
        μ ν hν h h' k k' Qn hQn L₀ L₁ hGreenData →
      HasAssociatedAdjointGreenOperatorDataInAtlas S E E' F F' σ σ' μ ν hν C₀ h h' k'
        A A' hA hA' Qa hQa := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa hQa e metricPacket
  let greenData := Classical.choice hGreenData
  let Green := greenData.val.1
  let J := greenData.val.2
  let hGreen := greenData.property.1
  let hJ := greenData.property.2.1
  let hQaJ := greenData.property.2.2.2.1
  let hGQa := greenData.property.2.2.2.2.1
  let residualData := greenData.property.2.2.2.2.2
  let Rzero := residualData.choose
  let hRzero := residualData.choose_spec.1
  let Jzero := residualData.choose_spec.2.choose
  let hJzero := residualData.choose_spec.2.choose_spec
  have realizations := prepares_associatedAdjointGreenOperatorRealizations
    S E E' F F' σ σ' hσ hσ' ν k k' L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
    J Green hJ hGreen Rzero Jzero hRzero hJzero
  have identities := prepares_associatedAdjointGreenOperatorIdentities
    S E E' F F' σ σ' hσ hσ' μ C₀ Qa J Green hQa hJ hGreen hQaJ hGQa
  unfold HasAssociatedAdjointGreenMetricPackets at metricPacket
  have metricLifts := metricPacket hQa e
  unfold HasAssociatedAdjointGreenKernelMetricLifts at metricLifts
  have projectionAdjoint₀ := metricLifts.1
  have projectionAdjoint₁ := metricLifts.2.1
  have coreEq : k'.toContinuousHermitianMetric.toCore = k'.toCore := rfl
  delta HasAssociatedAdjointGreenOperatorDataInAtlas
  intro _ _ _ _ _ _ _ _ _ η _ AT' AU AU' H Va'
  let sourceOperator := associatedSphereTensorVerticalOperator (a := a)
    S E A' σ' hA' A' σ' hA' J hJ
  let targetOperator := associatedSphereTensorVerticalOperator (a := a')
    S E' A' σ' hA' A' σ' hA' J hJ
  let greenOperator := associatedSphereTensorVerticalOperator (a := a')
    S E' A σ hA A' σ' hA' Green hGreen
  refine ⟨{
    J₀ := sourceOperator,
    J₁ := targetOperator,
    G₀ := greenOperator,
    realizations := ?realizations,
    projectionAdjoint₀ := ?projectionAdjoint₀,
    projectionAdjoint₁ := ?projectionAdjoint₁,
    identities := ?identities
  }⟩
  case realizations => with_reducible_and_instances exact realizations
  case projectionAdjoint₀ =>
    intro l hl hp
    rw [← coreEq] at hp
    with_reducible_and_instances exact projectionAdjoint₀ l hl hp
  case projectionAdjoint₁ =>
    intro l hl hp
    rw [← coreEq] at hp
    with_reducible_and_instances exact projectionAdjoint₁ l hl hp
  case identities => with_reducible_and_instances exact identities

private theorem prepares_associated_adjointGreenData_of_coefficientComparison
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasPreparedAdjointGreenData S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasPreparedAdjointGreenData
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  have core : HasAssociatedAdjointGreenCoreDataInAtlas S E E' F F' σ σ' ρ
      μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e :=
    prepares_associatedAdjointGreenCorePackets S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ hC h h' k k' hk hk' Qn hQng hV₀Data hV₁Data e hAdjointData
  have metricPacket := prepares_associatedAdjointGreenMetricPackets S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν h h' k k' Qn hQn L₀ L₁ hGreenData
  have operatorData : HasAssociatedAdjointGreenOperatorDataInAtlas S E E' F F' σ σ'
      μ ν hν C₀ h h' k' A A' hA hA' Qa hQa :=
    prepares_associatedAdjointGreenOperatorData S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQn hQng L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
      hGreenData e metricPacket
  unfold HasAssociatedAdjointGreenMetricPackets at metricPacket
  have metricLifts := metricPacket hQa e
  unfold HasAssociatedAdjointGreenKernelMetricLifts at metricLifts
  have evaluationData := metricLifts.2.2
  delta HasAssociatedAdjointGreenDataInAtlas
  intro _ _ _ _ _ _ _ _ _ _ _ _ η _ AT AT' AU AU' AC AC' H V V' Va Va' Pc
  refine ⟨{
    toAdjointGreenCoreData := ?core,
    toAdjointGreenEvaluationData := ?evaluation,
    toAdjointGreenOperatorData := ?operators
  }⟩
  case core =>
    unfold HasAssociatedAdjointGreenCoreDataInAtlas at core
    exact Classical.choice core
  case evaluation => exact Classical.choice evaluationData
  case operators =>
    unfold HasAssociatedAdjointGreenOperatorDataInAtlas at operatorData
    exact Classical.choice operatorData


private theorem exists_associated_adjointGreenKernelRealization_of_coefficientComparison
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasPreparedAdjointGreenCoefficientComparison S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  have prepared := prepares_associated_adjointGreenData_of_coefficientComparison
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData
  delta HasPreparedAdjointGreenCoefficientComparison
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e hAdjointData
  exact associatedAdjointGreenKernelRealizationInAtlas_of_data S E E' F F' σ σ' ρ
    μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e (prepared e hAdjointData)

private theorem exists_associated_adjointGreenKernelRealization_of_data
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hV₀Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h.toCore)
    (hV₁Data : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ' hσ hσ'
      k k' μ ν hν Qn h'.toCore)
    (hGreenData : HasEquivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' ν
      (Qn.metricFormalAdjoint k k') L₁ L₀
      ((Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn)) :
    HasAssociatedAdjointGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  delta HasAssociatedAdjointGreenKernelRealization
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa e he
  have hAdjointData := C₀.exists_associated_coefficientMetricAdjoint
    S E E' A' σ' hA' A σ hA ρ h h' ν hν
    k'.toContinuousHermitianMetric k'.isSmoothHermitianMetric_nativeAtlas Q hQ Qa hQa e he
  exact exists_associated_adjointGreenKernelRealization_of_coefficientComparison
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData e hAdjointData


/-- Actual Green maps identify the original reverse joint kernel and give closed range. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_adjointGreenKernelRealization
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    HasAssociatedAdjointGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k k' hk hk' Qn hQng := by
  classical
  -- Obtain vertical integral adjunction and ellipticity of the native sphere adjoint.
  have hV₀Data := associatedSphereTensorNativeVertical_integral_adjoint (a := a)
    S E F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Qn hQng h.toCore
  have hV₁Data := associatedSphereTensorNativeVertical_integral_adjoint (a := a')
    S E' F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Qn hQng h'.toCore
  let Qna := Qn.metricFormalAdjoint k k'
  have hQna : Qna.IsElliptic := (Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn
  have hQnag : Qna.IsEquivariant IG σ' σ hσ' hσ :=
    Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng
  have hGreenData := Qna.exists_equivariantGreenAtlasData IG F' F σ' σ hσ' hσ k' k
    hk' hk ν hν hQnag L₁ L₀ hQna
  exact exists_associated_adjointGreenKernelRealization_of_data
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ hC h h' k k' hk hk' Qn hQn hQng
    L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hV₀Data hV₁Data hGreenData

end AtiyahSinger
