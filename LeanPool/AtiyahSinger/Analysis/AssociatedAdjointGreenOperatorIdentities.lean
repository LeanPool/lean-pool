/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCoefficientEllipticity
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalVerticalCommutation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalGreenIdentity

/-!
# Identities for the associated Green operators

The kernel projection and Green operator for the native adjoint induce the
commutation, kernel, and Green identities on the prescribed tensor bundles.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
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

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

/-- The lifted fiber projection commutes with a prescribed horizontal operator. -/
def HasAssociatedAdjointGreenProjectionCommutes
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    ∀ (J : AtlasPseudodifferentialOperator A A 0)
      (_hJ : J.IsEquivariant IG σ σ hA hA), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A hA J hJ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let H := C₀.horizontalLift S E A σ E' hA
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A σ hA J hJ
  let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A σ hA J hJ
  exact J₁.comp H = H.comp J₀

/-- The same fiber projection commutes with the original horizontal lift. -/
theorem prepares_associatedAdjointGreenProjectionCommutes
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    ∀ (J : AtlasPseudodifferentialOperator A A 0) (hJ : J.IsEquivariant IG σ σ hA hA),
      HasAssociatedAdjointGreenProjectionCommutes (a := a) (a' := a') S E E' F σ hσ μ C₀ J hJ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A hA J hJ
  exact C₀.horizontalLift_vertical_commute S E A σ hA A σ hA E' J hJ

/-- The lifted projection has values in the lifted adjoint kernel. -/
def HasAssociatedAdjointGreenProjectionKernel :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1) (J : AtlasPseudodifferentialOperator A' A' 0)
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA) (_hJ : J.IsEquivariant IG σ' σ' hA' hA'), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J hQa hJ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
  exact ∀ w, J₀ w ∈ Va.ker

omit [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- Kernel inclusion for the actual fiber projection transfers to the associated bundle. -/
theorem prepares_associatedAdjointGreenProjectionKernel :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Qa : AtlasPseudodifferentialOperator A' A 1) (J : AtlasPseudodifferentialOperator A' A' 0)
      (hQa : Qa.IsEquivariant IG σ' σ hA' hA) (hJ : J.IsEquivariant IG σ' σ' hA' hA'),
      Qa.toLinearMap.comp J.toLinearMap = 0 →
      HasAssociatedAdjointGreenProjectionKernel (a := a) S E F F' σ σ' hσ hσ' Qa J hQa hJ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J hQa hJ hQaJ
  exact associatedSphereTensorVerticalOperator_mem_ker (a := a)
    S E A' σ' hA' A σ hA Qa J hQa hJ hQaJ

/-- The lifted Green and projection operators satisfy the full composition identity. -/
def HasAssociatedAdjointGreenCompositionIdentity :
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
      (_hQa : Qa.IsEquivariant IG σ' σ hA' hA) (_hJ : J.IsEquivariant IG σ' σ' hA' hA')
      (_hGreen : Green.IsEquivariant IG σ σ' hA hA'), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J Green hQa hJ hGreen
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let G₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Green hGreen
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A' σ' hA' J hJ
  exact G₀.comp Va = LinearMap.id - J₀

omit [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
/-- The original Green composition identity transfers to the associated bundle. -/
theorem prepares_associatedAdjointGreenCompositionIdentity :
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
      Green.toLinearMap.comp Qa.toLinearMap = LinearMap.id - J.toLinearMap →
      HasAssociatedAdjointGreenCompositionIdentity (a := a) S E F F' σ σ' hσ hσ'
        Qa J Green hQa hJ hGreen := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Qa J Green hQa hJ hGreen hGQa
  exact associatedSphereTensorVerticalOperator_comp_eq_id_sub (a := a)
    S E A' σ' hA' A σ hA Qa Green J hQa hGreen hJ hGQa

end AtiyahSinger
