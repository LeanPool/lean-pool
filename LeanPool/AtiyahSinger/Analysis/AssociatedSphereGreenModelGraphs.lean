/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRangeTransfer

/-!
# Graded graph comparisons on the prescribed native models

The native metric bundles and their inclusions are fixed before the graded
graph comparisons. Equalities of the chosen bundles and heterogeneous
equalities of the corresponding maps transport the original graph data.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section GreenProduction

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere continuousSMul_orthogonalSphereCotangent
  lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} {S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection}
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle
variable
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  {u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B))}
  {v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r))}
  (s : AssociatedSpherePositiveSeed S μ u v)
local notation "F" => s.fiberSource
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "ν" => s.fiberMeasure
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z

local macro "η" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  `(letI : IsFiniteMeasure $measure :=
      isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
    associatedProductMeasure ($principal).toIsPrincipalBundle $measure
      ($seed).fiberMeasure ($seed).fiberMeasure_invariant)
local notation "A₀₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A σ hA
local notation "A₁₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A σ hA
local notation "A₀₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A' σ' hA'
local notation "A₁₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A' σ' hA'
local notation "H₀" => s.localization.horizontalLift S s.baseSource.Fiber A σ s.baseTarget.Fiber hA
local notation "H₁" =>
  s.localization.horizontalLift S s.baseSource.Fiber A' σ' s.baseTarget.Fiber hA'

/-! The local instances are the same canonical models used in the original core call. -/
/-- The original smooth positive sphere measure. -/
local instance greenGraphModelSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenGraphModelSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenGraphModelBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenGraphModelBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenGraphModelSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenGraphModelSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenGraphModelBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenGraphModelBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenGraphModelSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenGraphModelSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenGraphModelBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenGraphModelBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenGraphModelSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenGraphModelSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenGraphModelSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenGraphModelTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenGraphModelSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenGraphModelTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D'
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  `(letI : IsFiniteMeasure $measure :=
     isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
   letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace $principal
   letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold $principal
   letI : ChartedSpace Enr Z :=
     linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n :=
       $baseDimension) (m := $sphereDimension)).symm Z
   letI : IsManifold (𝓡 ($baseDimension + $sphereDimension)) ∞ Z :=
     isManifold_linearModelChartedSpace
       (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := $baseDimension) (m :=
         $sphereDimension)).symm Z
   letI : IsSmoothPositiveMeasure (n := $baseDimension + $sphereDimension) η :=
     isSmoothPositiveMeasure_associatedProductMeasure $principal $measure ν
       ($seed).fiberMeasure_invariant
   $t)


/-- The linear maps from smooth sections into a prescribed native metric completion. -/
def AssociatedSphereGreenModelInclusionType (model : AssociatedSphereNativeMetricBundle s)
    (Smooth : Type*) [AddCommGroup Smooth] [Module ℂ Smooth] : Type _ :=
  sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin model.1.rank)) model.1.Fiber
    Smooth →ₗ[ℂ] model.2.L2SectionSpace η]

/-- The four metric inclusions and the signed pair over prescribed native bundles. -/
structure AssociatedSphereGreenModelMaps
    (source₀ source₁ target₀ target₁ : AssociatedSphereNativeMetricBundle s)
    (S₀₀ S₁₀ S₀₁ S₁₁ : Type*)
    [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
    [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁] where
  /-- The metric inclusion of corner ₀₀. -/
  inclusion₀₀ : AssociatedSphereGreenModelInclusionType s source₀ S₀₀
  /-- The metric inclusion of corner ₁₀. -/
  inclusion₁₀ : AssociatedSphereGreenModelInclusionType s target₀ S₁₀
  /-- The metric inclusion of corner ₀₁. -/
  inclusion₀₁ : AssociatedSphereGreenModelInclusionType s target₁ S₀₁
  /-- The metric inclusion of corner ₁₁. -/
  inclusion₁₁ : AssociatedSphereGreenModelInclusionType s source₁ S₁₁
  /-- The original signed graded operator. -/
  graded : associatedSphereGreenGradedOperatorType s source₀ source₁ target₀ target₁
  /-- The original signed reverse operator. -/
  adjoint : associatedSphereGreenGradedOperatorType s target₀ target₁ source₀ source₁

section AbstractMaps

variable {S₀₀ S₁₀ S₀₁ S₁₁ : Type*}
  [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
  [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
  {source₀ source₁ target₀ target₁ : AssociatedSphereNativeMetricBundle s}

/-- The existing native graph comparisons on the explicitly supplied metric models and maps. -/
def AssociatedSphereGreenModelGraphs
    (maps : AssociatedSphereGreenModelMaps s source₀ source₁ target₀ target₁ S₀₀ S₁₀ S₀₁ S₁₁)
    (horizontal₀ : S₀₀ →ₗ[ℂ] S₁₀) (horizontal₁ : S₀₁ →ₗ[ℂ] S₁₁)
    (V₀ : S₀₀ →ₗ[ℂ] S₀₁) (V₁ : S₁₀ →ₗ[ℂ] S₁₁)
    (horizontalAdjoint₀ : S₁₀ →ₗ[ℂ] S₀₀) (horizontalAdjoint₁ : S₁₁ →ₗ[ℂ] S₀₁)
    (V₀a : S₀₁ →ₗ[ℂ] S₀₀) (V₁a : S₁₁ →ₗ[ℂ] S₁₀) (finish : Prop) : Prop := by
  let i₀₀ : AssociatedSphereGreenModelInclusionType s source₀ S₀₀ := maps.inclusion₀₀
  let i₁₀ : AssociatedSphereGreenModelInclusionType s target₀ S₁₀ := maps.inclusion₁₀
  let i₀₁ : AssociatedSphereGreenModelInclusionType s target₁ S₀₁ := maps.inclusion₀₁
  let i₁₁ : AssociatedSphereGreenModelInclusionType s source₁ S₁₁ := maps.inclusion₁₁
  let graded : associatedSphereGreenGradedOperatorType s source₀ source₁ target₀ target₁ :=
    maps.graded
  let adjoint : associatedSphereGreenGradedOperatorType s target₀ target₁ source₀ source₁ :=
    maps.adjoint
  delta AssociatedSphereGreenModelInclusionType at i₀₀ i₁₀ i₀₁ i₁₁
  delta associatedSphereGreenGradedOperatorType at graded adjoint
  exact sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin source₀.1.rank)) source₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin source₁.1.rank)) source₁.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₀.1.rank)) target₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₁.1.rank)) target₁.1.Fiber
    HasNativeGradedGreenGraphs i₀₀ i₁₀ i₀₁ i₁₁ horizontal₀ horizontal₁ V₀ V₁
      horizontalAdjoint₀ horizontalAdjoint₁ V₀a V₁a graded adjoint finish]

/-- Equality of the four models and six maps identifies their dependent map records. -/
theorem associatedSphereGreenModelMaps_heq
    {nextSource₀ nextSource₁ nextTarget₀ nextTarget₁ : AssociatedSphereNativeMetricBundle s}
    (hs₀ : source₀ = nextSource₀) (hs₁ : source₁ = nextSource₁)
    (ht₀ : target₀ = nextTarget₀) (ht₁ : target₁ = nextTarget₁)
    (maps : AssociatedSphereGreenModelMaps s source₀ source₁ target₀ target₁ S₀₀ S₁₀ S₀₁ S₁₁)
    (next : AssociatedSphereGreenModelMaps s nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
      S₀₀ S₁₀ S₀₁ S₁₁)
    (hi₀₀ : HEq maps.inclusion₀₀ next.inclusion₀₀)
    (hi₁₀ : HEq maps.inclusion₁₀ next.inclusion₁₀)
    (hi₀₁ : HEq maps.inclusion₀₁ next.inclusion₀₁)
    (hi₁₁ : HEq maps.inclusion₁₁ next.inclusion₁₁)
    (hgraded : HEq maps.graded next.graded) (hadjoint : HEq maps.adjoint next.adjoint) :
    HEq maps next := by
  subst nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
  cases maps
  cases next
  cases hi₀₀
  cases hi₁₀
  cases hi₀₁
  cases hi₁₁
  cases hgraded
  cases hadjoint
  rfl

/-- Transfer graph comparisons along equalities of the models and their maps. -/
theorem associatedSphereGreenModelGraphs_congr
    {nextSource₀ nextSource₁ nextTarget₀ nextTarget₁ : AssociatedSphereNativeMetricBundle s}
    (hs₀ : source₀ = nextSource₀) (hs₁ : source₁ = nextSource₁)
    (ht₀ : target₀ = nextTarget₀) (ht₁ : target₁ = nextTarget₁)
    {maps : AssociatedSphereGreenModelMaps s source₀ source₁ target₀ target₁ S₀₀ S₁₀ S₀₁ S₁₁}
    {next : AssociatedSphereGreenModelMaps s nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
      S₀₀ S₁₀ S₀₁ S₁₁}
    (mapsEq : HEq maps next)
    {horizontal₀ : S₀₀ →ₗ[ℂ] S₁₀} {horizontal₁ : S₀₁ →ₗ[ℂ] S₁₁}
    {V₀ : S₀₀ →ₗ[ℂ] S₀₁} {V₁ : S₁₀ →ₗ[ℂ] S₁₁}
    {horizontalAdjoint₀ : S₁₀ →ₗ[ℂ] S₀₀} {horizontalAdjoint₁ : S₁₁ →ₗ[ℂ] S₀₁}
    {V₀a : S₀₁ →ₗ[ℂ] S₀₀} {V₁a : S₁₁ →ₗ[ℂ] S₁₀} {finish : Prop}
    (graphs : AssociatedSphereGreenModelGraphs s maps horizontal₀ horizontal₁ V₀ V₁
      horizontalAdjoint₀ horizontalAdjoint₁ V₀a V₁a finish) :
    AssociatedSphereGreenModelGraphs s next horizontal₀ horizontal₁ V₀ V₁
      horizontalAdjoint₀ horizontalAdjoint₁ V₀a V₁a finish := by
  subst nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
  have h := eq_of_heq mapsEq
  subst next
  exact graphs

end AbstractMaps

/-- The metric inclusions and signed operators of an abstract recorded Green pair. -/
def associatedSphereGreenPairModelMaps (pair : AssociatedSphereGreenPair s) :
    sphereContext%[AssociatedSphereGreenModelMaps s
      (associatedSphereGreenAdjointsModel₀₀ s pair.toAssociatedSphereGreenAdjoints)
      (associatedSphereGreenAdjointsModel₁₁ s pair.toAssociatedSphereGreenAdjoints)
      (associatedSphereGreenAdjointsModel₁₀ s pair.toAssociatedSphereGreenAdjoints)
      (associatedSphereGreenAdjointsModel₀₁ s pair.toAssociatedSphereGreenAdjoints)
      (A₀₀).smoothSections (A₁₀).smoothSections (A₀₁).smoothSections (A₁₁).smoothSections] :=
  sphereContext%[⟨pair.inclusion₀₀, pair.inclusion₁₀, pair.inclusion₀₁, pair.inclusion₁₁,
    pair.graded, pair.gradedAdjoint⟩]

/-- The model-map graph property agrees with the prescribed graph property of an abstract pair. -/
theorem associatedSphereGreenPairModelGraphs (pair : AssociatedSphereGreenPair s)
    (finish : Prop) :
    sphereContext%[AssociatedSphereGreenModelGraphs s (associatedSphereGreenPairModelMaps s pair)
      H₀ H₁ pair.vertical₀ pair.vertical₁ pair.horizontalAdjoint₀ pair.horizontalAdjoint₁
      pair.verticalAdjoint₀ pair.verticalAdjoint₁ finish] ↔
      AssociatedSphereGreenGraphsWith s pair finish := by
  delta AssociatedSphereGreenModelGraphs AssociatedSphereGreenGraphsWith
    associatedSphereGreenPairModelMaps AssociatedSphereGreenModelInclusionType
    associatedSphereGreenGradedOperatorType
    associatedSphereGreenAdjointsModel₀₀ associatedSphereGreenAdjointsModel₁₀
    associatedSphereGreenAdjointsModel₀₁ associatedSphereGreenAdjointsModel₁₁
  dsimp only
  rfl

section SmoothMaps

variable {S₀₀ S₁₀ S₀₁ S₁₁ : Type*}
  [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
  [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
  {source₀ source₁ target₀ target₁ : AssociatedSphereNativeMetricBundle s}
  {maps : AssociatedSphereGreenModelMaps s source₀ source₁ target₀ target₁ S₀₀ S₁₀ S₀₁ S₁₁}
  {horizontal₀ : S₀₀ →ₗ[ℂ] S₁₀} {horizontal₁ : S₀₁ →ₗ[ℂ] S₁₁}
  {V₀ nextV₀ : S₀₀ →ₗ[ℂ] S₀₁} {V₁ nextV₁ : S₁₀ →ₗ[ℂ] S₁₁}
  {horizontalAdjoint₀ nextHorizontalAdjoint₀ : S₁₀ →ₗ[ℂ] S₀₀}
  {horizontalAdjoint₁ nextHorizontalAdjoint₁ : S₁₁ →ₗ[ℂ] S₀₁}
  {V₀a nextV₀a : S₀₁ →ₗ[ℂ] S₀₀} {V₁a nextV₁a : S₁₁ →ₗ[ℂ] S₁₀} {finish : Prop}

/-- The native graph property is preserved by equality of its smooth block maps. -/
theorem associatedSphereGreenModelGraphs_smooth_congr
    (vertical₀Eq : V₀ = nextV₀) (vertical₁Eq : V₁ = nextV₁)
    (horizontalAdjoint₀Eq : horizontalAdjoint₀ = nextHorizontalAdjoint₀)
    (horizontalAdjoint₁Eq : horizontalAdjoint₁ = nextHorizontalAdjoint₁)
    (verticalAdjoint₀Eq : V₀a = nextV₀a) (verticalAdjoint₁Eq : V₁a = nextV₁a)
    (graphs : AssociatedSphereGreenModelGraphs s maps horizontal₀ horizontal₁ V₀ V₁
      horizontalAdjoint₀ horizontalAdjoint₁ V₀a V₁a finish) :
    AssociatedSphereGreenModelGraphs s maps horizontal₀ horizontal₁ nextV₀ nextV₁
      nextHorizontalAdjoint₀ nextHorizontalAdjoint₁ nextV₀a nextV₁a finish := by
  subst nextV₀ nextV₁ nextHorizontalAdjoint₀ nextHorizontalAdjoint₁ nextV₀a nextV₁a
  exact graphs

end SmoothMaps

end GreenProduction

end AtiyahSinger
