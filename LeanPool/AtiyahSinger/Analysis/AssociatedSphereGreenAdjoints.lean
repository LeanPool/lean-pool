/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenFrames
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorBaseExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorBaseSections
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalAdjoint
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalOperator
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricPseudodifferentialAdjoint
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductDensity

/-!
# Horizontal and vertical adjoints in the associated-sphere Green comparison
-/

@[expose] public noncomputable section

section AuxiliaryGreenTypes

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate
attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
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
local notation "E" => s.baseSource
local notation "E'" => s.baseTarget
local notation "F" => s.fiberSource
local notation "F'" => s.fiberTarget
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "h" => s.baseSourceMetric
local notation "h'" => s.baseTargetMetric
local notation "k" => s.fiberSourceMetric
local notation "k'" => s.fiberTargetMetric
local notation "ν" => s.fiberMeasure
local notation "C" => s.localization
local notation "Q" => s.fiberOperator
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth
local notation "hQ" => s.fiberOperator_equivariant
local notation "hQell" => s.fiberOperator_elliptic
/-! The local instances are the same canonical models used in the original core call. -/
local instance : IsSmoothPositiveMeasure (n := r) ν := s.fiberMeasure_smooth
local instance : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The native model topology on the source bundle over the base. -/
local instance associatedSphereGreenAdjointsBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The native model topology on the target bundle over the base. -/
local instance associatedSphereGreenAdjointsBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The native model topology on the source bundle over the sphere. -/
local instance associatedSphereGreenAdjointsSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The native model topology on the target bundle over the sphere. -/
local instance associatedSphereGreenAdjointsSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
local instance : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
local instance : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
local instance : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
local instance : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
local instance (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
local instance (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
local instance (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
local instance (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint k k')
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z
/-- The tensor topology on the associated source-source corner. -/
local instance associatedSphereGreenAdjointsSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor topology on the associated target-source corner. -/
local instance associatedSphereGreenAdjointsTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor topology on the associated source-target corner. -/
local instance associatedSphereGreenAdjointsSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor topology on the associated target-target corner. -/
local instance associatedSphereGreenAdjointsTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D'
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

-- These terms use the atlas and measure supplied by the current seed.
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

/-- The local reverse horizontal formula on the original even sphere summand. -/
def AssociatedSphereHorizontalPieceAdjoint₀Formula
    (cutoff : Fin s.localization.size → B → ℝ)
    (cutoff_smooth : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (cutoff i))
    (cutoff_support : ∀ i, tsupport (cutoff i) ⊆
      (S.trivialization (s.localization.center i)).baseSet)
    (adjoint : sphereContext%[Fin s.localization.size → (A₁₀).smoothSections →ₗ[ℂ]
      (A₀₀).smoothSections]) : Prop :=
  sphereContext%[HasHorizontalAdjointCoordinates S s.baseSource.Fiber A σ
    s.baseTarget.Fiber s.localization h h' hA cutoff cutoff_smooth cutoff_support adjoint]

/-- The local reverse horizontal formula on the original odd sphere summand. -/
def AssociatedSphereHorizontalPieceAdjoint₁Formula
    (cutoff : Fin s.localization.size → B → ℝ)
    (cutoff_smooth : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (cutoff i))
    (cutoff_support : ∀ i, tsupport (cutoff i) ⊆
      (S.trivialization (s.localization.center i)).baseSet)
    (adjoint : sphereContext%[Fin s.localization.size → (A₁₁).smoothSections →ₗ[ℂ]
      (A₀₁).smoothSections]) : Prop :=
  sphereContext%[HasHorizontalAdjointCoordinates S s.baseSource.Fiber A' σ'
    s.baseTarget.Fiber s.localization h h' hA' cutoff cutoff_smooth cutoff_support adjoint]

/-- The integral pairing for the original even horizontal corner. -/
def AssociatedSphereHorizontalAdjoint₀Pairing
    (sourceMetric : sphereContext%[ContinuousHermitianMetric T])
    (targetMetric : sphereContext%[ContinuousHermitianMetric U])
    (adjoint : sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections]) : Prop :=
  sphereContext%[
    ∀ u v, (∫ z, (targetMetric.toCore z).inner ((H₀ u).val z) (v.val z) ∂η) =
      ∫ z, (sourceMetric.toCore z).inner (u.val z) ((adjoint v).val z) ∂η]

/-- The integral pairing for the original odd horizontal corner. -/
def AssociatedSphereHorizontalAdjoint₁Pairing
    (sourceMetric : sphereContext%[ContinuousHermitianMetric T'])
    (targetMetric : sphereContext%[ContinuousHermitianMetric U'])
    (adjoint : sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections]) : Prop :=
  sphereContext%[
    ∀ u v, (∫ z, (targetMetric.toCore z).inner ((H₁ u).val z) (v.val z) ∂η) =
      ∫ z, (sourceMetric.toCore z).inner (u.val z) ((adjoint v).val z) ∂η]

/-- The horizontal adjoint on the original even fiber summand. -/
structure AssociatedSphereHorizontalAdjoint₀ extends
    AssociatedSphereGreenFrame₀₀ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s,
    AssociatedSphereGreenFrame₁₀ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s where
  /-- The actual base cutoff used for the exact horizontal adjoint. -/
  baseAdjointCutoff₀ : Fin s.localization.size → B → ℝ
  /-- Smoothness of the selected adjoint cutoff. -/
  baseAdjointCutoff₀_smooth : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (baseAdjointCutoff₀ i)
  /-- Subordination to the same principal trivialization. -/
  baseAdjointCutoff₀_support : ∀ i, tsupport (baseAdjointCutoff₀ i) ⊆
    (S.trivialization (s.localization.center i)).baseSet
  /-- The cutoff is one over the chart pullback of both original spatial cutoff supports. -/
  baseAdjointCutoff₀_one : ∀ i, ∀ x ∈ (s.localization.piece i).chart.symm ''
      (tsupport (s.localization.piece i).input.cutoff ∪ tsupport (s.localization.piece
        i).output.cutoff),
      baseAdjointCutoff₀ i x = 1
  /-- The original finite family of reverse horizontal pieces. -/
  horizontalPieceAdjoint₀ :
    sphereContext%[Fin s.localization.size → (A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections]
  /-- Exact formula, not just existence of an arbitrary formal adjoint. -/
  horizontalPieceAdjoint₀_formula :
    AssociatedSphereHorizontalPieceAdjoint₀Formula s baseAdjointCutoff₀ baseAdjointCutoff₀_smooth
      baseAdjointCutoff₀_support horizontalPieceAdjoint₀
  /-- The actual full reverse horizontal map. -/
  horizontalAdjoint₀ : sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections]
  /-- The full reverse map is the sum of these same pieces. -/
  horizontalAdjoint₀_sum : horizontalAdjoint₀ = ∑ i, horizontalPieceAdjoint₀ i
  /-- Integral adjunction for the actual horizontal corner pair. -/
  horizontal₀_adjoint :
    AssociatedSphereHorizontalAdjoint₀Pairing s atlasMetric₀₀ atlasMetric₁₀ horizontalAdjoint₀

/-- The horizontal adjoint on the original odd fiber summand. -/
structure AssociatedSphereHorizontalAdjoint₁ extends
    AssociatedSphereGreenFrame₀₁ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s,
    AssociatedSphereGreenFrame₁₁ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s where
  /-- The actual base cutoff used for the exact horizontal adjoint. -/
  baseAdjointCutoff₁ : Fin s.localization.size → B → ℝ
  /-- Smoothness of the selected adjoint cutoff. -/
  baseAdjointCutoff₁_smooth : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (baseAdjointCutoff₁ i)
  /-- Subordination to the same principal trivialization. -/
  baseAdjointCutoff₁_support : ∀ i, tsupport (baseAdjointCutoff₁ i) ⊆
    (S.trivialization (s.localization.center i)).baseSet
  /-- The cutoff is one over the chart pullback of both original spatial cutoff supports. -/
  baseAdjointCutoff₁_one : ∀ i, ∀ x ∈ (s.localization.piece i).chart.symm ''
      (tsupport (s.localization.piece i).input.cutoff ∪ tsupport (s.localization.piece
        i).output.cutoff),
      baseAdjointCutoff₁ i x = 1
  /-- The original finite family of reverse horizontal pieces. -/
  horizontalPieceAdjoint₁ :
    sphereContext%[Fin s.localization.size → (A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections]
  /-- Exact formula, not just existence of an arbitrary formal adjoint. -/
  horizontalPieceAdjoint₁_formula :
    AssociatedSphereHorizontalPieceAdjoint₁Formula s baseAdjointCutoff₁ baseAdjointCutoff₁_smooth
      baseAdjointCutoff₁_support horizontalPieceAdjoint₁
  /-- The actual full reverse horizontal map. -/
  horizontalAdjoint₁ : sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections]
  /-- The full reverse map is the sum of these same pieces. -/
  horizontalAdjoint₁_sum : horizontalAdjoint₁ = ∑ i, horizontalPieceAdjoint₁ i
  /-- Integral adjunction for the actual horizontal corner pair. -/
  horizontal₁_adjoint :
    AssociatedSphereHorizontalAdjoint₁Pairing s atlasMetric₀₁ atlasMetric₁₁ horizontalAdjoint₁

/-- The integral pairing for the vertical operator on the source base bundle. -/
def AssociatedSphereVerticalAdjoint₀Pairing
    (sourceMetric : sphereContext%[ContinuousHermitianMetric T])
    (targetMetric : sphereContext%[ContinuousHermitianMetric T'])
    (forwardEquivariant : sphereContext%[(QA).IsEquivariant IG σ σ' hA hA'])
    (adjointEquivariant : sphereContext%[(JA).IsEquivariant IG σ' σ hA' hA]) : Prop :=
  sphereContext%[
    let V := associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
      S s.baseSource.Fiber A σ hA A' σ' hA' QA forwardEquivariant
    let Va := associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
      S s.baseSource.Fiber A' σ' hA' A σ hA JA adjointEquivariant
    ∀ u v, (∫ z, (targetMetric.toCore z).inner ((V u).val z) (v.val z) ∂η) =
      ∫ z, (sourceMetric.toCore z).inner (u.val z) ((Va v).val z) ∂η]

/-- The integral pairing for the vertical operator on the target base bundle. -/
def AssociatedSphereVerticalAdjoint₁Pairing
    (sourceMetric : sphereContext%[ContinuousHermitianMetric U])
    (targetMetric : sphereContext%[ContinuousHermitianMetric U'])
    (forwardEquivariant : sphereContext%[(QA).IsEquivariant IG σ σ' hA hA'])
    (adjointEquivariant : sphereContext%[(JA).IsEquivariant IG σ' σ hA' hA]) : Prop :=
  sphereContext%[
    let V := associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
      S s.baseTarget.Fiber A σ hA A' σ' hA' QA forwardEquivariant
    let Va := associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
      S s.baseTarget.Fiber A' σ' hA' A σ hA JA adjointEquivariant
    ∀ u v, (∫ z, (targetMetric.toCore z).inner ((V u).val z) (v.val z) ∂η) =
      ∫ z, (sourceMetric.toCore z).inner (u.val z) ((Va v).val z) ∂η]

/-- The original horizontal and vertical adjoints on the four selected frames. -/
structure AssociatedSphereGreenAdjoints extends
    AssociatedSphereFiberAtlasActions (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s,
    AssociatedSphereHorizontalAdjoint₀ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s,
    AssociatedSphereHorizontalAdjoint₁ (n := n) (r := r) (S := S) (μ := μ) (u := u) (v := v) s where
  /-- Integral adjunction for the original full vertical operator and literal adjoint. -/
  vertical₀_adjoint :
    AssociatedSphereVerticalAdjoint₀Pairing s atlasMetric₀₀ atlasMetric₀₁
      fiberAtlasOperator_equivariant fiberAtlasAdjoint_equivariant
  /-- Integral adjunction for the original full vertical operator and literal adjoint. -/
  vertical₁_adjoint :
    AssociatedSphereVerticalAdjoint₁Pairing s atlasMetric₁₀ atlasMetric₁₁
      fiberAtlasOperator_equivariant fiberAtlasAdjoint_equivariant

end AtiyahSinger

end AuxiliaryGreenTypes
