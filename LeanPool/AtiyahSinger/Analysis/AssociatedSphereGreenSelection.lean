/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffFactorsHomogeneous
public import LeanPool.AtiyahSinger.Analysis.AssociatedExactAdjointLocalization
public import LeanPool.AtiyahSinger.Analysis.AssociatedJointReverseBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCommonBasePartition
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCutoffSymbolIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGradedIndexCore
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexInputs
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalNativeRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorResidualSmoothing
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSobolevExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AtlasHomogeneousSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePairedLimit
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.AtlasQuantization
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolCovariance
public import LeanPool.AtiyahSinger.Analysis.EquivariantPseudodifferentialOperator
public import LeanPool.AtiyahSinger.Analysis.FiniteRegularizationNormBounds
public import LeanPool.AtiyahSinger.Analysis.FullSymbolParametrix
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricPseudodifferentialAdjoint
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricSymbol
public import LeanPool.AtiyahSinger.Analysis.LinearModelAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationIndex
public import LeanPool.AtiyahSinger.Analysis.NativeGradedSobolevCoordinates
public import LeanPool.AtiyahSinger.Analysis.NativeGradedTensorFamily
public import LeanPool.AtiyahSinger.Analysis.SobolevAdjointCoordinateIndex
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePresentationFrame
public import Mathlib.Analysis.SpecificLimits.Basic
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexSeed
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenAdjoints
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGradedIndexCore

/-!
# The associated-sphere Green comparison data

The original smooth section, Sobolev, and kernel coordinates used by the Green comparison.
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
/-- The closed signed pair, its smooth crossing identities, and its index consequence. -/
def HasNativeGradedGreenSpec {S₀₀ S₁₀ S₀₁ S₁₁ X₀ X₁ Y₀ Y₁ : Type*}
    [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
    [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁]
    (i₀₀ : S₀₀ →ₗ[ℂ] X₀) (i₁₀ : S₁₀ →ₗ[ℂ] Y₀)
    (i₀₁ : S₀₁ →ₗ[ℂ] Y₁) (i₁₁ : S₁₁ →ₗ[ℂ] X₁)
    (H₀ : S₀₀ →ₗ[ℂ] S₁₀) (H₁ : S₀₁ →ₗ[ℂ] S₁₁)
    (V₀ : S₀₀ →ₗ[ℂ] S₀₁) (V₁ : S₁₀ →ₗ[ℂ] S₁₁)
    (H₀a : S₁₀ →ₗ[ℂ] S₀₀) (H₁a : S₁₁ →ₗ[ℂ] S₀₁)
    (V₀a : S₀₁ →ₗ[ℂ] S₀₀) (V₁a : S₁₁ →ₗ[ℂ] S₁₀)
    (graded : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁))
    (gradedAdjoint : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁))
    (finish : Prop) : Prop :=
  HasNativeGradedGreenGraphs i₀₀ i₁₀ i₀₁ i₁₁ H₀ H₁ V₀ V₁ H₀a H₁a V₀a V₁a
    graded gradedAdjoint
    (HasNativeGradedGreenRangeData graded gradedAdjoint finish)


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
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenSelectionBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenSelectionBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenSelectionSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenSelectionSphereTargetTopology :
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
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenSelectionSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenSelectionTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenSelectionSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenSelectionTargetTargetCornerTopology :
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

/-- The original coefficient-index formula at the specified graded index. -/
def AssociatedSphereGreenIndexFormula (gradedIndex : ℤ) : Prop :=
  sphereContext%[AssociatedSphereCoefficientIndexFormula S (E).Fiber F F' σ σ' hσ hσ'
    (E').Fiber s.localization ν Q hQell hQ gradedIndex]

/-- The selected signed pair on the four native Hilbert spaces. -/
structure AssociatedSphereGreenPair extends AssociatedSphereGreenAdjoints s where
  /-- The selected signed graded Green operator. -/
  graded :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₀₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₁₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₀₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₁₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
      WithLp 2
        (nativeMetric₀₀.L2SectionSpace η × nativeMetric₁₁.L2SectionSpace η) →ₗ.[ℂ]
        WithLp 2 (nativeMetric₁₀.L2SectionSpace η × nativeMetric₀₁.L2SectionSpace η)]
  /-- Its selected formal adjoint, on the same two Hilbert sums. -/
  gradedAdjoint :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₀₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₁₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₀₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
      letI : TopologicalSpace (TotalSpace Unit native₁₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
      WithLp 2
        (nativeMetric₁₀.L2SectionSpace η × nativeMetric₀₁.L2SectionSpace η) →ₗ.[ℂ]
        WithLp 2 (nativeMetric₀₀.L2SectionSpace η × nativeMetric₁₁.L2SectionSpace η)]
section GreenPairMaps

variable {s} (g : AssociatedSphereGreenPair s)

/-- The canonical model topology of the selected native corner ₀₀. -/
local instance associatedSphereGreenSelectionPairNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₀₀.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₀₀.rank)) g.native₀₀.Fiber]

/-- The canonical model topology of the selected native corner ₁₀. -/
local instance associatedSphereGreenSelectionPairNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₁₀.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₁₀.rank)) g.native₁₀.Fiber]

/-- The canonical model topology of the selected native corner ₀₁. -/
local instance associatedSphereGreenSelectionPairNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₀₁.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₀₁.rank)) g.native₀₁.Fiber]

/-- The canonical model topology of the selected native corner ₁₁. -/
local instance associatedSphereGreenSelectionPairNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₁₁.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₁₁.rank)) g.native₁₁.Fiber]

/-- The original smooth-section equivalence for the selected corner ₀₀. -/
def AssociatedSphereGreenPair.sectionEquiv₀₀ :
    sphereContext%[(A₀₀).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₀₀.rank) g.native₀₀.Fiber] :=
  sphereContext%[SmoothAtlasNativeComparison.sectionEquiv A₀₀ g.native₀₀
    ⟨g.nativeIso₀₀, g.nativeIso₀₀_smooth, g.nativeIso₀₀_symm_smooth⟩]

/-- The same metric inclusion of the original smooth sections in corner ₀₀. -/
def AssociatedSphereGreenPair.inclusion₀₀ :
    sphereContext%[(A₀₀).smoothSections →ₗ[ℂ] g.nativeMetric₀₀.L2SectionSpace η] :=
  sphereContext%[(g.nativeMetric₀₀.smoothToL2 η).comp g.sectionEquiv₀₀.toLinearMap]

/-- The original smooth-section equivalence for the selected corner ₁₀. -/
def AssociatedSphereGreenPair.sectionEquiv₁₀ :
    sphereContext%[(A₁₀).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₁₀.rank) g.native₁₀.Fiber] :=
  sphereContext%[SmoothAtlasNativeComparison.sectionEquiv A₁₀ g.native₁₀
    ⟨g.nativeIso₁₀, g.nativeIso₁₀_smooth, g.nativeIso₁₀_symm_smooth⟩]

/-- The same metric inclusion of the original smooth sections in corner ₁₀. -/
def AssociatedSphereGreenPair.inclusion₁₀ :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] g.nativeMetric₁₀.L2SectionSpace η] :=
  sphereContext%[(g.nativeMetric₁₀.smoothToL2 η).comp g.sectionEquiv₁₀.toLinearMap]

/-- The original smooth-section equivalence for the selected corner ₀₁. -/
def AssociatedSphereGreenPair.sectionEquiv₀₁ :
    sphereContext%[(A₀₁).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₀₁.rank) g.native₀₁.Fiber] :=
  sphereContext%[SmoothAtlasNativeComparison.sectionEquiv A₀₁ g.native₀₁
    ⟨g.nativeIso₀₁, g.nativeIso₀₁_smooth, g.nativeIso₀₁_symm_smooth⟩]

/-- The same metric inclusion of the original smooth sections in corner ₀₁. -/
def AssociatedSphereGreenPair.inclusion₀₁ :
    sphereContext%[(A₀₁).smoothSections →ₗ[ℂ] g.nativeMetric₀₁.L2SectionSpace η] :=
  sphereContext%[(g.nativeMetric₀₁.smoothToL2 η).comp g.sectionEquiv₀₁.toLinearMap]

/-- The original smooth-section equivalence for the selected corner ₁₁. -/
def AssociatedSphereGreenPair.sectionEquiv₁₁ :
    sphereContext%[(A₁₁).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₁₁.rank) g.native₁₁.Fiber] :=
  sphereContext%[SmoothAtlasNativeComparison.sectionEquiv A₁₁ g.native₁₁
    ⟨g.nativeIso₁₁, g.nativeIso₁₁_smooth, g.nativeIso₁₁_symm_smooth⟩]

/-- The same metric inclusion of the original smooth sections in corner ₁₁. -/
def AssociatedSphereGreenPair.inclusion₁₁ :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] g.nativeMetric₁₁.L2SectionSpace η] :=
  sphereContext%[(g.nativeMetric₁₁.smoothToL2 η).comp g.sectionEquiv₁₁.toLinearMap]

/-- The full original vertical operator on the selected corner atlases. -/
def AssociatedSphereGreenPair.vertical₀ :
    sphereContext%[(A₀₀).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
    S s.baseSource.Fiber A σ hA A' σ' hA' QA g.fiberAtlasOperator_equivariant]

/-- The literal fiber-adjoint vertical operator on those same atlases. -/
def AssociatedSphereGreenPair.verticalAdjoint₀ :
    sphereContext%[(A₀₁).smoothSections →ₗ[ℂ] (A₀₀).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
    S s.baseSource.Fiber A' σ' hA' A σ hA JA g.fiberAtlasAdjoint_equivariant]

/-- The full original vertical operator on the selected corner atlases. -/
def AssociatedSphereGreenPair.vertical₁ :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
    S s.baseTarget.Fiber A σ hA A' σ' hA' QA g.fiberAtlasOperator_equivariant]

/-- The literal fiber-adjoint vertical operator on those same atlases. -/
def AssociatedSphereGreenPair.verticalAdjoint₁ :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₁₀).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
    S s.baseTarget.Fiber A' σ' hA' A σ hA JA g.fiberAtlasAdjoint_equivariant]

end GreenPairMaps

/-- The original graph and coefficient certificate for the already selected pair. -/
def HasAssociatedSphereGreenCertificate (g : AssociatedSphereGreenPair s) : Prop :=
  sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin g.native₀₀.rank)) g.native₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin g.native₁₀.rank)) g.native₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin g.native₀₁.rank)) g.native₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin g.native₁₁.rank)) g.native₁₁.Fiber
    HasNativeGradedGreenSpec g.inclusion₀₀ g.inclusion₁₀ g.inclusion₀₁ g.inclusion₁₁
      H₀ H₁ g.vertical₀ g.vertical₁ g.horizontalAdjoint₀ g.horizontalAdjoint₁
      g.verticalAdjoint₀ g.verticalAdjoint₁ g.graded g.gradedAdjoint
      (AssociatedSphereGreenIndexFormula s
        ((Module.finrank ℂ g.graded.ker : ℤ) - Module.finrank ℂ g.gradedAdjoint.ker))]

/-- The original closed pair and its coefficient-index certificate. -/
structure AssociatedSphereGreenCertificate extends AssociatedSphereGreenPair s where
  /-- The original graphs, crossing identities, finite kernels and general coefficient formula. -/
  graded_spec : HasAssociatedSphereGreenCertificate s toAssociatedSphereGreenPair

/-- The raw Green witnesses over one seed, with the four fixed atlas domains. -/
structure AssociatedSphereGreenSelection extends AssociatedSphereGreenCertificate s where
  /-- The atlas domain selected once for all later row and approximation constructions. -/
  presentation₀₀ : sphereContext%[AtlasBundlePresentation A₀₀]
  /-- The atlas domain selected once for all later row and approximation constructions. -/
  presentation₁₀ : sphereContext%[AtlasBundlePresentation A₁₀]
  /-- The atlas domain selected once for all later row and approximation constructions. -/
  presentation₀₁ : sphereContext%[AtlasBundlePresentation A₀₁]
  /-- The atlas domain selected once for all later row and approximation constructions. -/
  presentation₁₁ : sphereContext%[AtlasBundlePresentation A₁₁]

variable {s} (g : AssociatedSphereGreenSelection s)

/-- The canonical model topology of the selected native corner ₀₀. -/
local instance associatedSphereGreenSelectionSelectionNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₀₀.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₀₀.rank)) g.native₀₀.Fiber]

/-- The canonical model topology of the selected native corner ₁₀. -/
local instance associatedSphereGreenSelectionSelectionNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₁₀.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₁₀.rank)) g.native₁₀.Fiber]

/-- The canonical model topology of the selected native corner ₀₁. -/
local instance associatedSphereGreenSelectionSelectionNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₀₁.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₀₁.rank)) g.native₀₁.Fiber]

/-- The canonical model topology of the selected native corner ₁₁. -/
local instance associatedSphereGreenSelectionSelectionNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit g.native₁₁.Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin g.native₁₁.rank)) g.native₁₁.Fiber]

/-- The original smooth-section equivalence for the selected corner ₀₀. -/
def AssociatedSphereGreenSelection.sectionEquiv₀₀ :
    sphereContext%[(A₀₀).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₀₀.rank) g.native₀₀.Fiber] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.sectionEquiv₀₀

/-- The same metric inclusion of the original smooth sections in corner ₀₀. -/
def AssociatedSphereGreenSelection.inclusion₀₀ :
    sphereContext%[(A₀₀).smoothSections →ₗ[ℂ] g.nativeMetric₀₀.L2SectionSpace η] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.inclusion₀₀

/-- The original smooth-section equivalence for the selected corner ₁₀. -/
def AssociatedSphereGreenSelection.sectionEquiv₁₀ :
    sphereContext%[(A₁₀).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₁₀.rank) g.native₁₀.Fiber] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.sectionEquiv₁₀

/-- The same metric inclusion of the original smooth sections in corner ₁₀. -/
def AssociatedSphereGreenSelection.inclusion₁₀ :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] g.nativeMetric₁₀.L2SectionSpace η] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.inclusion₁₀

/-- The original smooth-section equivalence for the selected corner ₀₁. -/
def AssociatedSphereGreenSelection.sectionEquiv₀₁ :
    sphereContext%[(A₀₁).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₀₁.rank) g.native₀₁.Fiber] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.sectionEquiv₀₁

/-- The same metric inclusion of the original smooth sections in corner ₀₁. -/
def AssociatedSphereGreenSelection.inclusion₀₁ :
    sphereContext%[(A₀₁).smoothSections →ₗ[ℂ] g.nativeMetric₀₁.L2SectionSpace η] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.inclusion₀₁

/-- The original smooth-section equivalence for the selected corner ₁₁. -/
def AssociatedSphereGreenSelection.sectionEquiv₁₁ :
    sphereContext%[(A₁₁).smoothSections ≃ₗ[ℂ]
      smoothSections (n := n + r) (r := g.native₁₁.rank) g.native₁₁.Fiber] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.sectionEquiv₁₁

/-- The same metric inclusion of the original smooth sections in corner ₁₁. -/
def AssociatedSphereGreenSelection.inclusion₁₁ :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] g.nativeMetric₁₁.L2SectionSpace η] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.inclusion₁₁

/-- The full original vertical operator on the selected corner atlases. -/
def AssociatedSphereGreenSelection.vertical₀ :
    sphereContext%[(A₀₀).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.vertical₀

/-- The literal fiber-adjoint vertical operator on those same atlases. -/
def AssociatedSphereGreenSelection.verticalAdjoint₀ :
    sphereContext%[(A₀₁).smoothSections →ₗ[ℂ] (A₀₀).smoothSections] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.verticalAdjoint₀

/-- The full original vertical operator on the selected corner atlases. -/
def AssociatedSphereGreenSelection.vertical₁ :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.vertical₁

/-- The literal fiber-adjoint vertical operator on those same atlases. -/
def AssociatedSphereGreenSelection.verticalAdjoint₁ :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₁₀).smoothSections] :=
  g.toAssociatedSphereGreenCertificate.toAssociatedSphereGreenPair.verticalAdjoint₁

/-- The actual even Hilbert sum of the two selected native corners. -/
abbrev AssociatedSphereGreenSelection.Even : Type _ :=
  sphereContext%[WithLp 2 (g.nativeMetric₀₀.L2SectionSpace η × g.nativeMetric₁₁.L2SectionSpace η)]

/-- The actual odd Hilbert sum of the two selected native corners. -/
abbrev AssociatedSphereGreenSelection.Odd : Type _ :=
  sphereContext%[WithLp 2 (g.nativeMetric₁₀.L2SectionSpace η × g.nativeMetric₀₁.L2SectionSpace η)]

/-! Descend the four representative tensor pairings once for later independent consumers. -/

/-- The selected native isometry preserves the descended pure-tensor pairing. -/
theorem AssociatedSphereGreenSelection.nativeIso₀₀_pairing_tmul
    (z : Z) (u v : s.baseSource.Fiber (πS z)) (a b : D z) :
    sphereContext%[g.nativeMetric₀₀.pairing z (g.nativeIso₀₀.linearEquiv z (u ⊗ₜ[ℂ] a))
      (g.nativeIso₀₀.linearEquiv z (v ⊗ₜ[ℂ] b)) =
        ((h).toCore (πS z)).inner u v *
          (associatedEquivariantMetricCore S.toIsPrincipalBundle σ
            (k).toContinuousHermitianMetric z).inner a b] := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  -- The native isometry reduces the assertion to the original quotient tensor metric.
  apply (g.nativeIso₀₀_isometry z (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b)).trans
  induction z using Quotient.inductionOn with
  | «h» w =>
    rcases w with ⟨p₀, y⟩
    obtain ⟨a₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ p₀ y rfl).surjective a
    obtain ⟨b₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ p₀ y rfl).surjective b
    -- Both representatives use the same invariant metric that defines the descended core.
    exact (g.atlasMetric₀₀_pure p₀ y u v a₀ b₀).trans
      (congrArg (fun c : ℂ ↦ (h).pairing (projection p₀) u v * c)
        (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ
          (k).toContinuousHermitianMetric s.fiberSourceMetric_invariant p₀ y rfl a₀ b₀).symm)

/-- The selected native isometry preserves the descended pure-tensor pairing. -/
theorem AssociatedSphereGreenSelection.nativeIso₁₀_pairing_tmul
    (z : Z) (u v : s.baseTarget.Fiber (πS z)) (a b : D z) :
    sphereContext%[g.nativeMetric₁₀.pairing z (g.nativeIso₁₀.linearEquiv z (u ⊗ₜ[ℂ] a))
      (g.nativeIso₁₀.linearEquiv z (v ⊗ₜ[ℂ] b)) =
        ((h').toCore (πS z)).inner u v *
          (associatedEquivariantMetricCore S.toIsPrincipalBundle σ
            (k).toContinuousHermitianMetric z).inner a b] := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  -- The native isometry reduces the assertion to the original quotient tensor metric.
  apply (g.nativeIso₁₀_isometry z (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b)).trans
  induction z using Quotient.inductionOn with
  | «h» w =>
    rcases w with ⟨p₀, y⟩
    obtain ⟨a₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ p₀ y rfl).surjective a
    obtain ⟨b₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ p₀ y rfl).surjective b
    -- Both representatives use the same invariant metric that defines the descended core.
    exact (g.atlasMetric₁₀_pure p₀ y u v a₀ b₀).trans
      (congrArg (fun c : ℂ ↦ (h').pairing (projection p₀) u v * c)
        (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ
          (k).toContinuousHermitianMetric s.fiberSourceMetric_invariant p₀ y rfl a₀ b₀).symm)

/-- The selected native isometry preserves the descended pure-tensor pairing. -/
theorem AssociatedSphereGreenSelection.nativeIso₀₁_pairing_tmul
    (z : Z) (u v : s.baseSource.Fiber (πS z)) (a b : D' z) :
    sphereContext%[g.nativeMetric₀₁.pairing z (g.nativeIso₀₁.linearEquiv z (u ⊗ₜ[ℂ] a))
      (g.nativeIso₀₁.linearEquiv z (v ⊗ₜ[ℂ] b)) =
        ((h).toCore (πS z)).inner u v *
          (associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
            (k').toContinuousHermitianMetric z).inner a b] := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  -- The native isometry reduces the assertion to the original quotient tensor metric.
  apply (g.nativeIso₀₁_isometry z (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b)).trans
  induction z using Quotient.inductionOn with
  | «h» w =>
    rcases w with ⟨p₀, y⟩
    obtain ⟨a₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ' p₀ y rfl).surjective a
    obtain ⟨b₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ' p₀ y rfl).surjective b
    -- Both representatives use the same invariant metric that defines the descended core.
    exact (g.atlasMetric₀₁_pure p₀ y u v a₀ b₀).trans
      (congrArg (fun c : ℂ ↦ (h).pairing (projection p₀) u v * c)
        (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ'
          (k').toContinuousHermitianMetric s.fiberTargetMetric_invariant p₀ y rfl a₀ b₀).symm)

/-- The selected native isometry preserves the descended pure-tensor pairing. -/
theorem AssociatedSphereGreenSelection.nativeIso₁₁_pairing_tmul
    (z : Z) (u v : s.baseTarget.Fiber (πS z)) (a b : D' z) :
    sphereContext%[g.nativeMetric₁₁.pairing z (g.nativeIso₁₁.linearEquiv z (u ⊗ₜ[ℂ] a))
      (g.nativeIso₁₁.linearEquiv z (v ⊗ₜ[ℂ] b)) =
        ((h').toCore (πS z)).inner u v *
          (associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
            (k').toContinuousHermitianMetric z).inner a b] := by
  let : IsFiniteMeasure μ := isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν s.fiberMeasure_invariant
  -- The native isometry reduces the assertion to the original quotient tensor metric.
  apply (g.nativeIso₁₁_isometry z (u ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] b)).trans
  induction z using Quotient.inductionOn with
  | «h» w =>
    rcases w with ⟨p₀, y⟩
    obtain ⟨a₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ' p₀ y rfl).surjective a
    obtain ⟨b₀, rfl⟩ :=
      (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σ' p₀ y rfl).surjective b
    -- Both representatives use the same invariant metric that defines the descended core.
    exact (g.atlasMetric₁₁_pure p₀ y u v a₀ b₀).trans
      (congrArg (fun c : ℂ ↦ (h').pairing (projection p₀) u v * c)
        (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ'
          (k').toContinuousHermitianMetric s.fiberTargetMetric_invariant p₀ y rfl a₀ b₀).symm)

end AtiyahSinger

end AuxiliaryGreenTypes
