/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelCarriers
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePairedLimit

/-!
# Native-corner kernel witness data

The prescribed Sobolev coordinates, realizations, paired limits and reverse
bounds are expressed over the selected Green pair and native bundle sums.
The construction of these witnesses is in `AssociatedSphereKernelWitness`.
-/
@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

/-- The paired forward and adjoint approximations on two fixed smooth cores. -/
def HasNativeCornerPairedLimits
    {SourceDomain : Type*} {TargetDomain : Type*} {SourceZero : Type*} {TargetZero : Type*}
    {Source : Type*} {Target : Type*}
    [NormedAddCommGroup SourceDomain] [NormedSpace ℂ SourceDomain]
    [NormedAddCommGroup TargetDomain] [NormedSpace ℂ TargetDomain]
    [NormedAddCommGroup SourceZero] [NormedSpace ℂ SourceZero]
    [NormedAddCommGroup TargetZero] [NormedSpace ℂ TargetZero]
    [NormedAddCommGroup Source] [InnerProductSpace ℂ Source] [CompleteSpace Source]
    [NormedAddCommGroup Target] [InnerProductSpace ℂ Target] [CompleteSpace Target]
    {SourceSmooth : Type*} {TargetSmooth : Type*}
    (sourceCore : SourceSmooth → SourceDomain) (targetCore : TargetSmooth → TargetDomain)
    (sourceValue : ℕ → SourceSmooth → Target) (targetValue : ℕ → TargetSmooth → Source)
    (sourceZero : SourceZero ≃L[ℂ] Source) (targetZero : TargetZero ≃L[ℂ] Target)
    (sourceInclusion : SourceDomain →L[ℂ] SourceZero)
    (targetInclusion : TargetDomain →L[ℂ] TargetZero)
    (forwardRealization : SourceDomain →L[ℂ] TargetZero)
    (reverseRealization : TargetDomain →L[ℂ] SourceZero)
    (residual : Source →L[ℂ] Target) : Prop :=
  HasNativePairedLimits (atTop : Filter ℕ) sourceCore targetCore sourceValue targetValue
    sourceZero targetZero sourceInclusion targetInclusion
    forwardRealization reverseRealization residual

/-- Implementation data for the specified completions, realizations and analytic certificates.
Geometric carriers and the predicates binding their witnesses enter at specialization. -/
structure AssociatedSphereKernelData
    {Zero₀₀ : Type*}
    {Zero₁₀ : Type*}
    {Zero₀₁ : Type*}
    {Zero₁₁ : Type*}
    {PhiMinus : Type*}
    {PsiPlus : Type*}
    {Vertical₀ : Type*}
    {Vertical₁ : Type*}
    {HorizontalAdjoint₀ : Type*}
    {HorizontalAdjoint₁ : Type*}
    {VerticalAdjoint₀ : Type*}
    {VerticalAdjoint₁ : Type*}
    (ZeroSmooth₀₀ : Zero₀₀ → Prop)
    (ZeroSmooth₁₀ : Zero₁₀ → Prop)
    (ZeroSmooth₀₁ : Zero₀₁ → Prop)
    (ZeroSmooth₁₁ : Zero₁₁ → Prop)
    (PhiMinusSmooth : PhiMinus → Prop)
    (PsiPlusSmooth : PsiPlus → Prop)
    (VerticalSmooth₀ : Vertical₀ → Prop)
    (VerticalSmooth₁ : Vertical₁ → Prop)
    (HorizontalAdjointSmooth₀ : HorizontalAdjoint₀ → Prop)
    (HorizontalAdjointSmooth₁ : HorizontalAdjoint₁ → Prop)
    (VerticalAdjointSmooth₀ : VerticalAdjoint₀ → Prop)
    (VerticalAdjointSmooth₁ : VerticalAdjoint₁ → Prop)
    (HorizontalPaired₀ : Zero₀₀ → Zero₁₀ → Zero₀₁ → Zero₁₁ → HorizontalAdjoint₀ → Prop)
    (HorizontalPaired₁ : Zero₀₀ → Zero₁₀ → Zero₀₁ → Zero₁₁ → HorizontalAdjoint₁ → Prop)
    (VerticalPaired₀ : Zero₀₀ → Zero₁₀ → Zero₀₁ → Zero₁₁ → Vertical₀ → VerticalAdjoint₀ → Prop)
    (VerticalPaired₁ : Zero₀₀ → Zero₁₀ → Zero₀₁ → Zero₁₁ → Vertical₁ → VerticalAdjoint₁ → Prop)
    (ReverseEstimate₀₀ : ℝ → Prop)
    (ReverseEstimate₁₀ : ℝ → Prop)
    (ReverseEstimate₀₁ : ℝ → Prop)
    (ReverseEstimate₁₁ : ℝ → Prop) where
  /-- The completion of the fixed Green corner inclusion. -/
  sobolevZero₀₀ : Zero₀₀
  /-- The completion agrees with the original smooth inclusion. -/
  sobolevZero₀₀_smooth : ZeroSmooth₀₀ sobolevZero₀₀
  /-- The completion of the fixed Green corner inclusion. -/
  sobolevZero₁₀ : Zero₁₀
  /-- The completion agrees with the original smooth inclusion. -/
  sobolevZero₁₀_smooth : ZeroSmooth₁₀ sobolevZero₁₀
  /-- The completion of the fixed Green corner inclusion. -/
  sobolevZero₀₁ : Zero₀₁
  /-- The completion agrees with the original smooth inclusion. -/
  sobolevZero₀₁_smooth : ZeroSmooth₀₁ sobolevZero₀₁
  /-- The completion of the fixed Green corner inclusion. -/
  sobolevZero₁₁ : Zero₁₁
  /-- The completion agrees with the original smooth inclusion. -/
  sobolevZero₁₁_smooth : ZeroSmooth₁₁ sobolevZero₁₁
  /-- Order-one coordinates for the literal adjoint on the fixed negative native sum. -/
  phiMinus : PhiMinus
  /-- Order-zero adjoint target coordinates in the original even L² space. -/
  psiPlus : PsiPlus
  /-- The adjoint domain coordinate preserves the specified smooth sum. -/
  phiMinus_smooth : PhiMinusSmooth phiMinus
  /-- The adjoint target coordinate preserves the original native inclusions. -/
  psiPlus_smooth : PsiPlusSmooth psiPlus
  /-- A bounded realization of the fixed full corner operator. -/
  verticalRealization₀ : Vertical₀
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  verticalRealization₀_smooth : VerticalSmooth₀ verticalRealization₀
  /-- A bounded realization of the fixed full corner operator. -/
  verticalRealization₁ : Vertical₁
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  verticalRealization₁_smooth : VerticalSmooth₁ verticalRealization₁
  /-- A bounded realization of the fixed full corner operator. -/
  horizontalAdjointRealization₀ : HorizontalAdjoint₀
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  horizontalAdjointRealization₀_smooth : HorizontalAdjointSmooth₀ horizontalAdjointRealization₀
  /-- A bounded realization of the fixed full corner operator. -/
  horizontalAdjointRealization₁ : HorizontalAdjoint₁
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  horizontalAdjointRealization₁_smooth : HorizontalAdjointSmooth₁ horizontalAdjointRealization₁
  /-- A bounded realization of the fixed full corner operator. -/
  verticalAdjointRealization₀ : VerticalAdjoint₀
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  verticalAdjointRealization₀_smooth : VerticalAdjointSmooth₀ verticalAdjointRealization₀
  /-- A bounded realization of the fixed full corner operator. -/
  verticalAdjointRealization₁ : VerticalAdjoint₁
  /-- The realization agrees with the fixed full operator on smooth sections. -/
  verticalAdjointRealization₁_smooth : VerticalAdjointSmooth₁ verticalAdjointRealization₁
  /-- The fixed native row and its literal adjoint converge with the same residual. -/
  horizontal₀_paired_limit : HorizontalPaired₀ sobolevZero₀₀ sobolevZero₁₀ sobolevZero₀₁
    sobolevZero₁₁ horizontalAdjointRealization₀
  /-- The fixed native row and its literal adjoint converge with the same residual. -/
  horizontal₁_paired_limit : HorizontalPaired₁ sobolevZero₀₀ sobolevZero₁₀ sobolevZero₀₁
    sobolevZero₁₁ horizontalAdjointRealization₁
  /-- The fixed native row and its literal adjoint converge with the same residual. -/
  vertical₀_paired_limit : VerticalPaired₀ sobolevZero₀₀ sobolevZero₁₀ sobolevZero₀₁ sobolevZero₁₁
    verticalRealization₀ verticalAdjointRealization₀
  /-- The fixed native row and its literal adjoint converge with the same residual. -/
  vertical₁_paired_limit : VerticalPaired₁ sobolevZero₀₀ sobolevZero₁₀ sobolevZero₀₁ sobolevZero₁₁
    verticalRealization₁ verticalAdjointRealization₁
  /-- A reverse estimate constant for the original corner domain. -/
  reverseBound₀₀ : ℝ
  /-- The reverse estimate constant is nonnegative. -/
  reverseBound₀₀_nonneg : 0 ≤ reverseBound₀₀
  /-- The original first-order norm is controlled by the fixed Green corner graph. -/
  reverseBound₀₀_estimate : ReverseEstimate₀₀ reverseBound₀₀
  /-- A reverse estimate constant for the original corner domain. -/
  reverseBound₁₀ : ℝ
  /-- The reverse estimate constant is nonnegative. -/
  reverseBound₁₀_nonneg : 0 ≤ reverseBound₁₀
  /-- The original first-order norm is controlled by the fixed Green corner graph. -/
  reverseBound₁₀_estimate : ReverseEstimate₁₀ reverseBound₁₀
  /-- A reverse estimate constant for the original corner domain. -/
  reverseBound₀₁ : ℝ
  /-- The reverse estimate constant is nonnegative. -/
  reverseBound₀₁_nonneg : 0 ≤ reverseBound₀₁
  /-- The original first-order norm is controlled by the fixed Green corner graph. -/
  reverseBound₀₁_estimate : ReverseEstimate₀₁ reverseBound₀₁
  /-- A reverse estimate constant for the original corner domain. -/
  reverseBound₁₁ : ℝ
  /-- The reverse estimate constant is nonnegative. -/
  reverseBound₁₁_nonneg : 0 ≤ reverseBound₁₁
  /-- The original first-order norm is controlled by the fixed Green corner graph. -/
  reverseBound₁₁_estimate : ReverseEstimate₁₁ reverseBound₁₁

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent lieGroup_orthogonalGroup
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
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle

variable
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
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
local notation "ν" => s.fiberMeasure

/-! ## Canonical models for the native corner data -/


local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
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


variable (g : AssociatedSphereGreenSelection s)


local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "L" => g.graded
/- The selected data are shared with the cutoff and equality files. -/
local notation "nativeU₀" => associatedSphereHorizontalFamily₀ s g
local notation "nativeU₁" => associatedSphereHorizontalFamily₁ s g
local notation "RH₀" => associatedSphereHorizontalRealization₀ s g
local notation "RH₁" => associatedSphereHorizontalRealization₁ s g
local notation "nativeV₀" => associatedSphereVerticalFamily₀ s g
local notation "nativeV₁" => associatedSphereVerticalFamily₁ s g
local notation "WR₀" => associatedSphereVerticalResidualRealization₀ s g
local notation "WR₁" => associatedSphereVerticalResidualRealization₁ s g
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus

local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η
local notation "epsSeq" => associatedSphereCutoffSequence

section KernelWitnessTypes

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

/-- The smooth measure selected by the sphere seed. -/
local instance kernelDataSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth

/-- Finiteness of the selected sphere measure. -/
local instance kernelDataSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelDataBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelDataBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelDataSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelDataSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelDataBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelDataBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelDataSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelDataSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelDataBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelDataBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelDataSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelDataSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelDataSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelDataTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelDataSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelDataTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelDataNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelDataNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelDataNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelDataNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelDataPulledBackBaseSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelDataPulledBackBaseTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelDataAssociatedSourceFiniteRank : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelDataAssociatedTargetFiniteRank : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelDataAssociatedSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelDataAssociatedTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelDataNativeEvenTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelDataNativeOddTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

/-- The native horizontal approximation and adjoint on the two original smooth cores. -/
def associatedSphereKernelHorizontalApproximation₀ :=
  sphereContext%[
      HasNativeCornerPairedLimits
        (SourceDomain := (Li).SobolevSpace 1) (TargetDomain := (Lo).SobolevSpace 1)
        (SourceZero := (Li).SobolevSpace 0) (TargetZero := (Lo).SobolevSpace 0)
        (Source := X₀₀) (Target := X₁₀)
        ((Li).smoothToSobolev 1) ((Lo).smoothToSobolev 1)
        (fun m a ↦ (k₁₀).smoothToL2 η ((nativeU₀ (epsSeq m)).toLinearMap (S₀₀ a)))
        (fun m a ↦ (k₀₀).smoothToL2 η
          (((nativeU₀ (epsSeq m)).metricFormalAdjoint k₀₀ k₁₀).toLinearMap (S₁₀ a)))]

/-- Fix the zero-order completions and their first-order inclusions for the native limits. -/
def associatedSphereKernelHorizontalCompletion₀
    (sobolevZero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (sobolevZero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  sphereContext%[
      associatedSphereKernelHorizontalApproximation₀ s g
        sobolevZero₀₀ sobolevZero₁₀
        ((Li).sobolevInclusion 1 0 (by norm_num)) ((Lo).sobolevInclusion 1 0 (by norm_num))]

/-- The paired native horizontal limit and its adjoint in row ₀. -/
def associatedSphereKernelHorizontalPaired₀ : sphereContext%[
    AssociatedSphereKernelZero₀₀Type s g →
      AssociatedSphereKernelZero₁₀Type s g →
      AssociatedSphereKernelHorizontalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun sobolevZero₀₀ sobolevZero₁₀
        horizontalAdjointRealization₀ ↦
      associatedSphereKernelHorizontalCompletion₀ s g sobolevZero₀₀ sobolevZero₁₀
        RH₀ horizontalAdjointRealization₀ (0 : X₀₀ →L[ℂ] X₁₀)]

/-- The native horizontal approximation and adjoint on the two original smooth cores. -/
def associatedSphereKernelHorizontalApproximation₁ :=
  sphereContext%[
      HasNativeCornerPairedLimits
        (SourceDomain := (Li₁).SobolevSpace 1) (TargetDomain := (Lo₁).SobolevSpace 1)
        (SourceZero := (Li₁).SobolevSpace 0) (TargetZero := (Lo₁).SobolevSpace 0)
        (Source := X₀₁) (Target := X₁₁)
        ((Li₁).smoothToSobolev 1) ((Lo₁).smoothToSobolev 1)
        (fun m a ↦ (k₁₁).smoothToL2 η ((nativeU₁ (epsSeq m)).toLinearMap (S₀₁ a)))
        (fun m a ↦ (k₀₁).smoothToL2 η
          (((nativeU₁ (epsSeq m)).metricFormalAdjoint k₀₁ k₁₁).toLinearMap (S₁₁ a)))]

/-- Fix the zero-order completions and their first-order inclusions for the native limits. -/
def associatedSphereKernelHorizontalCompletion₁
    (sobolevZero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (sobolevZero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[
      associatedSphereKernelHorizontalApproximation₁ s g
        sobolevZero₀₁ sobolevZero₁₁
        ((Li₁).sobolevInclusion 1 0 (by norm_num)) ((Lo₁).sobolevInclusion 1 0 (by norm_num))]

/-- The paired native horizontal limit and its adjoint in row ₁. -/
def associatedSphereKernelHorizontalPaired₁ : sphereContext%[
      AssociatedSphereKernelZero₀₁Type s g →
      AssociatedSphereKernelZero₁₁Type s g →
      AssociatedSphereKernelHorizontalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun sobolevZero₀₁ sobolevZero₁₁
        horizontalAdjointRealization₁ ↦
      associatedSphereKernelHorizontalCompletion₁ s g sobolevZero₀₁ sobolevZero₁₁
        RH₁ horizontalAdjointRealization₁ (0 : X₀₁ →L[ℂ] X₁₁)]

/-- The native vertical approximation and adjoint on the two original smooth cores. -/
def associatedSphereKernelVerticalApproximation₀ :=
  sphereContext%[
      HasNativeCornerPairedLimits
        (SourceDomain := (Li).SobolevSpace 1) (TargetDomain := (Li₁).SobolevSpace 1)
        (SourceZero := (Li).SobolevSpace 0) (TargetZero := (Li₁).SobolevSpace 0)
        (Source := X₀₀) (Target := X₀₁)
        ((Li).smoothToSobolev 1) ((Li₁).smoothToSobolev 1)
        (fun m a ↦ (k₀₁).smoothToL2 η ((nativeV₀ (epsSeq m)).toLinearMap (S₀₀ a)))
        (fun m a ↦ (k₀₀).smoothToL2 η
          (((nativeV₀ (epsSeq m)).metricFormalAdjoint k₀₀ k₀₁).toLinearMap (S₀₁ a)))]

/-- Fix the zero-order completions and their first-order inclusions for the native limits. -/
def associatedSphereKernelVerticalCompletion₀
    (sobolevZero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (sobolevZero₀₁ : AssociatedSphereKernelZero₀₁Type s g) :=
  sphereContext%[
      associatedSphereKernelVerticalApproximation₀ s g
        sobolevZero₀₀ sobolevZero₀₁
        ((Li).sobolevInclusion 1 0 (by norm_num)) ((Li₁).sobolevInclusion 1 0 (by norm_num))]

/-- The paired native vertical limit and its adjoint with the fixed residual in row ₀. -/
def associatedSphereKernelVerticalPaired₀ : sphereContext%[
    AssociatedSphereKernelZero₀₀Type s g →
      AssociatedSphereKernelZero₀₁Type s g →
      AssociatedSphereKernelVertical₀Type s g →
      AssociatedSphereKernelVerticalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun sobolevZero₀₀ sobolevZero₀₁
        verticalRealization₀ verticalAdjointRealization₀ ↦
      associatedSphereKernelVerticalCompletion₀ s g sobolevZero₀₀ sobolevZero₀₁
        verticalRealization₀ verticalAdjointRealization₀ WR₀]

/-- The native vertical approximation and adjoint on the two original smooth cores. -/
def associatedSphereKernelVerticalApproximation₁ :=
  sphereContext%[
      HasNativeCornerPairedLimits
        (SourceDomain := (Lo).SobolevSpace 1) (TargetDomain := (Lo₁).SobolevSpace 1)
        (SourceZero := (Lo).SobolevSpace 0) (TargetZero := (Lo₁).SobolevSpace 0)
        (Source := X₁₀) (Target := X₁₁)
        ((Lo).smoothToSobolev 1) ((Lo₁).smoothToSobolev 1)
        (fun m a ↦ (k₁₁).smoothToL2 η ((nativeV₁ (epsSeq m)).toLinearMap (S₁₀ a)))
        (fun m a ↦ (k₁₀).smoothToL2 η
          (((nativeV₁ (epsSeq m)).metricFormalAdjoint k₁₀ k₁₁).toLinearMap (S₁₁ a)))]

/-- Fix the zero-order completions and their first-order inclusions for the native limits. -/
def associatedSphereKernelVerticalCompletion₁
    (sobolevZero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (sobolevZero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[
      associatedSphereKernelVerticalApproximation₁ s g
        sobolevZero₁₀ sobolevZero₁₁
        ((Lo).sobolevInclusion 1 0 (by norm_num)) ((Lo₁).sobolevInclusion 1 0 (by norm_num))]

/-- The paired native vertical limit and its adjoint with the fixed residual in row ₁. -/
def associatedSphereKernelVerticalPaired₁ : sphereContext%[
      AssociatedSphereKernelZero₁₀Type s g →
      AssociatedSphereKernelZero₁₁Type s g →
      AssociatedSphereKernelVertical₁Type s g →
      AssociatedSphereKernelVerticalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun sobolevZero₁₀ sobolevZero₁₁
        verticalRealization₁ verticalAdjointRealization₁ ↦
      associatedSphereKernelVerticalCompletion₁ s g sobolevZero₁₀ sobolevZero₁₁
        verticalRealization₁ verticalAdjointRealization₁ WR₁]

/-- Raw analytic certificates needed by the native-corner index theorem.
The forward coordinates, Green pair, selected native families and sums stay fixed. -/
abbrev AssociatedSphereKernelWitness : Type _ :=
  sphereContext%[AssociatedSphereKernelData
    (associatedSphereKernelZeroSmooth₀₀ s g)
    (associatedSphereKernelZeroSmooth₁₀ s g)
    (associatedSphereKernelZeroSmooth₀₁ s g)
    (associatedSphereKernelZeroSmooth₁₁ s g)
    (associatedSphereKernelPhiMinusSmooth s g sums)
    (associatedSphereKernelPsiPlusSmooth s g sums)
    (associatedSphereKernelVerticalSmooth₀ s g)
    (associatedSphereKernelVerticalSmooth₁ s g)
    (associatedSphereKernelHorizontalAdjointSmooth₀ s g)
    (associatedSphereKernelHorizontalAdjointSmooth₁ s g)
    (associatedSphereKernelVerticalAdjointSmooth₀ s g)
    (associatedSphereKernelVerticalAdjointSmooth₁ s g)
    (fun z₀₀ z₁₀ _ _ ↦ associatedSphereKernelHorizontalPaired₀ s g z₀₀ z₁₀)
    (fun _ _ z₀₁ z₁₁ ↦ associatedSphereKernelHorizontalPaired₁ s g z₀₁ z₁₁)
    (fun z₀₀ _ z₀₁ _ ↦ associatedSphereKernelVerticalPaired₀ s g z₀₀ z₀₁)
    (fun _ z₁₀ _ z₁₁ ↦ associatedSphereKernelVerticalPaired₁ s g z₁₀ z₁₁)
    (associatedSphereKernelReverseEstimate₀₀ s g)
    (associatedSphereKernelReverseEstimate₁₀ s g)
    (associatedSphereKernelReverseEstimate₀₁ s g)
    (associatedSphereKernelReverseEstimate₁₁ s g)]

end KernelWitnessTypes

end AtiyahSinger
