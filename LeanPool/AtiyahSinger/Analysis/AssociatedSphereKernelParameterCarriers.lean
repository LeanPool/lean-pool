/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelData
public import LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationCarrierComparison
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterCanonicalCoordinates

/-!
# Carrier specialization for the associated-sphere kernel index

The fixed native models and four selected corner completions specialize the
abstract index comparison. The original cutoff and its positive and negative
Sobolev coordinates determine the actual forward coordinate realization.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section KernelParameter

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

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
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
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

variable (g : AssociatedSphereGreenSelection s)

local notation "L₀" => s.sphereSourcePresentation
local notation "L₁" => s.sphereTargetPresentation
local notation "JH" => s.sphereSourcePresentation.toAtlasBundlePresentation
local notation "JH'" => s.sphereTargetPresentation.toAtlasBundlePresentation
local notation "JV" => s.baseSourcePresentation
local notation "JV'" => s.baseTargetPresentation
local notation "b" => s.basePartitionCenter
local notation "hJV" => s.basePartition_subordinate
local notation "hQA" => g.fiberAtlasOperator_equivariant
local notation "qa" => nativeAtlasGlobalSymbol 1 s.fiberFullSymbol
local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}
local notation "pfFamily" =>
  s.localization.horizontalCutoffFactor S s.baseSource.Fiber A s.baseTarget.Fiber JH

local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "l₀₀" => g.atlasMetric₀₀
local notation "e₀₀" => g.nativeIso₀₀
local notation "he₀₀" => g.nativeIso₀₀_smooth
local notation "hi₀₀" => g.nativeIso₀₀_symm_smooth
local notation "hk₀₀" => g.nativeIso₀₀_isometry
local notation "hl₀₀" => g.atlasMetric₀₀_smooth
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "hl₁₀" => g.atlasMetric₁₀_smooth
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "hl₀₁" => g.atlasMetric₀₁_smooth
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "hl₁₁" => g.atlasMetric₁₁_smooth
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

local notation "c₀" => fun z : Z ↦ s.baseSourceMetric.toCore (πS z)
local notation "c₁" => fun z : Z ↦ s.baseTargetMetric.toCore (πS z)
local notation "d₀" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ
    s.fiberSourceMetric.toContinuousHermitianMetric z
local notation "d₁" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
    s.fiberTargetMetric.toContinuousHermitianMetric z
local notation "qfFamily" => verticalCutoffFactor S s.baseSource.Fiber A σ A' σ' hA hA' JV b
  (AtlasQuantizationPresentation.size (associatedSphereFiberQuantization s))
  (fun j ↦ AtlasQuantizationPatch.toPiece
    (AtlasQuantizationPresentation.patch (associatedSphereFiberQuantization s) j) qa)

variable (sums : AssociatedSphereNativeSums s g)

local notation "qfull" => s.fiberFullSymbol
local notation "hqfixed" => s.fiberFullSymbol_invariant
local notation "hqfull" => s.fiberFullSymbol_elliptic
local notation "hQpr" => s.fiberOperator_principal
local notation "hk" => s.fiberSourceMetric_invariant
local notation "hk'" => s.fiberTargetMetric_invariant
local notation "hνinv" => s.fiberMeasure_invariant
local notation "hCell" => s.localization_elliptic
local notation "hJA" => g.fiberAtlasAdjoint_equivariant
local notation "hJV'" => s.basePartition_subordinate
local notation "split" => EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
local notation "L" => g.graded
local notation "La" => g.gradedAdjoint
local notation "Even" => g.Even
local notation "Odd" => g.Odd
local notation "β₀" => g.baseAdjointCutoff₀
local notation "hβ₀" => g.baseAdjointCutoff₀_smooth
local notation "hsβ₀" => g.baseAdjointCutoff₀_support
local notation "hβ₀one" => g.baseAdjointCutoff₀_one
local notation "H₀'" => g.horizontalPieceAdjoint₀
local notation "hH₀formula" => g.horizontalPieceAdjoint₀_formula
local notation "H₀a" => g.horizontalAdjoint₀
local notation "hH₀sum" => g.horizontalAdjoint₀_sum
local notation "hH₀" => g.horizontal₀_adjoint
local notation "hV₀" => g.vertical₀_adjoint
local notation "V₀a" => g.verticalAdjoint₀
local notation "β₁" => g.baseAdjointCutoff₁
local notation "hβ₁" => g.baseAdjointCutoff₁_smooth
local notation "hsβ₁" => g.baseAdjointCutoff₁_support
local notation "hβ₁one" => g.baseAdjointCutoff₁_one
local notation "H₁'" => g.horizontalPieceAdjoint₁
local notation "hH₁formula" => g.horizontalPieceAdjoint₁_formula
local notation "H₁a" => g.horizontalAdjoint₁
local notation "hH₁sum" => g.horizontalAdjoint₁_sum
local notation "hH₁" => g.horizontal₁_adjoint
local notation "hV₁" => g.vertical₁_adjoint
local notation "V₁a" => g.verticalAdjoint₁
local notation "i₀₀" => g.inclusion₀₀
local notation "hkPure₀₀" => g.nativeIso₀₀_pairing_tmul
local notation "i₁₀" => g.inclusion₁₀
local notation "hkPure₁₀" => g.nativeIso₁₀_pairing_tmul
local notation "i₀₁" => g.inclusion₀₁
local notation "hkPure₀₁" => g.nativeIso₀₁_pairing_tmul
local notation "i₁₁" => g.inclusion₁₁
local notation "hkPure₁₁" => g.nativeIso₁₁_pairing_tmul
local notation "Rq" => associatedSphereFiberQuantization s
local notation "nativeU₀" => associatedSphereHorizontalFamily₀ s g
local notation "RH₀" => associatedSphereHorizontalRealization₀ s g
local notation "nativeU₁" => associatedSphereHorizontalFamily₁ s g
local notation "RH₁" => associatedSphereHorizontalRealization₁ s g
local notation "nativeV₀" => associatedSphereVerticalFamily₀ s g
local notation "WR₀" => associatedSphereVerticalResidualRealization₀ s g
local notation "nativeV₁" => associatedSphereVerticalFamily₁ s g
local notation "WR₁" => associatedSphereVerticalResidualRealization₁ s g
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "ePlus" => sums.sumPlus
local notation "eMinus" => sums.sumMinus
local notation "hPlus₀" => sums.plus₀_smooth
local notation "hPlus₁" => sums.plus₁_smooth
local notation "hMinus₀" => sums.minus₀_smooth
local notation "hMinus₁" => sums.minus₁_smooth
local notation "kPlus" => sums.metricPlus
local notation "kMinus" => sums.metricMinus
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "DD" => sums.cornerPresentationsPlus
local notation "HH" => sums.cornerPresentationsMinus
local notation "KFamily" => sums.cutoffFamily
local notation "hKmodel" => sums.cutoff_blocks
local notation "hKadjmodel" => sums.adjoint_cutoff_blocks
local notation "Φplus" => smoothSectionSumEquiv sums.sumPlus.linearEquiv hPlus₀ hPlus₁
local notation "Φminus" => smoothSectionSumEquiv sums.sumMinus.linearEquiv hMinus₀ hMinus₁

local notation "X₀₀" => g.nativeMetric₀₀.L2SectionSpace η
local notation "X₁₀" => g.nativeMetric₁₀.L2SectionSpace η
local notation "X₀₁" => g.nativeMetric₀₁.L2SectionSpace η
local notation "X₁₁" => g.nativeMetric₁₁.L2SectionSpace η
local notation "epsSeq" => associatedSphereCutoffSequence

variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

local notation "PhiPlus" => coordinates.phiPlus
local notation "PsiMinus" => coordinates.psiMinus
local notation "hPhiPlus" => coordinates.phiPlus_smooth
local notation "hPsiMinus" => coordinates.psiMinus_smooth
local notation "PhiMinus" => kernel.phiMinus
local notation "PsiPlus" => kernel.psiPlus
local notation "hPhiMinus" => kernel.phiMinus_smooth
local notation "hPsiPlus" => kernel.psiPlus_smooth
local notation "Θ₀₀" => kernel.sobolevZero₀₀
local notation "hΘ₀₀" => kernel.sobolevZero₀₀_smooth
local notation "Θ₁₀" => kernel.sobolevZero₁₀
local notation "hΘ₁₀" => kernel.sobolevZero₁₀_smooth
local notation "Θ₀₁" => kernel.sobolevZero₀₁
local notation "hΘ₀₁" => kernel.sobolevZero₀₁_smooth
local notation "Θ₁₁" => kernel.sobolevZero₁₁
local notation "hΘ₁₁" => kernel.sobolevZero₁₁_smooth
local notation "RV₀" => kernel.verticalRealization₀
local notation "hRV₀" => kernel.verticalRealization₀_smooth
local notation "RV₁" => kernel.verticalRealization₁
local notation "hRV₁" => kernel.verticalRealization₁_smooth
local notation "RH₀a" => kernel.horizontalAdjointRealization₀
local notation "hRH₀a" => kernel.horizontalAdjointRealization₀_smooth
local notation "RH₁a" => kernel.horizontalAdjointRealization₁
local notation "hRH₁a" => kernel.horizontalAdjointRealization₁_smooth
local notation "RV₀a" => kernel.verticalAdjointRealization₀
local notation "hRV₀a" => kernel.verticalAdjointRealization₀_smooth
local notation "RV₁a" => kernel.verticalAdjointRealization₁
local notation "hRV₁a" => kernel.verticalAdjointRealization₁_smooth
local notation "hLimitH₀Data" => kernel.horizontal₀_paired_limit
local notation "hLimitH₁Data" => kernel.horizontal₁_paired_limit
local notation "hLimitV₀Data" => kernel.vertical₀_paired_limit
local notation "hLimitV₁Data" => kernel.vertical₁_paired_limit
local notation "B₀₀" => kernel.reverseBound₀₀
local notation "hB₀₀" => kernel.reverseBound₀₀_nonneg
local notation "hReverse₀₀" => kernel.reverseBound₀₀_estimate
local notation "B₁₀" => kernel.reverseBound₁₀
local notation "hB₁₀" => kernel.reverseBound₁₀_nonneg
local notation "hReverse₁₀" => kernel.reverseBound₁₀_estimate
local notation "B₀₁" => kernel.reverseBound₀₁
local notation "hB₀₁" => kernel.reverseBound₀₁_nonneg
local notation "hReverse₀₁" => kernel.reverseBound₀₁_estimate
local notation "B₁₁" => kernel.reverseBound₁₁
local notation "hB₁₁" => kernel.reverseBound₁₁_nonneg
local notation "hReverse₁₁" => kernel.reverseBound₁₁_estimate

-- These terms use the atlas and measure supplied by the current seed.
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  let base := Lean.mkIdent `B
  `(letI : IsSmoothPositiveMeasure (n := $sphereDimension) ν :=
    ($seed).fiberMeasure_smooth
   letI : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n :=
     $sphereDimension) ν
   letI : TopologicalSpace (TotalSpace Unit (E).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : TopologicalSpace (TotalSpace Unit (E').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : TopologicalSpace (TotalSpace Unit (F).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : TopologicalSpace (TotalSpace Unit (F').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : IsFiniteRank (E).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : IsFiniteRank (E').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : IsFiniteRank (F).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : IsFiniteRank (F').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : ∀ x : $base, FiniteDimensional ℂ ((E).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
   letI : ∀ x : $base, FiniteDimensional ℂ ((E').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x
   letI : TopologicalSpace (TotalSpace Unit T) :=
     pullbackTensorTotalTopology πS (E).Fiber D
   letI : TopologicalSpace (TotalSpace Unit U) :=
     pullbackTensorTotalTopology πS (E').Fiber D
   letI : TopologicalSpace (TotalSpace Unit T') :=
     pullbackTensorTotalTopology πS (E).Fiber D'
   letI : TopologicalSpace (TotalSpace Unit U') :=
     pullbackTensorTotalTopology πS (E').Fiber D'
   letI : IsFiniteMeasure $measure :=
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
   letI : TopologicalSpace (TotalSpace Unit (N₀₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₀₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber
   letI : ∀ z : Z, FiniteDimensional ℂ ((E).Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)
   letI : ∀ z : Z, FiniteDimensional ℂ ((E').Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)
   letI : IsFiniteRank D := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ
   letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ'
   letI : ∀ z : Z, FiniteDimensional ℂ (D z) :=
     fun z ↦ finite_fiber («E» := D) z
   letI : ∀ z : Z, FiniteDimensional ℂ (D' z) :=
     fun z ↦ finite_fiber («E» := D') z
   letI : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
   letI : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
   $t)

/-- The original native Sobolev realization of the selected cutoff. -/
def associatedSphereKernelNativeRealizationAt (ε : Eps) :=
  sphereContext%[(KFamily ε).sobolevRealization Dplus Dminus 1 0 (by norm_num)]

/-- The inverse of the selected positive Sobolev coordinate. -/
def associatedSphereKernelSourceCoordinate :=
  coordinates.phiPlus.symm.toContinuousLinearMap

/-- The selected negative zero-order coordinate. -/
def associatedSphereKernelTargetCoordinate :=
  coordinates.psiMinus.toContinuousLinearMap

/-- The native cutoff realization composed with the source coordinate. -/
def associatedSphereKernelCoordinateRealizationSource (ε : Eps) :=
  (associatedSphereKernelNativeRealizationAt s g sums ε).comp
    (associatedSphereKernelSourceCoordinate s g sums coordinates)

/-- The realization of the selected cutoff in the fixed even and odd Sobolev coordinates. -/
def associatedSphereKernelCoordinateRealizationAt (ε : Eps) :=
  (associatedSphereKernelTargetCoordinate s g sums coordinates).comp
    (associatedSphereKernelCoordinateRealizationSource s g sums coordinates ε)

-- Fix the types of each corner separately so the remaining theorem telescope
-- is inferred only once at each stage.
/-- The carrier comparison on the fixed source-source atlas and Hilbert space. -/
def associatedSphereKernelCornerAtlas₀₀ :=
  sphereContext%[PLift.up (@nativeGradedApproximationIndexCarrierComparison
    (n + r) Z inferInstance inferInstance inferInstance
    T inferInstance inferInstance inferInstance X₀₀ inferInstance inferInstance inferInstance)]

/-- The same carrier comparison with the target-source corner fixed. -/
def associatedSphereKernelCornerAtlas₁₀ :=
  sphereContext%[PLift.up (@(associatedSphereKernelCornerAtlas₀₀ s g).down
    U inferInstance inferInstance inferInstance X₁₀ inferInstance inferInstance inferInstance)]

/-- The same carrier comparison with the source-target corner fixed. -/
def associatedSphereKernelCornerAtlas₀₁ :=
  sphereContext%[PLift.up (@(associatedSphereKernelCornerAtlas₁₀ s g).down
    T' inferInstance inferInstance inferInstance X₀₁ inferInstance inferInstance inferInstance)]

/-- The same carrier comparison with all four atlas and Hilbert spaces fixed. -/
def associatedSphereKernelCornerAtlas₁₁ :=
  sphereContext%[PLift.up (@(associatedSphereKernelCornerAtlas₀₁ s g).down
    U' inferInstance inferInstance inferInstance X₁₁ inferInstance inferInstance inferInstance)]

/-- The carrier comparison on the specified native smooth section spaces. -/
def associatedSphereKernelNativeSmoothCarriers :=
  sphereContext%[PLift.up (@(associatedSphereKernelCornerAtlas₁₁ s g).down
    (smoothSections (n := n + r) (r := (N₀₀).rank) (N₀₀).Fiber)
    (smoothSections (n := n + r) (r := (N₁₀).rank) (N₁₀).Fiber)
    (smoothSections (n := n + r) (r := (N₀₁).rank) (N₀₁).Fiber)
    (smoothSections (n := n + r) (r := (N₁₁).rank) (N₁₁).Fiber)
    (smoothSections (n := n + r) (r := (Nplus).rank) (Nplus).Fiber)
    (smoothSections (n := n + r) (r := (Nminus).rank) (Nminus).Fiber)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance)]

/-- The carrier comparison on the four native Sobolev types of the original coordinates. -/
def associatedSphereKernelNativeSobolevTypes :=
  sphereContext%[PLift.up (@(associatedSphereKernelNativeSmoothCarriers s g sums).down
    (associatedSphereKernelPositiveSourceCarrier s g sums).carrier
    (associatedSphereKernelNegativeSourceCarrier s g sums).carrier
    (associatedSphereKernelPositiveTargetCarrier s g sums).carrier
    (associatedSphereKernelNegativeTargetCarrier s g sums).carrier)]

/-- Use the very same normed structures that occur in the prescribed coordinates. -/
def associatedSphereKernelNativeSobolevCarriers :=
  sphereContext%[PLift.up (@(associatedSphereKernelNativeSobolevTypes s g sums).down
    (associatedSphereKernelPositiveSourceCarrier s g sums).additive
    (associatedSphereKernelPositiveSourceCarrier s g sums).scalar
    (associatedSphereKernelNegativeSourceCarrier s g sums).additive
    (associatedSphereKernelNegativeSourceCarrier s g sums).scalar
    (associatedSphereKernelPositiveTargetCarrier s g sums).additive
    (associatedSphereKernelPositiveTargetCarrier s g sums).scalar
    (associatedSphereKernelNegativeTargetCarrier s g sums).additive
    (associatedSphereKernelNegativeTargetCarrier s g sums).scalar)]

end KernelParameter

end AtiyahSinger
