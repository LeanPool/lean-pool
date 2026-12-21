/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelCarriers

/-!
# Bounded realizations and reverse graph estimates for the associated sphere

The bounded operators extend the specified smooth corner maps, with the same
Green inclusions and native sum coordinates. The reverse graph estimates follow
from the invariant full symbols of the operators and their exact adjoints.
-/
@[expose] public noncomputable section


namespace AtiyahSinger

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

/-! ## Canonical models for the native corner data -/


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

local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "l₀₀" => g.atlasMetric₀₀
local notation "e₀₀" => g.nativeIso₀₀
local notation "he₀₀" => g.nativeIso₀₀_smooth
local notation "hi₀₀" => g.nativeIso₀₀_symm_smooth
local notation "hk₀₀" => g.nativeIso₀₀_isometry
local notation "hl₀₀" => g.atlasMetric₀₀_smooth

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "hl₁₀" => g.atlasMetric₁₀_smooth

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "hl₀₁" => g.atlasMetric₀₁_smooth

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "hl₁₁" => g.atlasMetric₁₁_smooth

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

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
local notation "β₀" => g.baseAdjointCutoff₀
local notation "hβ₀" => g.baseAdjointCutoff₀_smooth
local notation "hsβ₀" => g.baseAdjointCutoff₀_support
local notation "hβ₀one" => g.baseAdjointCutoff₀_one
local notation "H₀'" => g.horizontalPieceAdjoint₀
local notation "hH₀formula" => g.horizontalPieceAdjoint₀_formula
local notation "H₀a" => g.horizontalAdjoint₀
local notation "hH₀sum" => g.horizontalAdjoint₀_sum
local notation "V₀a" => g.verticalAdjoint₀
local notation "β₁" => g.baseAdjointCutoff₁
local notation "hβ₁" => g.baseAdjointCutoff₁_smooth
local notation "hsβ₁" => g.baseAdjointCutoff₁_support
local notation "hβ₁one" => g.baseAdjointCutoff₁_one
local notation "H₁'" => g.horizontalPieceAdjoint₁
local notation "hH₁formula" => g.horizontalPieceAdjoint₁_formula
local notation "H₁a" => g.horizontalAdjoint₁
local notation "hH₁sum" => g.horizontalAdjoint₁_sum
local notation "V₁a" => g.verticalAdjoint₁
local notation "i₀₀" => g.inclusion₀₀
local notation "hkPure₀₀" => g.nativeIso₀₀_pairing_tmul
local notation "i₁₀" => g.inclusion₁₀
local notation "hkPure₁₀" => g.nativeIso₁₀_pairing_tmul
local notation "i₀₁" => g.inclusion₀₁
local notation "hkPure₀₁" => g.nativeIso₀₁_pairing_tmul
local notation "i₁₁" => g.inclusion₁₁
local notation "hkPure₁₁" => g.nativeIso₁₁_pairing_tmul
/- The selected data are shared with the cutoff and equality files. -/
local notation "Rq" => associatedSphereFiberQuantization s
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
local notation "ePlus" => sums.sumPlus
local notation "eMinus" => sums.sumMinus
local notation "hPlus₀" => sums.plus₀_smooth
local notation "hPlus₁" => sums.plus₁_smooth
local notation "hMinus₀" => sums.minus₀_smooth
local notation "hMinus₁" => sums.minus₁_smooth
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "DD" => sums.cornerPresentationsPlus
local notation "HH" => sums.cornerPresentationsMinus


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

/-- The original smooth positive sphere measure. -/
local instance kernelRealizationsSphereMeasureSmooth : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelRealizationsSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelRealizationsBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelRealizationsBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelRealizationsSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelRealizationsSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelRealizationsBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelRealizationsBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelRealizationsSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelRealizationsSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelRealizationsBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelRealizationsBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelRealizationsSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelRealizationsSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelRealizationsSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelRealizationsTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelRealizationsSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelRealizationsTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelRealizationsNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelRealizationsNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelRealizationsNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelRealizationsNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelRealizationsPulledBackBaseSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelRealizationsPulledBackBaseTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelRealizationsAssociatedSourceFiniteRank : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelRealizationsAssociatedTargetFiniteRank : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelRealizationsAssociatedSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelRealizationsAssociatedTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelRealizationsNativeEvenTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelRealizationsNativeOddTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

private def associatedSphereKernelChoiceData {Witness : Type*} {predicate : Witness → Prop}
    (witnesses : ∃ item, predicate item) : {item : Witness // predicate item} :=
  ⟨witnesses.choose, witnesses.choose_spec⟩

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelVertical₀ : sphereContext%[
    ∃ R : AssociatedSphereKernelVertical₀Type s g, associatedSphereKernelVerticalSmooth₀ s g R] :=
  sphereContext%[by
    have hQqa : (QA).principalSymbol = atlasGlobalPrincipalSymbolClass A A' 1 qa :=
      (Q).principalSymbol_toAtlasPseudodifferentialOperator qfull hQpr
    have extension := exists_associatedSphereTensorVertical_sobolevExtension
      (a := (E).rank) S (E).Fiber F F' σ σ' hσ hσ' k k' ν L₀ L₁ JV b hJV
      QA hQA qa hQqa Rq Li Li₁ l₀₀ hl₀₀ l₀₁ hl₀₁ N₀₀ N₀₁ k₀₀ k₀₁ η
      e₀₀ he₀₀ hi₀₀ e₀₁ he₀₁ hi₀₁ hk₀₀ hk₀₁
    delta associatedSphereKernelVerticalSmooth₀
      AssociatedSphereGreenSelection.vertical₀ AssociatedSphereGreenPair.vertical₀
    exact extension]

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelVertical₁ : sphereContext%[
    ∃ R : AssociatedSphereKernelVertical₁Type s g, associatedSphereKernelVerticalSmooth₁ s g R] :=
  sphereContext%[by
    have hQqa : (QA).principalSymbol = atlasGlobalPrincipalSymbolClass A A' 1 qa :=
      (Q).principalSymbol_toAtlasPseudodifferentialOperator qfull hQpr
    have extension := exists_associatedSphereTensorVertical_sobolevExtension
      (a := (E').rank) S (E').Fiber F F' σ σ' hσ hσ' k k' ν L₀ L₁ JV' b hJV'
      QA hQA qa hQqa Rq Lo Lo₁ l₁₀ hl₁₀ l₁₁ hl₁₁ N₁₀ N₁₁ k₁₀ k₁₁ η
      e₁₀ he₁₀ hi₁₀ e₁₁ he₁₁ hi₁₁ hk₁₀ hk₁₁
    delta associatedSphereKernelVerticalSmooth₁
      AssociatedSphereGreenSelection.vertical₁ AssociatedSphereGreenPair.vertical₁
    exact extension]

private def associatedSphereKernelAdjointRepresentation :=
  sphereContext%[associatedSphereKernelChoiceData (JA).isPseudodifferentialOperator]

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelVerticalAdjoint₀ : sphereContext%[
    ∃ R : AssociatedSphereKernelVerticalAdjoint₀Type s g,
      associatedSphereKernelVerticalAdjointSmooth₀ s g R] :=
  sphereContext%[by
    let representation := associatedSphereKernelAdjointRepresentation s
    let Jsize := representation.val
    let Jpieces := representation.property.choose
    have hJpieces := representation.property.choose_spec
    let ja := ∑ j : Fin Jsize, (Jpieces j).globalSymbol
    have hja : (JA).principalSymbol = atlasGlobalPrincipalSymbolClass A' A 1 ja :=
      (JA).principalSymbol_eq_of_representation Jsize Jpieces hJpieces
    let Rja := Classical.choice (nonempty_atlasQuantizationPresentation A' A)
    have extension := exists_associatedSphereTensorVertical_sobolevExtension
      (a := (E).rank) S (E).Fiber F' F σ' σ hσ' hσ k' k ν L₁ L₀ JV b hJV
      JA hJA ja hja Rja Li₁ Li l₀₁ hl₀₁ l₀₀ hl₀₀ N₀₁ N₀₀ k₀₁ k₀₀ η
      e₀₁ he₀₁ hi₀₁ e₀₀ he₀₀ hi₀₀ hk₀₁ hk₀₀
    delta associatedSphereKernelVerticalAdjointSmooth₀
      AssociatedSphereGreenSelection.verticalAdjoint₀ AssociatedSphereGreenPair.verticalAdjoint₀
    exact extension]

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelVerticalAdjoint₁ : sphereContext%[
    ∃ R : AssociatedSphereKernelVerticalAdjoint₁Type s g,
      associatedSphereKernelVerticalAdjointSmooth₁ s g R] :=
  sphereContext%[by
    let representation := associatedSphereKernelAdjointRepresentation s
    let Jsize := representation.val
    let Jpieces := representation.property.choose
    have hJpieces := representation.property.choose_spec
    let ja := ∑ j : Fin Jsize, (Jpieces j).globalSymbol
    have hja : (JA).principalSymbol = atlasGlobalPrincipalSymbolClass A' A 1 ja :=
      (JA).principalSymbol_eq_of_representation Jsize Jpieces hJpieces
    let Rja := Classical.choice (nonempty_atlasQuantizationPresentation A' A)
    have extension := exists_associatedSphereTensorVertical_sobolevExtension
      (a := (E').rank) S (E').Fiber F' F σ' σ hσ' hσ k' k ν L₁ L₀ JV' b hJV'
      JA hJA ja hja Rja Lo₁ Lo l₁₁ hl₁₁ l₁₀ hl₁₀ N₁₁ N₁₀ k₁₁ k₁₀ η
      e₁₁ he₁₁ hi₁₁ e₁₀ he₁₀ hi₁₀ hk₁₁ hk₁₀
    delta associatedSphereKernelVerticalAdjointSmooth₁
      AssociatedSphereGreenSelection.verticalAdjoint₁ AssociatedSphereGreenPair.verticalAdjoint₁
    exact extension]

private def associatedSphereKernelPhiMinusData :=
  sphereContext%[associatedSphereKernelChoiceData
    (exists_sobolevEquiv_of_atlas_native_sum (μ := η)
      A₁₀ Lo A₀₁ Li₁ N₁₀ N₀₁ Nminus (HH 0) (HH 1) Dminus 1
      e₁₀ he₁₀ hi₁₀ e₀₁ he₀₁ hi₀₁ (eMinus).linearEquiv hMinus₀ hMinus₁)]

private theorem associatedSphereKernelPhiMinusData_smooth : sphereContext%[
    associatedSphereKernelPhiMinusSmooth s g sums
      (associatedSphereKernelPhiMinusData s g sums).val] :=
  sphereContext%[by
    intro a w
    let coordinate := associatedSphereKernelPhiMinusData s g sums
    have exact_value := coordinate.property a w
    delta associatedSphereKernelPhiMinusSmooth
      AssociatedSphereGreenSelection.sectionEquiv₁₀ AssociatedSphereGreenSelection.sectionEquiv₀₁
      AssociatedSphereGreenPair.sectionEquiv₁₀ AssociatedSphereGreenPair.sectionEquiv₀₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exact_value]

/-- Obtain the prescribed first-order odd sum coordinate. -/
theorem exists_associatedSphereKernelPhiMinus : sphereContext%[
    ∃ Φ : AssociatedSphereKernelPhiMinusType s g sums,
      associatedSphereKernelPhiMinusSmooth s g sums Φ] :=
  sphereContext%[⟨(associatedSphereKernelPhiMinusData s g sums).val,
    associatedSphereKernelPhiMinusData_smooth s g sums⟩]

private theorem exists_second_kernel_coordinate {First : Type*} {Second : Type*}
    {firstProperty : First → Prop} {secondProperty : Second → Prop}
    (coordinates : ∃ first second, firstProperty first ∧ secondProperty second) :
    ∃ second, secondProperty second := by
  obtain ⟨_, second, _, hsecond⟩ := coordinates
  exact ⟨second, hsecond⟩

/-- Obtain the prescribed zero-order even sum coordinate. -/
theorem exists_associatedSphereKernelPsiPlus : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
      (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      ∃ Ψ : AssociatedSphereKernelPsiPlusType s g sums,
        associatedSphereKernelPsiPlusSmooth s g sums Ψ] :=
  sphereContext%[by
    intro Θ₀₀ Θ₁₁ hΘ₀₀ hΘ₁₁
    have coordinates := exists_sobolev_and_nativeL2_coordinates_of_atlas_native_sum (μ := η)
        A₀₀ Li A₁₁ Lo₁ N₀₀ N₁₁ Nplus (DD 0) (DD 1) Dplus
        Θ₀₀ Θ₁₁ i₀₀ i₁₁ hΘ₀₀ hΘ₁₁
        e₀₀ he₀₀ hi₀₀ e₁₁ he₁₁ hi₁₁ (ePlus).linearEquiv hPlus₀ hPlus₁
    delta associatedSphereKernelPsiPlusSmooth
      AssociatedSphereGreenSelection.sectionEquiv₀₀ AssociatedSphereGreenSelection.sectionEquiv₁₁
      AssociatedSphereGreenPair.sectionEquiv₀₀ AssociatedSphereGreenPair.sectionEquiv₁₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_second_kernel_coordinate coordinates]

private def associatedSphereKernelAdjointLocalization₀ :=
  sphereContext%[associatedSphereKernelChoiceData
    ((C).exists_exact_horizontalAdjoint_localization S (E).Fiber A σ (E').Fiber
      h h' hA β₀ hβ₀ hsβ₀ hβ₀one H₀' hH₀formula)]

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelHorizontalAdjoint₀ : sphereContext%[
    ∃ R : AssociatedSphereKernelHorizontalAdjoint₀Type s g,
      associatedSphereKernelHorizontalAdjointSmooth₀ s g R] :=
  sphereContext%[by
    let rowAdj := associatedSphereKernelAdjointLocalization₀ s g
    let CAdj₀ := rowAdj.val
    have hCAdj₀lift : CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA = H₀a :=
      rowAdj.property.2.trans (hH₀sum).symm
    let rowH₀a := fiveChoiceData (
      CAdj₀.exists_horizontalLift_native_regularization
        S (E').Fiber A σ (E).Fiber hA JH Lo Li η
        N₁₀ N₀₀ e₁₀ e₀₀ he₁₀ hi₁₀ he₀₀ hi₀₀)
    let RH₀a := rowH₀a.val.1
    have hRH₀aRaw := rowH₀a.property.1
    have hRH₀a (u : (A₁₀).smoothSections) :
        RH₀a ((Lo).smoothToSobolev 1 u) = (Li).smoothToSobolev 0 (H₀a u) := by
      -- First retain the raw extension formula for this exact localization and map.
      have hRaw : RH₀a ((Lo).smoothToSobolev 1 u) =
          (Li).smoothToSobolev 0
            (CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA u) :=
        hRH₀aRaw u
      -- Apply the known operator equality only through the required Sobolev inclusion.
      have hTarget :
          (Li).smoothToSobolev 0
            (CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA u) =
              (Li).smoothToSobolev 0 (H₀a u) :=
        congrArg (fun op : (A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections ↦
          (Li).smoothToSobolev 0 (op u)) hCAdj₀lift
      exact hRaw.trans hTarget
    exact ⟨RH₀a, hRH₀a⟩]

private def associatedSphereKernelAdjointLocalization₁ :=
  sphereContext%[associatedSphereKernelChoiceData
    ((C).exists_exact_horizontalAdjoint_localization S (E).Fiber A' σ' (E').Fiber
      h h' hA' β₁ hβ₁ hsβ₁ hβ₁one H₁' hH₁formula)]

/-- Construct the prescribed bounded realization on the original atlas corner. -/
theorem exists_associatedSphereKernelHorizontalAdjoint₁ : sphereContext%[
    ∃ R : AssociatedSphereKernelHorizontalAdjoint₁Type s g,
      associatedSphereKernelHorizontalAdjointSmooth₁ s g R] :=
  sphereContext%[by
    let rowAdj := associatedSphereKernelAdjointLocalization₁ s g
    let CAdj₁ := rowAdj.val
    have hCAdj₁lift : CAdj₁.horizontalLift S (E').Fiber A' σ' (E).Fiber hA' = H₁a :=
      rowAdj.property.2.trans (hH₁sum).symm
    let rowH₁a := fiveChoiceData (
      CAdj₁.exists_horizontalLift_native_regularization
        S (E').Fiber A' σ' (E).Fiber hA' JH' Lo₁ Li₁ η
        N₁₁ N₀₁ e₁₁ e₀₁ he₁₁ hi₁₁ he₀₁ hi₀₁)
    let RH₁a := rowH₁a.val.1
    have hRH₁aRaw := rowH₁a.property.1
    have hRH₁a (u : (A₁₁).smoothSections) :
        RH₁a ((Lo₁).smoothToSobolev 1 u) = (Li₁).smoothToSobolev 0 (H₁a u) := by
      -- The second row retains its original atlas and native choices as well.
      have hRaw : RH₁a ((Lo₁).smoothToSobolev 1 u) =
          (Li₁).smoothToSobolev 0
            (CAdj₁.horizontalLift S (E').Fiber A' σ' (E).Fiber hA' u) :=
        hRH₁aRaw u
      have hTarget :
          (Li₁).smoothToSobolev 0
            (CAdj₁.horizontalLift S (E').Fiber A' σ' (E).Fiber hA' u) =
              (Li₁).smoothToSobolev 0 (H₁a u) :=
        congrArg (fun op : (A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections ↦
          (Li₁).smoothToSobolev 0 (op u)) hCAdj₁lift
      exact hRaw.trans hTarget
    exact ⟨RH₁a, hRH₁a⟩]

/-- Obtain the reverse graph estimate for the original corner from ellipticity. -/
theorem exists_associatedSphereKernelReverseEstimate₀₀ : sphereContext%[
    ∃ bound : ℝ, 0 ≤ bound ∧ associatedSphereKernelReverseEstimate₀₀ s g bound] :=
  sphereContext%[by
    have hReverse₀₀Data := associated_joint_reverse_bound_of_invariant_full_symbol
      S μ E E' F F' σ σ' hσ hσ' ν k k' hk hk'
      Q hQ qfull hQpr hqfixed hqfull C hCell h h'
      Li l₀₀ hl₀₀ l₁₀ hl₁₀ l₀₁ hl₀₁
      N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁ η
      e₀₀ he₀₀ hi₀₀ e₁₀ he₁₀ hi₁₀
      e₀₁ he₀₁ hi₀₁ e₁₁ he₁₁ hi₁₁
      hk₀₀ hk₁₀ hk₀₁ hkPure₀₀ hkPure₁₀ hkPure₀₁ hkPure₁₁
    let B₀₀ : ℝ := hReverse₀₀Data.choose
    have hB₀₀ : 0 ≤ B₀₀ := hReverse₀₀Data.choose_spec.1
    have hReverse₀₀ (w : (A₀₀).smoothSections) :
        ‖(Li).smoothToSobolev 1 w‖ ≤ B₀₀ *
          (‖i₀₀ w‖ + ‖i₁₀ (H₀ w)‖ + ‖i₀₁ (V₀ w)‖) := by
      exact hReverse₀₀Data.choose_spec.2 w
    exact ⟨B₀₀, hB₀₀, hReverse₀₀⟩]

/-- Obtain the reverse graph estimate for the original corner from ellipticity. -/
theorem exists_associatedSphereKernelReverseEstimate₁₀ : sphereContext%[
    ∃ bound : ℝ, 0 ≤ bound ∧ associatedSphereKernelReverseEstimate₁₀ s g bound] :=
  sphereContext%[by
    let rowAdj := associatedSphereKernelAdjointLocalization₀ s g
    let CAdj₀ := rowAdj.val
    have hCAdj₀base := rowAdj.property.1
    have hCAdj₀lift : CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA = H₀a :=
      rowAdj.property.2.trans (hH₀sum).symm
    have hCAdj₀ell : CAdj₀.baseOperator.IsElliptic := by
      rw [hCAdj₀base]
      exact ((C).baseOperator.isElliptic_metricFormalAdjoint_iff h h').mpr hCell
    have hReverse₁₀Data := associated_joint_reverse_bound_of_invariant_full_symbol
      S μ E' E F F' σ σ' hσ hσ' ν k k' hk hk'
      Q hQ qfull hQpr hqfixed hqfull CAdj₀ hCAdj₀ell h' h
      Lo l₁₀ hl₁₀ l₀₀ hl₀₀ l₁₁ hl₁₁
      N₁₀ N₀₀ N₁₁ N₀₁ k₁₀ k₀₀ k₁₁ k₀₁ η
      e₁₀ he₁₀ hi₁₀ e₀₀ he₀₀ hi₀₀
      e₁₁ he₁₁ hi₁₁ e₀₁ he₀₁ hi₀₁
      hk₁₀ hk₀₀ hk₁₁ hkPure₁₀ hkPure₀₀ hkPure₁₁ hkPure₀₁
    let B₁₀ : ℝ := hReverse₁₀Data.choose
    have hB₁₀ : 0 ≤ B₁₀ := hReverse₁₀Data.choose_spec.1
    have hReverse₁₀ (w : (A₁₀).smoothSections) :
        ‖(Lo).smoothToSobolev 1 w‖ ≤ B₁₀ *
          (‖i₁₀ w‖ + ‖i₀₀ (H₀a w)‖ + ‖i₁₁ (V₁ w)‖) := by
      -- Keep the same native estimate and replace only its horizontal operator.
      have hraw : ‖(Lo).smoothToSobolev 1 w‖ ≤ B₁₀ *
          (‖i₁₀ w‖ + ‖i₀₀ (CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA w)‖ + ‖i₁₁ (V₁ w)‖) :=
        hReverse₁₀Data.choose_spec.2 w
      have hright : B₁₀ *
          (‖i₁₀ w‖ + ‖i₀₀ (CAdj₀.horizontalLift S (E').Fiber A σ (E).Fiber hA w)‖ + ‖i₁₁ (V₁ w)‖) =
          B₁₀ * (‖i₁₀ w‖ + ‖i₀₀ (H₀a w)‖ + ‖i₁₁ (V₁ w)‖) :=
        congrArg (fun horiz : (A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections ↦
          B₁₀ * (‖i₁₀ w‖ + ‖i₀₀ (horiz w)‖ + ‖i₁₁ (V₁ w)‖)) hCAdj₀lift
      exact hraw.trans_eq hright
    exact ⟨B₁₀, hB₁₀, hReverse₁₀⟩]

/-- Obtain the reverse graph estimate for the original corner from ellipticity. -/
theorem exists_associatedSphereKernelReverseEstimate₀₁ : sphereContext%[
    ∃ bound : ℝ, 0 ≤ bound ∧ associatedSphereKernelReverseEstimate₀₁ s g bound] :=
  sphereContext%[by
    let Qadj := (Q).metricFormalAdjoint k k'
    have hQadj := (Q).isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hνinv hQ
    let qAdj := (k).symbolSpaceAdjoint k' qfull
    have hQadjpr : Qadj.principalSymbol =
        globalPrincipalSymbolClass (F').Fiber (F).Fiber 1 qAdj := by
      rw [(Q).principalSymbol_metricFormalAdjoint, hQpr, (k).principalSymbolAdjoint_class]
    have hqAdjfixed := (k).symbolAdjoint_fixed IG σ σ' k' hk hk' (qfull).val hqfixed
    have hqAdjfull := (Qadj.isElliptic_iff_of_principalSymbol_eq qAdj hQadjpr).mp
      (((Q).isElliptic_metricFormalAdjoint_iff k k').mpr hQell)
    have hReverse₀₁Data := associated_joint_reverse_bound_of_invariant_full_symbol
      S μ E E' F' F σ' σ hσ' hσ ν k' k hk' hk
      Qadj hQadj qAdj hQadjpr hqAdjfixed hqAdjfull C hCell h h'
      Li₁ l₀₁ hl₀₁ l₁₁ hl₁₁ l₀₀ hl₀₀
      N₀₁ N₁₁ N₀₀ N₁₀ k₀₁ k₁₁ k₀₀ k₁₀ η
      e₀₁ he₀₁ hi₀₁ e₁₁ he₁₁ hi₁₁
      e₀₀ he₀₀ hi₀₀ e₁₀ he₁₀ hi₁₀
      hk₀₁ hk₁₁ hk₀₀ hkPure₀₁ hkPure₁₁ hkPure₀₀ hkPure₁₀
    let B₀₁ : ℝ := hReverse₀₁Data.choose
    have hB₀₁ : 0 ≤ B₀₁ := hReverse₀₁Data.choose_spec.1
    have hReverse₀₁ (w : (A₀₁).smoothSections) :
        ‖(Li₁).smoothToSobolev 1 w‖ ≤ B₀₁ *
          (‖i₀₁ w‖ + ‖i₁₁ (H₁ w)‖ + ‖i₀₀ (V₀a w)‖) := by
      exact hReverse₀₁Data.choose_spec.2 w
    exact ⟨B₀₁, hB₀₁, hReverse₀₁⟩]

private theorem associatedSphereKernelReverseEstimate₁₁Raw : sphereContext%[
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ w : (A₁₁).smoothSections,
      ‖(Lo₁).smoothToSobolev 1 w‖ ≤ bound *
        (‖i₁₁ w‖ + ‖i₀₁ ((associatedSphereKernelAdjointLocalization₁ s g).val.horizontalLift
          S (E').Fiber A' σ' (E).Fiber hA' w)‖ + ‖i₁₀ (V₁a w)‖)] :=
  sphereContext%[by
    let Qadj := (Q).metricFormalAdjoint k k'
    have hQadj := (Q).isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hνinv hQ
    let qAdj := (k).symbolSpaceAdjoint k' qfull
    have hQadjpr : Qadj.principalSymbol =
        globalPrincipalSymbolClass (F').Fiber (F).Fiber 1 qAdj := by
      rw [(Q).principalSymbol_metricFormalAdjoint, hQpr, (k).principalSymbolAdjoint_class]
    have hqAdjfixed := (k).symbolAdjoint_fixed IG σ σ' k' hk hk' (qfull).val hqfixed
    have hqAdjfull := (Qadj.isElliptic_iff_of_principalSymbol_eq qAdj hQadjpr).mp
      (((Q).isElliptic_metricFormalAdjoint_iff k k').mpr hQell)
    let rowAdj := associatedSphereKernelAdjointLocalization₁ s g
    let CAdj₁ := rowAdj.val
    have hCAdj₁base := rowAdj.property.1
    have hCAdj₁ell : CAdj₁.baseOperator.IsElliptic := by
      rw [hCAdj₁base]
      exact ((C).baseOperator.isElliptic_metricFormalAdjoint_iff h h').mpr hCell
    have hReverse₁₁Data := associated_joint_reverse_bound_of_invariant_full_symbol
      S μ E' E F' F σ' σ hσ' hσ ν k' k hk' hk
      Qadj hQadj qAdj hQadjpr hqAdjfixed hqAdjfull CAdj₁ hCAdj₁ell h' h
      Lo₁ l₁₁ hl₁₁ l₀₁ hl₀₁ l₁₀ hl₁₀
      N₁₁ N₀₁ N₁₀ N₀₀ k₁₁ k₀₁ k₁₀ k₀₀ η
      e₁₁ he₁₁ hi₁₁ e₀₁ he₀₁ hi₀₁
      e₁₀ he₁₀ hi₁₀ e₀₀ he₀₀ hi₀₀
      hk₁₁ hk₀₁ hk₁₀ hkPure₁₁ hkPure₀₁ hkPure₁₀ hkPure₀₀
    let bound := hReverse₁₁Data.choose
    refine ⟨bound, hReverse₁₁Data.choose_spec.1, ?_⟩
    intro w
    exact hReverse₁₁Data.choose_spec.2 w]

/-- Obtain the reverse graph estimate for the original corner from ellipticity. -/
theorem exists_associatedSphereKernelReverseEstimate₁₁ : sphereContext%[
    ∃ bound : ℝ, 0 ≤ bound ∧ associatedSphereKernelReverseEstimate₁₁ s g bound] :=
  sphereContext%[by
    let rowAdj := associatedSphereKernelAdjointLocalization₁ s g
    let CAdj₁ := rowAdj.val
    have hCAdj₁lift : CAdj₁.horizontalLift S (E').Fiber A' σ' (E).Fiber hA' = H₁a :=
      rowAdj.property.2.trans (hH₁sum).symm
    let boundData := associatedSphereKernelReverseEstimate₁₁Raw s g
    let B₁₁ : ℝ := boundData.choose
    refine ⟨B₁₁, boundData.choose_spec.1, ?_⟩
    intro w
    have hraw := boundData.choose_spec.2 w
    have hright : B₁₁ *
        (‖i₁₁ w‖ + ‖i₀₁ (CAdj₁.horizontalLift S (E').Fiber A' σ' (E).Fiber hA' w)‖ +
          ‖i₁₀ (V₁a w)‖) =
        B₁₁ * (‖i₁₁ w‖ + ‖i₀₁ (H₁a w)‖ + ‖i₁₀ (V₁a w)‖) :=
      congrArg (fun horiz : (A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections ↦
        B₁₁ * (‖i₁₁ w‖ + ‖i₀₁ (horiz w)‖ + ‖i₁₀ (V₁a w)‖)) hCAdj₁lift
    exact hraw.trans_eq hright]


end KernelWitnessTypes

end AtiyahSinger
