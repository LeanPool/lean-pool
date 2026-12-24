/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelData

/-!
# Fixed native data for the paired corner approximation theorem

The smooth metric pairings are transported to the native models. The general
residual-paired-limit theorem is specialized to these atlas models, their
zero-order completions and prescribed bounded realizations.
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
local notation "ν" => s.fiberMeasure
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

/-! ## Canonical models for the native corner data -/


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

variable (g : AssociatedSphereGreenSelection s)


local notation "N₀₀" => g.native₀₀
local notation "k₀₀" => g.nativeMetric₀₀
local notation "l₀₀" => g.atlasMetric₀₀
local notation "e₀₀" => g.nativeIso₀₀
local notation "he₀₀" => g.nativeIso₀₀_smooth
local notation "hi₀₀" => g.nativeIso₀₀_symm_smooth
local notation "hk₀₀" => g.nativeIso₀₀_isometry
local notation "S₀₀" => g.sectionEquiv₀₀

local notation "N₁₀" => g.native₁₀
local notation "k₁₀" => g.nativeMetric₁₀
local notation "l₁₀" => g.atlasMetric₁₀
local notation "e₁₀" => g.nativeIso₁₀
local notation "he₁₀" => g.nativeIso₁₀_smooth
local notation "hi₁₀" => g.nativeIso₁₀_symm_smooth
local notation "hk₁₀" => g.nativeIso₁₀_isometry
local notation "S₁₀" => g.sectionEquiv₁₀

local notation "N₀₁" => g.native₀₁
local notation "k₀₁" => g.nativeMetric₀₁
local notation "l₀₁" => g.atlasMetric₀₁
local notation "e₀₁" => g.nativeIso₀₁
local notation "he₀₁" => g.nativeIso₀₁_smooth
local notation "hi₀₁" => g.nativeIso₀₁_symm_smooth
local notation "hk₀₁" => g.nativeIso₀₁_isometry
local notation "S₀₁" => g.sectionEquiv₀₁

local notation "N₁₁" => g.native₁₁
local notation "k₁₁" => g.nativeMetric₁₁
local notation "l₁₁" => g.atlasMetric₁₁
local notation "e₁₁" => g.nativeIso₁₁
local notation "he₁₁" => g.nativeIso₁₁_smooth
local notation "hi₁₁" => g.nativeIso₁₁_symm_smooth
local notation "hk₁₁" => g.nativeIso₁₁_isometry
local notation "S₁₁" => g.sectionEquiv₁₁

local notation "Li" => g.presentation₀₀
local notation "Lo" => g.presentation₁₀
local notation "Li₁" => g.presentation₀₁
local notation "Lo₁" => g.presentation₁₁
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "H₀a" => g.horizontalAdjoint₀
local notation "V₀a" => g.verticalAdjoint₀
local notation "H₁a" => g.horizontalAdjoint₁
local notation "V₁a" => g.verticalAdjoint₁
/- The selected data are shared with the cutoff and equality files. -/
local notation "RH₀" => associatedSphereHorizontalRealization₀ s g
local notation "RH₁" => associatedSphereHorizontalRealization₁ s g
local notation "WR₀" => associatedSphereVerticalResidualRealization₀ s g
local notation "WR₁" => associatedSphereVerticalResidualRealization₁ s g
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus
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
local instance kernelPairedCoreSphereMeasureSmooth : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelPairedCoreSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelPairedCoreBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelPairedCoreBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelPairedCoreSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelPairedCoreSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelPairedCoreBaseSourceFiniteRank : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelPairedCoreBaseTargetFiniteRank : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelPairedCoreSphereSourceFiniteRank : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelPairedCoreSphereTargetFiniteRank : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelPairedCoreBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelPairedCoreBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelPairedCoreSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelPairedCoreSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelPairedCoreSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelPairedCoreTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelPairedCoreSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelPairedCoreTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelPairedCoreNativeSourceSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelPairedCoreNativeTargetSourceTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelPairedCoreNativeSourceTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelPairedCoreNativeTargetTargetTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelPairedCorePulledBackBaseSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelPairedCorePulledBackBaseTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelPairedCoreAssociatedSourceFiniteRank : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelPairedCoreAssociatedTargetFiniteRank : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelPairedCoreAssociatedSourceFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelPairedCoreAssociatedTargetFiniteDimensional
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelPairedCoreNativeEvenTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelPairedCoreNativeOddTopology :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

/-- The native metric pairing agrees with the original atlas metric on smooth sections. -/
theorem associatedSphereKernelNativePairing₀₀ : sphereContext%[
    ∀ (u v : (A₀₀).smoothSections),
      (k₀₀).sectionPairing η (S₀₀ u) (S₀₀ v) =
        ∫ z, ((l₀₀).toCore z).inner (u.val z) (v.val z) ∂η] :=
  sphereContext%[by
    intro u v
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₀₀ z (u.val z) (v.val z)]

/-- The native metric pairing agrees with the original atlas metric on smooth sections. -/
theorem associatedSphereKernelNativePairing₁₀ : sphereContext%[
    ∀ (u v : (A₁₀).smoothSections),
      (k₁₀).sectionPairing η (S₁₀ u) (S₁₀ v) =
        ∫ z, ((l₁₀).toCore z).inner (u.val z) (v.val z) ∂η] :=
  sphereContext%[by
    intro u v
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₁₀ z (u.val z) (v.val z)]

/-- The native metric pairing agrees with the original atlas metric on smooth sections. -/
theorem associatedSphereKernelNativePairing₀₁ : sphereContext%[
    ∀ (u v : (A₀₁).smoothSections),
      (k₀₁).sectionPairing η (S₀₁ u) (S₀₁ v) =
        ∫ z, ((l₀₁).toCore z).inner (u.val z) (v.val z) ∂η] :=
  sphereContext%[by
    intro u v
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₀₁ z (u.val z) (v.val z)]

/-- The native metric pairing agrees with the original atlas metric on smooth sections. -/
theorem associatedSphereKernelNativePairing₁₁ : sphereContext%[
    ∀ (u v : (A₁₁).smoothSections),
      (k₁₁).sectionPairing η (S₁₁ u) (S₁₁ v) =
        ∫ z, ((l₁₁).toCore z).inner (u.val z) (v.val z) ∂η] :=
  sphereContext%[by
    intro u v
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₁₁ z (u.val z) (v.val z)]

include sums in
/-- The residual-paired-limit theorem over the prescribed atlas and native corner models. -/
theorem associatedSphereKernelHorizontalLimitCore₀ : sphereContext%[
    HasAtlasNativeResidualPairedLimitComparison.{0, _, _, _, _, _} η A₀₀ A₁₀ Li Lo
      N₀₀ N₁₀ k₀₀ k₁₀ S₀₀ S₁₀] :=
  sphereContext%[by
    delta AssociatedSphereGreenSelection.sectionEquiv₀₀
      AssociatedSphereGreenSelection.sectionEquiv₁₀
      AssociatedSphereGreenPair.sectionEquiv₀₀ AssociatedSphereGreenPair.sectionEquiv₁₀
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_atlas_native_residual_paired_limit.{0, _, _, _, _, _} η A₀₀ A₁₀ Li Lo
      N₀₀ N₁₀ k₀₀ k₁₀ (DD 0) (HH 0) e₀₀ e₁₀ he₀₀ hi₀₀ he₁₀ hi₁₀]

include sums in
/-- The residual-paired-limit theorem over the prescribed atlas and native corner models. -/
theorem associatedSphereKernelHorizontalLimitCore₁ : sphereContext%[
    HasAtlasNativeResidualPairedLimitComparison.{0, _, _, _, _, _} η A₀₁ A₁₁ Li₁ Lo₁
      N₀₁ N₁₁ k₀₁ k₁₁ S₀₁ S₁₁] :=
  sphereContext%[by
    delta AssociatedSphereGreenSelection.sectionEquiv₀₁
      AssociatedSphereGreenSelection.sectionEquiv₁₁
      AssociatedSphereGreenPair.sectionEquiv₀₁ AssociatedSphereGreenPair.sectionEquiv₁₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_atlas_native_residual_paired_limit.{0, _, _, _, _, _} η A₀₁ A₁₁ Li₁ Lo₁
      N₀₁ N₁₁ k₀₁ k₁₁ (HH 1) (DD 1) e₀₁ e₁₁ he₀₁ hi₀₁ he₁₁ hi₁₁]

include sums in
/-- The residual-paired-limit theorem over the prescribed atlas and native corner models. -/
theorem associatedSphereKernelVerticalLimitCore₀ : sphereContext%[
    HasAtlasNativeResidualPairedLimitComparison.{0, _, _, _, _, _} η A₀₀ A₀₁ Li Li₁
      N₀₀ N₀₁ k₀₀ k₀₁ S₀₀ S₀₁] :=
  sphereContext%[by
    delta AssociatedSphereGreenSelection.sectionEquiv₀₀
      AssociatedSphereGreenSelection.sectionEquiv₀₁
      AssociatedSphereGreenPair.sectionEquiv₀₀ AssociatedSphereGreenPair.sectionEquiv₀₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_atlas_native_residual_paired_limit.{0, _, _, _, _, _} η A₀₀ A₀₁ Li Li₁
      N₀₀ N₀₁ k₀₀ k₀₁ (DD 0) (HH 1) e₀₀ e₀₁ he₀₀ hi₀₀ he₀₁ hi₀₁]

include sums in
/-- The residual-paired-limit theorem over the prescribed atlas and native corner models. -/
theorem associatedSphereKernelVerticalLimitCore₁ : sphereContext%[
    HasAtlasNativeResidualPairedLimitComparison.{0, _, _, _, _, _} η A₁₀ A₁₁ Lo Lo₁
      N₁₀ N₁₁ k₁₀ k₁₁ S₁₀ S₁₁] :=
  sphereContext%[by
    delta AssociatedSphereGreenSelection.sectionEquiv₁₀
      AssociatedSphereGreenSelection.sectionEquiv₁₁
      AssociatedSphereGreenPair.sectionEquiv₁₀ AssociatedSphereGreenPair.sectionEquiv₁₁
      SmoothAtlasNativeComparison.sectionEquiv
    exact exists_atlas_native_residual_paired_limit.{0, _, _, _, _, _} η A₁₀ A₁₁ Lo Lo₁
      N₁₀ N₁₁ k₁₀ k₁₁ (HH 0) (DD 1) e₁₀ e₁₁ he₁₀ hi₁₀ he₁₁ hi₁₁]

/-- The general residual-limit predicate for the two fixed native corner models. -/
def associatedSphereKernelHorizontalResidualConditions₀ :=
  sphereContext%[HasAtlasNativeResidualPairedLimit.{0, _, _, _, _, _} η A₀₀ A₁₀ Li Lo
    N₀₀ N₁₀ k₀₀ k₁₀ S₀₀ S₁₀]

/-- The residual-limit predicate over the prescribed zero-order completion maps. -/
def associatedSphereKernelHorizontalResidualCompletion₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  sphereContext%[associatedSphereKernelHorizontalResidualConditions₀ s g Θ₀₀ Θ₁₀]

/-- The zero smooth residual of the horizontal cutoff family. -/
def associatedSphereKernelHorizontalSmoothResidual₀ : sphereContext%[
    (A₀₀).smoothSections →ₗ[ℂ] (A₁₀).smoothSections] :=
  sphereContext%[0]

/-- The zero bounded residual of the horizontal cutoff family. -/
def associatedSphereKernelHorizontalBoundedResidual₀ :
    sphereContext%[(k₀₀).L2SectionSpace η →L[ℂ] (k₁₀).L2SectionSpace η] :=
  sphereContext%[0]

/-- The original horizontal realization, adjoint and residual in the fixed corner limit. -/
def associatedSphereKernelHorizontalResidualLimit₀ : sphereContext%[
    AssociatedSphereKernelZero₀₀Type s g → AssociatedSphereKernelZero₁₀Type s g →
      AssociatedSphereKernelHorizontalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun Θ₀₀ Θ₁₀ RH₀a ↦
    associatedSphereKernelHorizontalResidualCompletion₀ s g Θ₀₀ Θ₁₀
      H₀ (associatedSphereKernelHorizontalSmoothResidual₀ s) H₀a RH₀ RH₀a
      (associatedSphereKernelHorizontalBoundedResidual₀ s g)]

/-- The general residual-limit predicate for the two fixed native corner models. -/
def associatedSphereKernelHorizontalResidualConditions₁ :=
  sphereContext%[HasAtlasNativeResidualPairedLimit.{0, _, _, _, _, _} η A₀₁ A₁₁ Li₁ Lo₁
    N₀₁ N₁₁ k₀₁ k₁₁ S₀₁ S₁₁]

/-- The residual-limit predicate over the prescribed zero-order completion maps. -/
def associatedSphereKernelHorizontalResidualCompletion₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[associatedSphereKernelHorizontalResidualConditions₁ s g Θ₀₁ Θ₁₁]

/-- The zero smooth residual of the horizontal cutoff family. -/
def associatedSphereKernelHorizontalSmoothResidual₁ : sphereContext%[
    (A₀₁).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  sphereContext%[0]

/-- The zero bounded residual of the horizontal cutoff family. -/
def associatedSphereKernelHorizontalBoundedResidual₁ :
    sphereContext%[(k₀₁).L2SectionSpace η →L[ℂ] (k₁₁).L2SectionSpace η] :=
  sphereContext%[0]

/-- The original horizontal realization, adjoint and residual in the fixed corner limit. -/
def associatedSphereKernelHorizontalResidualLimit₁ : sphereContext%[
    AssociatedSphereKernelZero₀₁Type s g → AssociatedSphereKernelZero₁₁Type s g →
      AssociatedSphereKernelHorizontalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun Θ₀₁ Θ₁₁ RH₁a ↦
    associatedSphereKernelHorizontalResidualCompletion₁ s g Θ₀₁ Θ₁₁
      H₁ (associatedSphereKernelHorizontalSmoothResidual₁ s) H₁a RH₁ RH₁a
      (associatedSphereKernelHorizontalBoundedResidual₁ s g)]

/-- The general residual-limit predicate for the two fixed native corner models. -/
def associatedSphereKernelVerticalResidualConditions₀ :=
  sphereContext%[HasAtlasNativeResidualPairedLimit.{0, _, _, _, _, _} η A₀₀ A₀₁ Li Li₁
    N₀₀ N₀₁ k₀₀ k₀₁ S₀₀ S₀₁]

/-- The residual-limit predicate over the prescribed zero-order completion maps. -/
def associatedSphereKernelVerticalResidualCompletion₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g) :=
  sphereContext%[associatedSphereKernelVerticalResidualConditions₀ s g Θ₀₀ Θ₀₁]

/-- The smooth vertical residual associated with the selected cutoff family. -/
def associatedSphereKernelVerticalSmoothResidual₀ : sphereContext%[
    (A₀₀).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  sphereContext%[(associatedSphereVerticalSelection₀ s g).val.2.2.2.2.1]

/-- The original vertical realization, adjoint and residual in the fixed corner limit. -/
def associatedSphereKernelVerticalResidualLimit₀ : sphereContext%[
    AssociatedSphereKernelZero₀₀Type s g → AssociatedSphereKernelZero₀₁Type s g →
      AssociatedSphereKernelVertical₀Type s g →
      AssociatedSphereKernelVerticalAdjoint₀Type s g → Prop] :=
  sphereContext%[fun Θ₀₀ Θ₀₁ RV₀ RV₀a ↦
    associatedSphereKernelVerticalResidualCompletion₀ s g Θ₀₀ Θ₀₁
      V₀ (associatedSphereKernelVerticalSmoothResidual₀ s g) V₀a RV₀ RV₀a WR₀]

/-- The general residual-limit predicate for the two fixed native corner models. -/
def associatedSphereKernelVerticalResidualConditions₁ :=
  sphereContext%[HasAtlasNativeResidualPairedLimit.{0, _, _, _, _, _} η A₁₀ A₁₁ Lo Lo₁
    N₁₀ N₁₁ k₁₀ k₁₁ S₁₀ S₁₁]

/-- The residual-limit predicate over the prescribed zero-order completion maps. -/
def associatedSphereKernelVerticalResidualCompletion₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[associatedSphereKernelVerticalResidualConditions₁ s g Θ₁₀ Θ₁₁]

/-- The smooth vertical residual associated with the selected cutoff family. -/
def associatedSphereKernelVerticalSmoothResidual₁ : sphereContext%[
    (A₁₀).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  sphereContext%[(associatedSphereVerticalSelection₁ s g).val.2.2.2.2.1]

/-- The original vertical realization, adjoint and residual in the fixed corner limit. -/
def associatedSphereKernelVerticalResidualLimit₁ : sphereContext%[
    AssociatedSphereKernelZero₁₀Type s g → AssociatedSphereKernelZero₁₁Type s g →
      AssociatedSphereKernelVertical₁Type s g →
      AssociatedSphereKernelVerticalAdjoint₁Type s g → Prop] :=
  sphereContext%[fun Θ₁₀ Θ₁₁ RV₁ RV₁a ↦
    associatedSphereKernelVerticalResidualCompletion₁ s g Θ₁₀ Θ₁₁
      V₁ (associatedSphereKernelVerticalSmoothResidual₁ s g) V₁a RV₁ RV₁a WR₁]

include sums in
/-- The residual-paired-limit theorem with the specified completions and realizations. -/
theorem associatedSphereKernelHorizontalLimitCompletion₀ : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g) (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
      (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀ →
      associatedSphereKernelHorizontalResidualLimit₀ s g Θ₀₀ Θ₁₀ RH₀a] :=
  sphereContext%[by
    intro Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀
    have core := associatedSphereKernelHorizontalLimitCore₀ s g sums
    delta associatedSphereKernelHorizontalResidualLimit₀
      associatedSphereKernelHorizontalResidualCompletion₀
      associatedSphereKernelHorizontalResidualConditions₀
    exact core Θ₀₀ Θ₁₀ hΘ₀₀ hΘ₁₀ H₀
      (associatedSphereKernelHorizontalSmoothResidual₀ s) H₀a RH₀ RH₀a
      (associatedSphereKernelHorizontalBoundedResidual₀ s g)]

include sums in
/-- The residual-paired-limit theorem with the specified completions and realizations. -/
theorem associatedSphereKernelHorizontalLimitCompletion₁ : sphereContext%[
    ∀ (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g) (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
      (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g),
      associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      associatedSphereKernelHorizontalResidualLimit₁ s g Θ₀₁ Θ₁₁ RH₁a] :=
  sphereContext%[by
    intro Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁
    have core := associatedSphereKernelHorizontalLimitCore₁ s g sums
    delta associatedSphereKernelHorizontalResidualLimit₁
      associatedSphereKernelHorizontalResidualCompletion₁
      associatedSphereKernelHorizontalResidualConditions₁
    exact core Θ₀₁ Θ₁₁ hΘ₀₁ hΘ₁₁ H₁
      (associatedSphereKernelHorizontalSmoothResidual₁ s) H₁a RH₁ RH₁a
      (associatedSphereKernelHorizontalBoundedResidual₁ s g)]

include sums in
/-- The residual-paired-limit theorem with the specified completions and realizations. -/
theorem associatedSphereKernelVerticalLimitCompletion₀ : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g) (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
      (RV₀ : AssociatedSphereKernelVertical₀Type s g)
      (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁ →
      associatedSphereKernelVerticalResidualLimit₀ s g Θ₀₀ Θ₀₁ RV₀ RV₀a] :=
  sphereContext%[by
    intro Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁
    let W := associatedSphereKernelVerticalSmoothResidual₀ s g
    have core := associatedSphereKernelVerticalLimitCore₀ s g sums
    delta associatedSphereKernelVerticalResidualLimit₀
      associatedSphereKernelVerticalResidualCompletion₀
      associatedSphereKernelVerticalResidualConditions₀
    exact core Θ₀₀ Θ₀₁ hΘ₀₀ hΘ₀₁ V₀ W V₀a RV₀ RV₀a WR₀]

include sums in
/-- The residual-paired-limit theorem with the specified completions and realizations. -/
theorem associatedSphereKernelVerticalLimitCompletion₁ : sphereContext%[
    ∀ (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g) (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
      (RV₁ : AssociatedSphereKernelVertical₁Type s g)
      (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g),
      associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      associatedSphereKernelVerticalResidualLimit₁ s g Θ₁₀ Θ₁₁ RV₁ RV₁a] :=
  sphereContext%[by
    intro Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁
    let W := associatedSphereKernelVerticalSmoothResidual₁ s g
    have core := associatedSphereKernelVerticalLimitCore₁ s g sums
    delta associatedSphereKernelVerticalResidualLimit₁
      associatedSphereKernelVerticalResidualCompletion₁
      associatedSphereKernelVerticalResidualConditions₁
    exact core Θ₁₀ Θ₁₁ hΘ₁₀ hΘ₁₁ V₁ W V₁a RV₁ RV₁a WR₁]

end KernelWitnessTypes

end AtiyahSinger
