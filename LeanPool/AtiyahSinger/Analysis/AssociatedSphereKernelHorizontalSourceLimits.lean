/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelPairedCore

/-!
# Horizontal paired limits on the source summand

The selected horizontal cutoff families satisfy both Sobolev error bounds and
converge with their literal metric adjoints on the prescribed native models.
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

local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}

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
local notation "V₀" => g.vertical₀
local notation "V₁" => g.vertical₁

variable (sums : AssociatedSphereNativeSums s g)

local notation "H₀a" => g.horizontalAdjoint₀
local notation "hH₀" => g.horizontal₀_adjoint
local notation "hV₀" => g.vertical₀_adjoint
local notation "V₀a" => g.verticalAdjoint₀
local notation "H₁a" => g.horizontalAdjoint₁
local notation "hH₁" => g.horizontal₁_adjoint
local notation "hV₁" => g.vertical₁_adjoint
local notation "V₁a" => g.verticalAdjoint₁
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

/-- The original smooth positive sphere measure. -/
local instance kernelPairedLimitsSphereMeasureSmoothHorizontalSource : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelPairedLimitsSphereMeasureFiniteHorizontalSource : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelPairedLimitsBaseSourceTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelPairedLimitsBaseTargetTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelPairedLimitsSphereSourceTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelPairedLimitsSphereTargetTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteRankHorizontalSource : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteRankHorizontalSource : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteRankHorizontalSource : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteRankHorizontalSource : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteDimensionalHorizontalSource
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteDimensionalHorizontalSource
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteDimensionalHorizontalSource
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteDimensionalHorizontalSource
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsSourceSourceCornerTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsTargetSourceCornerTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsSourceTargetCornerTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsTargetTargetCornerTopologyHorizontalSource :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceSourceTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetSourceTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceTargetTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetTargetTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalHorizontalSource
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalHorizontalSource
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelPairedLimitsAssociatedSourceFiniteRankHorizontalSource : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelPairedLimitsAssociatedTargetFiniteRankHorizontalSource : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelPairedLimitsAssociatedSourceFiniteDimensionalHorizontalSource
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelPairedLimitsAssociatedTargetFiniteDimensionalHorizontalSource
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelPairedLimitsNativeEvenTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelPairedLimitsNativeOddTopologyHorizontalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

private theorem associatedSphereKernelHorizontalNativeAdjoint₀ : sphereContext%[
    ∀ (u : (A₀₀).smoothSections) (v : (A₁₀).smoothSections),
      (k₁₀).sectionPairing η (S₁₀ (H₀ u)) (S₁₀ v) =
        (k₀₀).sectionPairing η (S₀₀ u) (S₀₀ (H₀a v))] :=
  sphereContext%[by
    intro u v
    have forward := associatedSphereKernelNativePairing₁₀ s g (H₀ u) v
    have adjoint := hH₀ u v
    have reverse := associatedSphereKernelNativePairing₀₀ s g u (H₀a v)
    exact forward.trans (adjoint.trans reverse.symm)]

private def associatedSphereKernelHorizontalPositiveBound₀ : ℝ :=
  (associatedSphereHorizontalSelection₀ s g).val.2.1

private def associatedSphereKernelHorizontalNegativeBound₀ : ℝ :=
  (associatedSphereHorizontalSelection₀ s g).val.2.2.1

private theorem associatedSphereKernelHorizontalPositiveBoundNonneg₀ :
    0 ≤ associatedSphereKernelHorizontalPositiveBound₀ s g :=
  (associatedSphereHorizontalSelection₀ s g).property.2.1

private theorem associatedSphereKernelHorizontalNegativeBoundNonneg₀ :
    0 ≤ associatedSphereKernelHorizontalNegativeBound₀ s g :=
  (associatedSphereHorizontalSelection₀ s g).property.2.2.1

private def associatedSphereKernelHorizontalAtlasFamily₀ (ε : Eps) : sphereContext%[
    (A₀₀).smoothSections →ₗ[ℂ] (A₁₀).smoothSections] :=
  sphereContext%[(S₁₀).symm.toLinearMap.comp ((nativeU₀ ε).toLinearMap.comp (S₀₀).toLinearMap)]

private theorem associatedSphereKernelHorizontalAtlasFamilyApply₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      associatedSphereKernelHorizontalAtlasFamily₀ s g ε w =
        (S₁₀).symm ((nativeU₀ ε).toLinearMap (S₀₀ w))] :=
  sphereContext%[fun _ _ ↦ rfl]

private theorem associatedSphereKernelHorizontalAtlasFamilySmooth₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      (nativeU₀ ε).toLinearMap (S₀₀ w) =
        S₁₀ (associatedSphereKernelHorizontalAtlasFamily₀ s g ε w)] :=
  sphereContext%[by
    intro ε w
    exact ((S₁₀).apply_symm_apply _).symm]

private theorem associatedSphereKernelHorizontalResidualSmooth₀ : sphereContext%[
    ∀ w : (A₀₀).smoothSections,
      (associatedSphereKernelHorizontalBoundedResidual₀ s g) ((k₀₀).smoothToL2 η (S₀₀ w)) =
        (k₁₀).smoothToL2 η (S₁₀ ((associatedSphereKernelHorizontalSmoothResidual₀ s) w))] :=
  sphereContext%[by
    intro w
    simp only [associatedSphereKernelHorizontalSmoothResidual₀,
      associatedSphereKernelHorizontalBoundedResidual₀,
      _root_.zero_apply, LinearMap.zero_apply,
      LinearEquiv.map_zero, LinearMap.map_zero]]

private theorem associatedSphereKernelHorizontalRealizationSmooth₀ : sphereContext%[
    ∀ w : (A₀₀).smoothSections,
      RH₀ ((Li).smoothToSobolev 1 w) = (Lo).smoothToSobolev 0 (H₀ w)] :=
  sphereContext%[fun w ↦ (associatedSphereHorizontalSelection₀ s g).property.1 w]

private theorem associatedSphereKernelHorizontalErrorValue₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      associatedSphereKernelHorizontalAtlasFamily₀ s g ε w - H₀ w +
        associatedSphereKernelHorizontalSmoothResidual₀ s w =
        (S₁₀).symm ((nativeU₀ ε).toLinearMap (S₀₀ w)) - H₀ w] :=
  sphereContext%[by
    intro ε w
    have value := associatedSphereKernelHorizontalAtlasFamilyApply₀ s g ε w
    have difference := congrArg (· - H₀ w) value
    have residual : associatedSphereKernelHorizontalSmoothResidual₀ s w = 0 := rfl
    exact (congrArg₂ (· + ·) difference residual).trans (add_zero _)]

private theorem associatedSphereKernelHorizontalRawPositiveEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Lo).smoothToSobolev 0
        ((S₁₀).symm ((nativeU₀ ε).toLinearMap (S₀₀ w)) - H₀ w)‖ ≤
        associatedSphereKernelHorizontalPositiveBound₀ s g * ε.val * ‖(Li).smoothToSobolev 1 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereHorizontalSelection₀ s g).property.2.2.2.2.2.1 ε w]

private theorem associatedSphereKernelHorizontalPositiveEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Lo).smoothToSobolev 0
        (associatedSphereKernelHorizontalAtlasFamily₀ s g ε w - H₀ w +
          associatedSphereKernelHorizontalSmoothResidual₀ s w)‖ ≤
        associatedSphereKernelHorizontalPositiveBound₀ s g * ε.val * ‖(Li).smoothToSobolev 1 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₁₀).smoothSections ↦ ‖(Lo).smoothToSobolev 0 a‖)
      (associatedSphereKernelHorizontalErrorValue₀ s g ε w)
    exact equal.trans_le (associatedSphereKernelHorizontalRawPositiveEstimate₀ s g ε w)]

private theorem associatedSphereKernelHorizontalRawNegativeEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Lo).smoothToSobolev (-1)
        ((S₁₀).symm ((nativeU₀ ε).toLinearMap (S₀₀ w)) - H₀ w)‖ ≤
        associatedSphereKernelHorizontalNegativeBound₀ s g * ε.val * ‖(Li).smoothToSobolev 0 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereHorizontalSelection₀ s g).property.2.2.2.2.2.2 ε w]

private theorem associatedSphereKernelHorizontalNegativeEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Lo).smoothToSobolev (-1)
        (associatedSphereKernelHorizontalAtlasFamily₀ s g ε w - H₀ w +
          associatedSphereKernelHorizontalSmoothResidual₀ s w)‖ ≤
        associatedSphereKernelHorizontalNegativeBound₀ s g * ε.val * ‖(Li).smoothToSobolev 0 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₁₀).smoothSections ↦ ‖(Lo).smoothToSobolev (-1) a‖)
      (associatedSphereKernelHorizontalErrorValue₀ s g ε w)
    exact equal.trans_le (associatedSphereKernelHorizontalRawNegativeEstimate₀ s g ε w)]

private def associatedSphereKernelHorizontalMapComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hRH₀a : associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a) :=
  PLift.up ((associatedSphereKernelHorizontalLimitCompletion₀ s g sums
    Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀) (associatedSphereKernelHorizontalNativeAdjoint₀ s g)
    (associatedSphereKernelHorizontalResidualSmooth₀ s g)
    (associatedSphereKernelHorizontalRealizationSmooth₀ s g) hRH₀a)

private def associatedSphereKernelHorizontalBoundComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hRH₀a : associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a) :=
  PLift.up ((associatedSphereKernelHorizontalMapComparison₀ s g sums
    Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a).down (associatedSphereKernelHorizontalPositiveBound₀ s g)
    (associatedSphereKernelHorizontalNegativeBound₀ s g)
    (associatedSphereKernelHorizontalPositiveBoundNonneg₀ s g)
    (associatedSphereKernelHorizontalNegativeBoundNonneg₀ s g) (ι := ℕ))

private def associatedSphereKernelHorizontalSequenceComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hRH₀a : associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a) :=
  PLift.up ((associatedSphereKernelHorizontalBoundComparison₀ s g sums
    Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelHorizontalFamilyComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hRH₀a : associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a) :=
  PLift.up ((associatedSphereKernelHorizontalSequenceComparison₀ s g sums
    Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a).down (fun m ↦ nativeU₀ (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalAtlasFamily₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalAtlasFamilySmooth₀ s g (epsSeq m)))

private def associatedSphereKernelHorizontalRawLimit₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hRH₀a : associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a) :=
  PLift.up ((associatedSphereKernelHorizontalFamilyComparison₀ s g sums
    Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a).down
    (fun m ↦ associatedSphereKernelHorizontalPositiveEstimate₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalNegativeEstimate₀ s g (epsSeq m)))

include sums in
/-- The native horizontal corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelHorizontalLimit₀ : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
      (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
      (RH₀a : AssociatedSphereKernelHorizontalAdjoint₀Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀ →
      associatedSphereKernelHorizontalAdjointSmooth₀ s g RH₀a →
      associatedSphereKernelHorizontalPaired₀ s g Θ₀₀ Θ₁₀ RH₀a] :=
  sphereContext%[by
    intro Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a
    delta associatedSphereKernelHorizontalPaired₀
      associatedSphereKernelHorizontalCompletion₀ associatedSphereKernelHorizontalApproximation₀
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelHorizontalRawLimit₀ s g sums
      Θ₀₀ Θ₁₀ RH₀a hΘ₀₀ hΘ₁₀ hRH₀a).down]

end KernelWitnessTypes

end AtiyahSinger
