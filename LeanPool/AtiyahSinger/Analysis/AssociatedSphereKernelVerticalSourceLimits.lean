/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelPairedCore

/-!
# Vertical paired limits on the source summand

The selected vertical cutoff families satisfy both Sobolev error bounds and
converge with their literal metric adjoints on the prescribed native models. The
original vertical residual operators are retained in these limits.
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
local instance kernelPairedLimitsSphereMeasureSmoothVerticalSource : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelPairedLimitsSphereMeasureFiniteVerticalSource : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelPairedLimitsBaseSourceTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelPairedLimitsBaseTargetTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelPairedLimitsSphereSourceTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelPairedLimitsSphereTargetTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteRankVerticalSource : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteRankVerticalSource : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteRankVerticalSource : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteRankVerticalSource : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteDimensionalVerticalSource
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteDimensionalVerticalSource
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteDimensionalVerticalSource
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteDimensionalVerticalSource
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsSourceSourceCornerTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsTargetSourceCornerTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsSourceTargetCornerTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsTargetTargetCornerTopologyVerticalSource :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceSourceTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetSourceTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceTargetTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetTargetTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalVerticalSource
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalVerticalSource
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelPairedLimitsAssociatedSourceFiniteRankVerticalSource : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelPairedLimitsAssociatedTargetFiniteRankVerticalSource : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelPairedLimitsAssociatedSourceFiniteDimensionalVerticalSource
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelPairedLimitsAssociatedTargetFiniteDimensionalVerticalSource
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelPairedLimitsNativeEvenTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelPairedLimitsNativeOddTopologyVerticalSource :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

private theorem associatedSphereKernelVerticalNativeAdjoint₀ : sphereContext%[
    ∀ (u : (A₀₀).smoothSections) (v : (A₀₁).smoothSections),
      (k₀₁).sectionPairing η (S₀₁ (V₀ u)) (S₀₁ v) =
        (k₀₀).sectionPairing η (S₀₀ u) (S₀₀ (V₀a v))] :=
  sphereContext%[by
    intro u v
    have forward := associatedSphereKernelNativePairing₀₁ s g (V₀ u) v
    have adjoint := hV₀ u v
    have reverse := associatedSphereKernelNativePairing₀₀ s g u (V₀a v)
    exact forward.trans (adjoint.trans reverse.symm)]

private def associatedSphereKernelVerticalPositiveBound₀ : ℝ :=
  (associatedSphereVerticalSelection₀ s g).val.1

private def associatedSphereKernelVerticalNegativeBound₀ : ℝ :=
  (associatedSphereVerticalSelection₀ s g).val.2.1

private theorem associatedSphereKernelVerticalPositiveBoundNonneg₀ :
    0 ≤ associatedSphereKernelVerticalPositiveBound₀ s g :=
  (associatedSphereVerticalSelection₀ s g).property.1

private theorem associatedSphereKernelVerticalNegativeBoundNonneg₀ :
    0 ≤ associatedSphereKernelVerticalNegativeBound₀ s g :=
  (associatedSphereVerticalSelection₀ s g).property.2.1

private def associatedSphereKernelVerticalAtlasFamily₀ (ε : Eps) : sphereContext%[
    (A₀₀).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  sphereContext%[(S₀₁).symm.toLinearMap.comp ((nativeV₀ ε).toLinearMap.comp (S₀₀).toLinearMap)]

private theorem associatedSphereKernelVerticalAtlasFamilyApply₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      associatedSphereKernelVerticalAtlasFamily₀ s g ε w =
        (S₀₁).symm ((nativeV₀ ε).toLinearMap (S₀₀ w))] :=
  sphereContext%[fun _ _ ↦ rfl]

private theorem associatedSphereKernelVerticalAtlasFamilySmooth₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      (nativeV₀ ε).toLinearMap (S₀₀ w) =
        S₀₁ (associatedSphereKernelVerticalAtlasFamily₀ s g ε w)] :=
  sphereContext%[by
    intro ε w
    exact ((S₀₁).apply_symm_apply _).symm]

private theorem associatedSphereKernelVerticalResidualSmooth₀ : sphereContext%[
    ∀ w : (A₀₀).smoothSections,
      (WR₀) ((k₀₀).smoothToL2 η (S₀₀ w)) =
        (k₀₁).smoothToL2 η (S₀₁ ((associatedSphereKernelVerticalSmoothResidual₀ s g) w))] :=
  sphereContext%[fun w ↦ (associatedSphereVerticalSelection₀ s g).property.2.2.2.2.1 w]

private theorem associatedSphereKernelVerticalErrorValue₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      associatedSphereKernelVerticalAtlasFamily₀ s g ε w - V₀ w +
        associatedSphereKernelVerticalSmoothResidual₀ s g w =
        (S₀₁).symm ((nativeV₀ ε).toLinearMap (S₀₀ w)) - V₀ w +
          associatedSphereKernelVerticalSmoothResidual₀ s g w] :=
  sphereContext%[by
    intro ε w
    have value := associatedSphereKernelVerticalAtlasFamilyApply₀ s g ε w
    exact congrArg (fun a ↦ a - V₀ w + associatedSphereKernelVerticalSmoothResidual₀ s g w) value]

private theorem associatedSphereKernelVerticalRawPositiveEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Li₁).smoothToSobolev 0
        ((S₀₁).symm ((nativeV₀ ε).toLinearMap (S₀₀ w)) - V₀ w +
          associatedSphereKernelVerticalSmoothResidual₀ s g w)‖ ≤
        associatedSphereKernelVerticalPositiveBound₀ s g * ε.val * ‖(Li).smoothToSobolev 1 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereVerticalSelection₀ s g).property.2.2.2.2.2.1 ε w]

private theorem associatedSphereKernelVerticalPositiveEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Li₁).smoothToSobolev 0
        (associatedSphereKernelVerticalAtlasFamily₀ s g ε w - V₀ w +
          associatedSphereKernelVerticalSmoothResidual₀ s g w)‖ ≤
        associatedSphereKernelVerticalPositiveBound₀ s g * ε.val * ‖(Li).smoothToSobolev 1 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₀₁).smoothSections ↦ ‖(Li₁).smoothToSobolev 0 a‖)
      (associatedSphereKernelVerticalErrorValue₀ s g ε w)
    exact equal.trans_le (associatedSphereKernelVerticalRawPositiveEstimate₀ s g ε w)]

private theorem associatedSphereKernelVerticalRawNegativeEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Li₁).smoothToSobolev (-1)
        ((S₀₁).symm ((nativeV₀ ε).toLinearMap (S₀₀ w)) - V₀ w +
          associatedSphereKernelVerticalSmoothResidual₀ s g w)‖ ≤
        associatedSphereKernelVerticalNegativeBound₀ s g * ε.val * ‖(Li).smoothToSobolev 0 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereVerticalSelection₀ s g).property.2.2.2.2.2.2 ε w]

private theorem associatedSphereKernelVerticalNegativeEstimate₀ : sphereContext%[
    ∀ (ε : Eps) (w : (A₀₀).smoothSections),
      ‖(Li₁).smoothToSobolev (-1)
        (associatedSphereKernelVerticalAtlasFamily₀ s g ε w - V₀ w +
          associatedSphereKernelVerticalSmoothResidual₀ s g w)‖ ≤
        associatedSphereKernelVerticalNegativeBound₀ s g * ε.val * ‖(Li).smoothToSobolev 0 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₀₁).smoothSections ↦ ‖(Li₁).smoothToSobolev (-1) a‖)
      (associatedSphereKernelVerticalErrorValue₀ s g ε w)
    exact equal.trans_le (associatedSphereKernelVerticalRawNegativeEstimate₀ s g ε w)]

private def associatedSphereKernelVerticalMapComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalLimitCompletion₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁) (associatedSphereKernelVerticalNativeAdjoint₀ s g)
    (associatedSphereKernelVerticalResidualSmooth₀ s g) hRV₀ hRV₀a)

private def associatedSphereKernelVerticalBoundComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalMapComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down (associatedSphereKernelVerticalPositiveBound₀ s g)
    (associatedSphereKernelVerticalNegativeBound₀ s g)
    (associatedSphereKernelVerticalPositiveBoundNonneg₀ s g)
    (associatedSphereKernelVerticalNegativeBoundNonneg₀ s g) (ι := ℕ))

private def associatedSphereKernelVerticalSequenceComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalBoundComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelVerticalFamilyComparison₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalSequenceComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down (fun m ↦ nativeV₀ (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamily₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamilySmooth₀ s g (epsSeq m)))

private def associatedSphereKernelVerticalRawLimit₀
    (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (RV₀ : AssociatedSphereKernelVertical₀Type s g)
    (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g)
    (hΘ₀₀ : associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hRV₀ : associatedSphereKernelVerticalSmooth₀ s g RV₀)
    (hRV₀a : associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a) :=
  PLift.up ((associatedSphereKernelVerticalFamilyComparison₀ s g sums
    Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down
    (fun m ↦ associatedSphereKernelVerticalPositiveEstimate₀ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalNegativeEstimate₀ s g (epsSeq m)))

include sums in
/-- The native vertical corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelVerticalLimit₀ : sphereContext%[
    ∀ (Θ₀₀ : AssociatedSphereKernelZero₀₀Type s g)
      (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
      (RV₀ : AssociatedSphereKernelVertical₀Type s g)
      (RV₀a : AssociatedSphereKernelVerticalAdjoint₀Type s g),
      associatedSphereKernelZeroSmooth₀₀ s g Θ₀₀ →
      associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁ →
      associatedSphereKernelVerticalSmooth₀ s g RV₀ →
      associatedSphereKernelVerticalAdjointSmooth₀ s g RV₀a →
      associatedSphereKernelVerticalPaired₀ s g Θ₀₀ Θ₀₁ RV₀ RV₀a] :=
  sphereContext%[by
    intro Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a
    delta associatedSphereKernelVerticalPaired₀
      associatedSphereKernelVerticalCompletion₀ associatedSphereKernelVerticalApproximation₀
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelVerticalRawLimit₀ s g sums
      Θ₀₀ Θ₀₁ RV₀ RV₀a hΘ₀₀ hΘ₀₁ hRV₀ hRV₀a).down]

end KernelWitnessTypes

end AtiyahSinger
