/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelPairedCore

/-!
# Vertical paired limits on the target summand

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
local instance kernelPairedLimitsSphereMeasureSmoothVerticalTarget : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelPairedLimitsSphereMeasureFiniteVerticalTarget : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelPairedLimitsBaseSourceTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelPairedLimitsBaseTargetTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelPairedLimitsSphereSourceTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelPairedLimitsSphereTargetTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteRankVerticalTarget : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteRankVerticalTarget : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteRankVerticalTarget : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteRankVerticalTarget : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelPairedLimitsBaseSourceFiniteDimensionalVerticalTarget
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelPairedLimitsBaseTargetFiniteDimensionalVerticalTarget
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelPairedLimitsSphereSourceFiniteDimensionalVerticalTarget
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelPairedLimitsSphereTargetFiniteDimensionalVerticalTarget
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsSourceSourceCornerTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelPairedLimitsTargetSourceCornerTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsSourceTargetCornerTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelPairedLimitsTargetTargetCornerTopologyVerticalTarget :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceSourceTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetSourceTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeSourceTargetTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelPairedLimitsNativeTargetTargetTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalVerticalTarget
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalVerticalTarget
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelPairedLimitsAssociatedSourceFiniteRankVerticalTarget : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelPairedLimitsAssociatedTargetFiniteRankVerticalTarget : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelPairedLimitsAssociatedSourceFiniteDimensionalVerticalTarget
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelPairedLimitsAssociatedTargetFiniteDimensionalVerticalTarget
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelPairedLimitsNativeEvenTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelPairedLimitsNativeOddTopologyVerticalTarget :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

private theorem associatedSphereKernelVerticalNativeAdjoint₁ : sphereContext%[
    ∀ (u : (A₁₀).smoothSections) (v : (A₁₁).smoothSections),
      (k₁₁).sectionPairing η (S₁₁ (V₁ u)) (S₁₁ v) =
        (k₁₀).sectionPairing η (S₁₀ u) (S₁₀ (V₁a v))] :=
  sphereContext%[by
    intro u v
    have forward := associatedSphereKernelNativePairing₁₁ s g (V₁ u) v
    have adjoint := hV₁ u v
    have reverse := associatedSphereKernelNativePairing₁₀ s g u (V₁a v)
    exact forward.trans (adjoint.trans reverse.symm)]

private def associatedSphereKernelVerticalPositiveBound₁ : ℝ :=
  (associatedSphereVerticalSelection₁ s g).val.1

private def associatedSphereKernelVerticalNegativeBound₁ : ℝ :=
  (associatedSphereVerticalSelection₁ s g).val.2.1

private theorem associatedSphereKernelVerticalPositiveBoundNonneg₁ :
    0 ≤ associatedSphereKernelVerticalPositiveBound₁ s g :=
  (associatedSphereVerticalSelection₁ s g).property.1

private theorem associatedSphereKernelVerticalNegativeBoundNonneg₁ :
    0 ≤ associatedSphereKernelVerticalNegativeBound₁ s g :=
  (associatedSphereVerticalSelection₁ s g).property.2.1

private def associatedSphereKernelVerticalAtlasFamily₁ (ε : Eps) : sphereContext%[
    (A₁₀).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  sphereContext%[(S₁₁).symm.toLinearMap.comp ((nativeV₁ ε).toLinearMap.comp (S₁₀).toLinearMap)]

private theorem associatedSphereKernelVerticalAtlasFamilyApply₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      associatedSphereKernelVerticalAtlasFamily₁ s g ε w =
        (S₁₁).symm ((nativeV₁ ε).toLinearMap (S₁₀ w))] :=
  sphereContext%[fun _ _ ↦ rfl]

private theorem associatedSphereKernelVerticalAtlasFamilySmooth₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      (nativeV₁ ε).toLinearMap (S₁₀ w) =
        S₁₁ (associatedSphereKernelVerticalAtlasFamily₁ s g ε w)] :=
  sphereContext%[by
    intro ε w
    exact ((S₁₁).apply_symm_apply _).symm]

private theorem associatedSphereKernelVerticalResidualSmooth₁ : sphereContext%[
    ∀ w : (A₁₀).smoothSections,
      (WR₁) ((k₁₀).smoothToL2 η (S₁₀ w)) =
        (k₁₁).smoothToL2 η (S₁₁ ((associatedSphereKernelVerticalSmoothResidual₁ s g) w))] :=
  sphereContext%[fun w ↦ (associatedSphereVerticalSelection₁ s g).property.2.2.2.2.1 w]

private theorem associatedSphereKernelVerticalErrorValue₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      associatedSphereKernelVerticalAtlasFamily₁ s g ε w - V₁ w +
        associatedSphereKernelVerticalSmoothResidual₁ s g w =
        (S₁₁).symm ((nativeV₁ ε).toLinearMap (S₁₀ w)) - V₁ w +
          associatedSphereKernelVerticalSmoothResidual₁ s g w] :=
  sphereContext%[by
    intro ε w
    have value := associatedSphereKernelVerticalAtlasFamilyApply₁ s g ε w
    exact congrArg (fun a ↦ a - V₁ w + associatedSphereKernelVerticalSmoothResidual₁ s g w) value]

private theorem associatedSphereKernelVerticalRawPositiveEstimate₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      ‖(Lo₁).smoothToSobolev 0
        ((S₁₁).symm ((nativeV₁ ε).toLinearMap (S₁₀ w)) - V₁ w +
          associatedSphereKernelVerticalSmoothResidual₁ s g w)‖ ≤
        associatedSphereKernelVerticalPositiveBound₁ s g * ε.val * ‖(Lo).smoothToSobolev 1 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereVerticalSelection₁ s g).property.2.2.2.2.2.1 ε w]

private theorem associatedSphereKernelVerticalPositiveEstimate₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      ‖(Lo₁).smoothToSobolev 0
        (associatedSphereKernelVerticalAtlasFamily₁ s g ε w - V₁ w +
          associatedSphereKernelVerticalSmoothResidual₁ s g w)‖ ≤
        associatedSphereKernelVerticalPositiveBound₁ s g * ε.val * ‖(Lo).smoothToSobolev 1 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₁₁).smoothSections ↦ ‖(Lo₁).smoothToSobolev 0 a‖)
      (associatedSphereKernelVerticalErrorValue₁ s g ε w)
    exact equal.trans_le (associatedSphereKernelVerticalRawPositiveEstimate₁ s g ε w)]

private theorem associatedSphereKernelVerticalRawNegativeEstimate₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      ‖(Lo₁).smoothToSobolev (-1)
        ((S₁₁).symm ((nativeV₁ ε).toLinearMap (S₁₀ w)) - V₁ w +
          associatedSphereKernelVerticalSmoothResidual₁ s g w)‖ ≤
        associatedSphereKernelVerticalNegativeBound₁ s g * ε.val * ‖(Lo).smoothToSobolev 0 w‖] :=
  sphereContext%[fun ε w ↦ (associatedSphereVerticalSelection₁ s g).property.2.2.2.2.2.2 ε w]

private theorem associatedSphereKernelVerticalNegativeEstimate₁ : sphereContext%[
    ∀ (ε : Eps) (w : (A₁₀).smoothSections),
      ‖(Lo₁).smoothToSobolev (-1)
        (associatedSphereKernelVerticalAtlasFamily₁ s g ε w - V₁ w +
          associatedSphereKernelVerticalSmoothResidual₁ s g w)‖ ≤
        associatedSphereKernelVerticalNegativeBound₁ s g * ε.val * ‖(Lo).smoothToSobolev 0 w‖] :=
  sphereContext%[by
    intro ε w
    have equal := congrArg (fun a : (A₁₁).smoothSections ↦ ‖(Lo₁).smoothToSobolev (-1) a‖)
      (associatedSphereKernelVerticalErrorValue₁ s g ε w)
    exact equal.trans_le (associatedSphereKernelVerticalRawNegativeEstimate₁ s g ε w)]

private def associatedSphereKernelVerticalMapComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalLimitCompletion₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁) (associatedSphereKernelVerticalNativeAdjoint₁ s g)
    (associatedSphereKernelVerticalResidualSmooth₁ s g) hRV₁ hRV₁a)

private def associatedSphereKernelVerticalBoundComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalMapComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down (associatedSphereKernelVerticalPositiveBound₁ s g)
    (associatedSphereKernelVerticalNegativeBound₁ s g)
    (associatedSphereKernelVerticalPositiveBoundNonneg₁ s g)
    (associatedSphereKernelVerticalNegativeBoundNonneg₁ s g) (ι := ℕ))

private def associatedSphereKernelVerticalSequenceComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalBoundComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelVerticalFamilyComparison₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalSequenceComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down (fun m ↦ nativeV₁ (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamily₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalAtlasFamilySmooth₁ s g (epsSeq m)))

private def associatedSphereKernelVerticalRawLimit₁
    (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RV₁ : AssociatedSphereKernelVertical₁Type s g)
    (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (hΘ₁₀ : associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRV₁ : associatedSphereKernelVerticalSmooth₁ s g RV₁)
    (hRV₁a : associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a) :=
  PLift.up ((associatedSphereKernelVerticalFamilyComparison₁ s g sums
    Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down
    (fun m ↦ associatedSphereKernelVerticalPositiveEstimate₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelVerticalNegativeEstimate₁ s g (epsSeq m)))

include sums in
/-- The native vertical corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelVerticalLimit₁ : sphereContext%[
    ∀ (Θ₁₀ : AssociatedSphereKernelZero₁₀Type s g)
      (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
      (RV₁ : AssociatedSphereKernelVertical₁Type s g)
      (RV₁a : AssociatedSphereKernelVerticalAdjoint₁Type s g),
      associatedSphereKernelZeroSmooth₁₀ s g Θ₁₀ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      associatedSphereKernelVerticalSmooth₁ s g RV₁ →
      associatedSphereKernelVerticalAdjointSmooth₁ s g RV₁a →
      associatedSphereKernelVerticalPaired₁ s g Θ₁₀ Θ₁₁ RV₁ RV₁a] :=
  sphereContext%[by
    intro Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a
    delta associatedSphereKernelVerticalPaired₁
      associatedSphereKernelVerticalCompletion₁ associatedSphereKernelVerticalApproximation₁
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelVerticalRawLimit₁ s g sums
      Θ₁₀ Θ₁₁ RV₁ RV₁a hΘ₁₀ hΘ₁₁ hRV₁ hRV₁a).down]

end KernelWitnessTypes

end AtiyahSinger
